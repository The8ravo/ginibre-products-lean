"""Compile the actual audit closure with bounded, dependency-aware parallelism.

Only independent modules run concurrently. Logs are emitted as complete module
blocks, and successful cleanup checkpoints bind sources, objects and imports.
Warnings are collected across the closure; strict verification still fails if
any module warns. Only compiler errors stop dispatch before the closure ends.
The final CheckMainClosure run deliberately uses no checkpoint reuse.
"""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import ctypes
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import uuid

IMPORT = re.compile(r"import[ \t]+([A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*)[ \t]*")
HEADER_END = re.compile(
    r"(?:namespace|section|open|set_option|universe|variable|def|abbrev|theorem|lemma|"
    r"example|instance|structure|class|inductive|opaque|axiom|attribute)(?=[ \t]|$)|"
    r"(?:noncomputable|private|protected)[ \t]+"
    r"(?:section|def|abbrev|theorem|lemma|instance|opaque)(?=[ \t]|$)|#"
)


def canonical_imports(path: Path) -> list[str]:
    """Read canonical imports; reject unsupported syntax while in the header.

    Nested block comments are erased to spaces, with line boundaries retained.
    Modifiers, prelude/module headers, multiline module lists, quoted names,
    indentation before import, and inline comments that split tokens are outside
    the supported format. Lean checks the ordinary body after this guard ends.
    """
    dependencies: list[str] = []
    depth = 0
    for line_number, raw_line in enumerate(path.read_text(encoding="utf-8-sig").splitlines(keepends=True), 1):
        # Python and .NET disagree on non-CR/LF physical line separators.
        if any(separator in raw_line for separator in "\v\f\x1c\x1d\x1e\x85\u2028\u2029"):
            raise ValueError(f"Unsupported Lean header line separator: {path}:{line_number}")
        line = raw_line.rstrip("\r\n")
        visible: list[str] = []
        cursor = 0
        while cursor < len(line):
            pair = line[cursor:cursor + 2]
            if depth:
                if pair == "/-":
                    depth += 1
                    visible.extend("  ")
                    cursor += 2
                elif pair == "-/":
                    depth -= 1
                    visible.extend("  ")
                    cursor += 2
                else:
                    visible.append(" ")
                    cursor += 1
            elif pair == "/-":
                depth = 1
                visible.extend("  ")
                cursor += 2
            elif pair == "--":
                break
            else:
                visible.append(line[cursor])
                cursor += 1
        code = "".join(visible)
        if not code.strip():
            continue
        match = IMPORT.fullmatch(code)
        if match:
            dependencies.append(match.group(1))
            continue
        if HEADER_END.match(code.lstrip()):
            return dependencies
        raise ValueError(f"Unsupported Lean header syntax: {path}:{line_number}: {line}")
    if depth:
        raise ValueError(f"Unterminated Lean header comment: {path}")
    return dependencies

GIB = 1024 ** 3
BUILD_INPUTS = ("CheckProject.ps1", "CheckLean.ps1", "lean-toolchain", "lakefile.toml",
                "lake-manifest.json", "verification/VerifyAxiomAudit.ps1",
                "verification/CheckMainClosure.ps1", "verification/BuildLean.py")


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest().upper()


def atomic_replace_checkpoint(temporary: Path, path: Path) -> None:
    """Retry transient sharing locks without weakening atomic replacement."""
    for attempt in range(50):
        try:
            os.replace(temporary, path)
            return
        except PermissionError:
            if attempt == 49:
                raise
            time.sleep(0.1)


def available_memory() -> int | None:
    if os.name == "nt":
        class MemoryStatus(ctypes.Structure):
            _fields_ = [("length", ctypes.c_ulong), ("load", ctypes.c_ulong)] + [
                (name, ctypes.c_ulonglong) for name in
                ("total", "available", "page_total", "page_available", "virtual_total", "virtual_available", "extended")]
        state = MemoryStatus()
        state.length = ctypes.sizeof(state)
        return int(state.available) if ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(state)) else None
    try:
        return os.sysconf("SC_AVPHYS_PAGES") * os.sysconf("SC_PAGE_SIZE")
    except (ValueError, OSError, AttributeError):
        return None


def graph(project: Path):
    paths = {p.stem: p for p in project.glob("*.lean")}
    for folder in ("GinibreProducts", "Audit"):
        for path in (project / folder).rglob("*.lean"):
            paths[path.relative_to(project).with_suffix("").as_posix().replace("/", ".")] = path
    imports = {}
    for name, path in paths.items():
        dependencies = []
        for dep in canonical_imports(path):
            if (dep in ("GinibreProducts", "Audit") or
                    dep.startswith(("GinibreProducts.", "Audit."))) and dep not in paths:
                raise ValueError(f"Missing local source for {dep}")
            if dep in paths:
                dependencies.append(dep)
        imports[name] = dependencies
    order, visiting, done = [], set(), set()
    def visit(name):
        if name in done:
            return
        if name in visiting:
            raise ValueError(f"Import cycle at {name}")
        visiting.add(name)
        for dep in imports[name]:
            visit(dep)
        visiting.remove(name)
        done.add(name)
        order.append(name)
    visit("Audit")
    rank = {name: 0 for name in order}
    for name in reversed(order):
        for dep in imports[name]:
            rank[dep] = max(rank[dep], rank[name] + 1)
    return paths, imports, order, rank


def run(project: Path, pwsh: str, jobs: int, resume: bool, allow_warnings: bool) -> int:
    started_utc = datetime.now(timezone.utc).isoformat()
    run_id = str(uuid.uuid4())
    input_rows = [f"{name}:{sha(project / name)}" for name in BUILD_INPUTS]
    input_rows += [f"warningsAsErrors:{not allow_warnings}", f"powerShell:{Path(pwsh).resolve()}"]
    if Path(pwsh).is_file():
        input_rows.append(f"powerShellSha256:{sha(Path(pwsh))}")
    input_hash = hashlib.sha256("\n".join(input_rows).encode()).hexdigest().upper()
    paths, imports, order, rank = graph(project)
    objects = {name: project / ".lake/build/lib/lean" / (name.replace(".", "/") + ".olean") for name in order}
    checkpoint_path = project / "verification/parallel-checkpoint.json"
    accepted = {}
    if resume:
        prior = checkpoint_path if checkpoint_path.exists() else project / "verification/cleanup-local-checks.json"
        if prior.exists():
            prior_data = json.loads(prior.read_text(encoding="utf-8-sig"))
            if prior_data.get("buildInputsSha256") == input_hash:
                accepted = {entry["module"]: entry for entry in prior_data.get("accepted", [])}
            else:
                print("Checkpoint inputs or warning policy changed; compiling a fresh closure.", flush=True)
    completed, records, object_hashes = set(), {}, {}
    source_hashes = {name: sha(paths[name]) for name in order}
    pending = set(order)
    active = {}
    failed = []
    warning_modules = set()
    reused = 0
    logs = project / "verification/parallel-module-logs"
    logs.mkdir(parents=True, exist_ok=True)

    def dependencies_hash(name):
        rows = [f"{dep}:{source_hashes[dep]}:{object_hashes[dep]}" for dep in imports[name]]
        return hashlib.sha256("\n".join(rows).encode()).hexdigest().upper()

    def save(complete=False):
        payload = {"complete": complete, "warningsAsErrors": not allow_warnings,
                   "modules": len(order), "completed": len(completed), "reused": reused,
                   "warningCount": len(warning_modules), "warningModules": sorted(warning_modules),
                   "runId": run_id, "startedUtc": started_utc, "buildInputsSha256": input_hash,
                   "scope": "cleanup checkpoint; final frozen certificate requires a fresh run",
                   "updatedUtc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                   "accepted": list(records.values())}
        temporary = checkpoint_path.with_suffix(".tmp")
        temporary.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        atomic_replace_checkpoint(temporary, checkpoint_path)

    def compile_module(name):
        relative = paths[name].relative_to(project).as_posix()
        output = objects[name].relative_to(project).as_posix()
        log = logs / (name + ".log")
        objects[name].parent.mkdir(parents=True, exist_ok=True)
        old_stat = objects[name].stat() if objects[name].exists() else None
        old_stamp = (old_stat.st_mtime_ns, old_stat.st_size) if old_stat else None
        with log.open("wb") as stream:
            process = subprocess.Popen([pwsh, "-NoProfile", "-File", str(project / "CheckLean.ps1"),
                                        "-Source", relative, "-Output", output], cwd=project,
                                       stdout=stream, stderr=subprocess.STDOUT,
                                       creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
            code = process.wait()
        output_text = log.read_text(encoding="utf-8-sig", errors="replace")
        if code == 0:
            new_stat = objects[name].stat() if objects[name].exists() else None
            new_stamp = (new_stat.st_mtime_ns, new_stat.st_size) if new_stat else None
            if new_stamp is None or new_stamp == old_stamp:
                code = 1
                output_text += "\nBuild error: successful checker did not produce a fresh object.\n"
                log.write_text(output_text, encoding="utf-8")
        return code, output_text

    def accept(name, dep_hash, warning_free):
        if sha(paths[name]) != source_hashes[name]:
            raise RuntimeError(f"Source changed during compilation: {name}")
        object_hashes[name] = sha(objects[name])
        records[name] = {"module": name, "sourceSha256": source_hashes[name],
                         "objectSha256": object_hashes[name], "dependenciesSha256": dep_hash,
                         "warningFree": warning_free}
        if not warning_free:
            warning_modules.add(name)
        completed.add(name)
        save()

    print(f"Dependency scheduler: up to {jobs} Lean processes, two threads each; {len(order)} modules.", flush=True)
    save()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        try:
            while pending or active:
                progressed = True
                while progressed and not failed:
                    progressed = False
                    ready = sorted((name for name in pending if all(dep in completed for dep in imports[name])),
                                   key=lambda name: (-rank[name], name))
                    for name in ready:
                        dep_hash = dependencies_hash(name)
                        prior = accepted.get(name)
                        if (prior and prior.get("sourceSha256") == source_hashes[name]
                                and prior.get("dependenciesSha256") == dep_hash and objects[name].exists()
                                and prior.get("objectSha256") == sha(objects[name])
                                and isinstance(prior.get("warningFree"), bool)
                                and (allow_warnings or prior["warningFree"] is True)):
                            pending.remove(name)
                            reused += 1
                            accept(name, dep_hash, prior["warningFree"])
                            progressed = True
                            continue
                        if len(active) >= jobs:
                            break
                        free = available_memory()
                        warming = sum(time.monotonic() - started < 10 for _, _, started in active.values())
                        if active and free is not None and free < (6 + warming) * GIB:
                            break
                        pending.remove(name)
                        future = pool.submit(compile_module, name)
                        active[future] = (name, dep_hash, time.monotonic())
                        print(f"Starting {name} [{len(active)}/{jobs} running; {len(completed)}/{len(order)} complete]", flush=True)
                        progressed = True
                if not active:
                    if failed:
                        break
                    if pending:
                        raise RuntimeError("No compilable module remains; dependency scheduling stalled.")
                    break
                finished, _ = wait(active, timeout=1, return_when=FIRST_COMPLETED)
                for future in finished:
                    name, dep_hash, _ = active.pop(future)
                    code, output = future.result()
                    print(f"Checking {name}", flush=True)
                    print(output, end="" if output.endswith("\n") else "\n", flush=True)
                    if code:
                        failed.append(name)
                        print(f"Checkpoint at {name}: exit {code}; remaining active compilers will finish safely.", flush=True)
                    else:
                        warning_free = ": warning:" not in output
                        accept(name, dep_hash, warning_free)
                        diagnostic = " (warnings recorded)" if not warning_free else ""
                        print(f"Completed {name}{diagnostic} [{len(completed)}/{len(order)}; {reused} reused]", flush=True)
        except BaseException:
            # Stop dispatching, then join all in-flight compiler processes.
            for future in active:
                future.result()
            save()
            raise
    if failed:
        save()
        print("Resolve diagnostics before resuming: " + ", ".join(failed), flush=True)
        return 1
    for name in order:
        if sha(paths[name]) != source_hashes[name] or sha(objects[name]) != object_hashes[name]:
            raise RuntimeError(f"A completed source or object changed: {name}")
    if warning_modules and not allow_warnings:
        save()
        print(f"Compiled all {len(order)} local modules, but strict verification requires zero warnings.", flush=True)
        print("Resolve warnings before resuming: " + ", ".join(sorted(warning_modules)), flush=True)
        return 1
    save(complete=True)
    print(f"Verified {len(order)} local modules, including the root audit closure.", flush=True)
    return 0


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    sys.stderr.reconfigure(encoding="utf-8", errors="replace")
    parser = argparse.ArgumentParser()
    parser.add_argument("--project", type=Path, required=True)
    parser.add_argument("--pwsh", required=True)
    parser.add_argument("--jobs", type=int, choices=range(1, 13), default=12)
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--allow-warnings", action="store_true")
    args = parser.parse_args()
    try:
        sys.exit(run(args.project.resolve(), args.pwsh, args.jobs, args.resume, args.allow_warnings))
    except Exception as error:
        print(f"Build failed: {error}", file=sys.stderr, flush=True)
        sys.exit(1)
