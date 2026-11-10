"""Build the private site's source index from actual Lean files and imports."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import shutil
from pathlib import Path
from generate_paper import strip_lean_comments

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

DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?P<mods>(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*)(?P<kind>theorem|lemma|def|abbrev|structure|class|inductive|instance)\s+(?P<name>[\w'.?!]+)")


MATHLIB_REVISION = "520045ab14e26149ee970e2e617ca04b09bde5d6"
PERMITTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
VERIFICATION_TOOLS = {"CheckProject.ps1", "CheckLean.ps1", "lean-toolchain", "lakefile.toml",
                      "lake-manifest.json", "verification/VerifyAxiomAudit.ps1", "verification/CheckMainClosure.ps1",
                      "verification/BuildLean.py"}
INCREMENTAL_AUDIT_TARGETS = {
    "GinibreProducts.mainTheorem", "GinibreProducts.mainSupremum",
    "GinibreProducts.traceComparisonWithWishart",
    "GinibreProducts.Ribbon.RetainedTracePacket.natCard_fibre_eq_endpointDiagramCount",
    "GinibreProducts.RetainedDiagramComparison.defectTerm_eq_sum_endpointDiagramCounts",
    "GinibreProducts.Limits.RetainedGraphIntegral.endpointSectorDiagram_limit",
    "GinibreProducts.RetainedDiagramComparison.retainedEndpointModerateDominated",
    "GinibreProducts.ActualCycleCounts.oneFaceCycleCount",
    "GinibreProducts.ActualCycleCounts.twoFaceCycleCount",
    "GinibreProducts.coeff_edgeTransfer_neg_log_det_eq_trace_sum",
}
AXIOM_REPORT = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", re.MULTILINE)


def record_matches(project: Path, receipt: dict, modules: list[dict]) -> bool:
    if not (receipt.get("compilerExitCode") == 0
            and receipt.get("mainTheoremProved") is True
            and receipt.get("mainSupremumProved") is True
            and receipt.get("auditedClosedTargets") == 2
            and receipt.get("modulesVerified") == len(modules)
            and receipt.get("mathlibRevision") == MATHLIB_REVISION
            and set(receipt.get("permittedAxioms", [])) == PERMITTED_AXIOMS):
        return False
    artifacts = receipt.get("artifacts", [])
    expected = {module["name"]: module for module in modules}
    if len(artifacts) != len(expected) or {a.get("module") for a in artifacts} != set(expected):
        return False
    for entry in artifacts:
        module = expected[entry["module"]]
        if entry.get("source") != module["path"] or entry.get("sourceSha256", "").lower() != module["sha256"]:
            return False
    tools = receipt.get("tools", [])
    if len(tools) != len(VERIFICATION_TOOLS) or {entry.get("path") for entry in tools} != VERIFICATION_TOOLS:
        return False
    for entry in tools:
        path = project / entry["path"]
        if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != entry.get("sha256", "").lower():
            return False
    for path_key, hash_key in (("buildLog", "buildLogSha256"), ("auditLog", "auditLogSha256")):
        relative = receipt.get(path_key)
        if not relative or Path(relative).is_absolute() or Path(relative).drive or ".." in Path(relative).parts:
            return False
        path = project / relative
        if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != receipt.get(hash_key, "").lower():
            return False
    return True


def certificate_matches(project: Path, receipt: dict, modules: list[dict]) -> bool:
    """Accept a fresh build record for the current source closure."""
    return (receipt.get("status") == "verified"
            and receipt.get("sourceClosureFreshlyBuilt") is True
            and receipt.get("mathlibTrackedTreeClean") is True
            and record_matches(project, receipt, modules))


def incremental_certificate_matches(project: Path, receipt: dict, modules: list[dict]) -> bool:
    """Accept a strict incremental build record for the current source closure."""
    reused = receipt.get("modulesReused")
    if not (receipt.get("status") == "incrementally-verified"
            and receipt.get("sourceClosureFreshlyBuilt") is False
            and receipt.get("warningsAsErrors") is True
            and receipt.get("warningCount") == 0
            and receipt.get("literalStatementChecksPassed") is True
            and type(reused) is int and 0 < reused <= len(modules)
            and record_matches(project, receipt, modules)):
        return False
    reports = AXIOM_REPORT.findall((project / receipt["auditLog"]).read_text(encoding="utf-8-sig"))
    return (len(reports) == len(INCREMENTAL_AUDIT_TARGETS)
            and {name for name, _ in reports} == INCREMENTAL_AUDIT_TARGETS
            and all({axiom.strip() for axiom in axioms.split(",")} <= PERMITTED_AXIOMS
                    for _, axioms in reports))


def publish_verification_downloads(project: Path, output: Path, receipt_path: Path,
                                   receipt: dict, fresh: bool) -> None:
    """Publish matching records, or remove only the two generated stale downloads."""
    downloads = output / "downloads"
    downloads.mkdir(parents=True, exist_ok=True)
    certificate = downloads / "verification.json"
    build_log = downloads / "verification-build.log"
    if fresh:
        shutil.copyfile(receipt_path, certificate)
        shutil.copyfile(project / receipt["buildLog"], build_log)
    else:
        certificate.unlink(missing_ok=True)
        build_log.unlink(missing_ok=True)


def build(project: Path, output: Path, repository_commit: str | None = None) -> dict:
    if repository_commit is not None and not re.fullmatch(r"[0-9a-fA-F]{40}", repository_commit):
        raise ValueError("Expected a 40-hex-digit GitHub commit")
    available = {p.relative_to(project).with_suffix("").as_posix().replace("/", "."): p
                 for folder in (project / "GinibreProducts", project / "Audit")
                 for p in folder.rglob("*.lean")}
    available.update({p.stem: p for p in project.glob("*.lean")})
    imports = {name: canonical_imports(path) for name, path in available.items()}
    for dependencies in imports.values():
        for dep in dependencies:
            if (dep in ("GinibreProducts", "Audit") or
                    dep.startswith(("GinibreProducts.", "Audit."))) and dep not in available:
                raise ValueError(f"Missing local source for {dep}")
    ordered, visiting, done = [], set(), set()

    def visit(name: str) -> None:
        if name in done:
            return
        if name in visiting:
            raise ValueError(f"Import cycle: {name}")
        visiting.add(name)
        for dep in imports[name]:
            if dep in available:
                visit(dep)
        visiting.remove(name)
        done.add(name)
        ordered.append(name)

    visit("Audit")
    modules, by_name = [], {}
    for name in ordered:
        path = available[name]
        relative = path.relative_to(project).as_posix()
        source = path.read_text(encoding="utf-8-sig")
        lines, stack, declarations = source.splitlines(), [], []
        for i, line in enumerate(strip_lean_comments(source).splitlines()):
            stripped = line.strip()
            namespace = re.fullmatch(r"namespace\s+([\w.]+)", stripped)
            if namespace:
                stack.append(namespace.group(1))
                continue
            if re.fullmatch(r"(?:noncomputable\s+)?section(?:\s+\w+)?", stripped):
                stack.append(None)
                continue
            if re.fullmatch(r"end(?:\s+[\w.]+)?", stripped):
                if stack:
                    stack.pop()
                continue
            match = DECL.match(line)
            if not match:
                continue
            short = match.group("name")
            prefix = ".".join(part for part in stack if part)
            full = short if short.startswith("GinibreProducts.") else ".".join(p for p in (prefix, short) if p)
            signature_lines = []
            for follow in lines[i:i + 36]:
                signature_lines.append(follow)
                if ":=" in follow or re.search(r"\bwhere\s*$", follow):
                    break
            signature = "\n".join(signature_lines).split(":=", 1)[0].strip()
            item = {"name": full, "line": i + 1, "kind": match.group("kind"),
                    "signature": signature, "private": "private" in match.group("mods")}
            declarations.append(item)
            if not item["private"]:
                by_name[full] = {**item, "module": name, "path": relative}
        destination = output / "sources" / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, destination)
        modules.append({"name": name, "path": relative, "lineCount": len(lines),
                        "category": name.split(".")[1] if name.startswith("GinibreProducts.") else "Audit",
                        "imports": [dep for dep in imports[name] if dep in done],
                        "sourceUrl": "sources/" + relative,
                        "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
                        "declarations": declarations})
    main = []
    for name, title in (("GinibreProducts.mainTheorem", "Uniform Gaussian comparison"),
                        ("GinibreProducts.mainSupremum", "Literal finite-supremum formulation")):
        item = by_name.get(name)
        if item is None:
            raise ValueError(f"Missing public main theorem {name}")
        main.append({**item, "title": title})
    latest = by_name.get("GinibreProducts.traceComparisonWithWishart")
    if latest is not None:
        main.append({**latest, "title": "Trace comparison and uniform moment bounds"})
    result = {"schemaVersion": 1,
              "repository": {"url": "https://github.com/The8ravo/ginibre-products-lean", "branch": "main", "visibility": "private"},
              "mainDeclarations": main, "modules": modules,
              "stats": {"modules": len(modules), "declarations": sum(len(m["declarations"]) for m in modules),
                        "declarationCountKind": "named source declarations", "leanVersion": "4.32.1",
                        "mathlibRevision": MATHLIB_REVISION}}
    if repository_commit is not None:
        result["repository"]["commit"] = repository_commit.lower()
    output.mkdir(parents=True, exist_ok=True)
    (output / "proof-data.json").write_text(json.dumps(result, ensure_ascii=False), encoding="utf-8")
    receipt_path = project / "verification" / "main-completion-verified.json"
    receipt = json.loads(receipt_path.read_text(encoding="utf-8-sig")) if receipt_path.exists() else {"status": "pending"}
    matched = certificate_matches(project, receipt, modules)
    incremental_path = project / "verification" / "main-completion-incremental-verified.json"
    if not matched and incremental_path.is_file():
        incremental = json.loads(incremental_path.read_text(encoding="utf-8-sig"))
        if incremental_certificate_matches(project, incremental, modules):
            receipt_path, receipt, matched = incremental_path, incremental, True
    summary = {k: receipt[k] for k in ("status", "checkedUtc", "compilerExitCode", "modulesVerified", "auditedClosedTargets",
                                        "permittedAxioms", "mathlibRevision", "mathlibTrackedTreeClean", "sourceClosureFreshlyBuilt",
                                        "modulesReused", "warningsAsErrors", "warningCount", "literalStatementChecksPassed") if k in receipt}
    if not matched:
        summary.update(status="pending", sourceClosureFreshlyBuilt=False)
    summary.update(certificateUrl="downloads/verification.json", buildLogUrl="downloads/verification-build.log")
    (output / "verification.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    publish_verification_downloads(project, output, receipt_path, receipt, matched)
    return {"modules": len(modules), "declarations": result["stats"]["declarations"], "verification": summary["status"]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--project", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--repository-commit")
    args = parser.parse_args()
    print(json.dumps(build(args.project.resolve(), args.output.resolve(), args.repository_commit)))
