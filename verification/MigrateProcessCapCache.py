"""Migrate development candidates for the reviewed eight-to-twelve cap edit.

Run only after all old compilers have drained. This helper invokes no compiler
or shell, preserves the immutable original checkpoint, and migrates no final
certificate. The Desktop final checker must still run fresh without reuse.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import tempfile


BUILD_INPUTS = ("CheckProject.ps1", "CheckLean.ps1", "lean-toolchain", "lakefile.toml",
                "lake-manifest.json", "verification/VerifyAxiomAudit.ps1",
                "verification/CheckMainClosure.ps1", "verification/BuildLean.py")
MEMORY_GUARD = b"(6 + warming) * GIB"
REPLACEMENTS = {
    "CheckProject.ps1": [(b"[ValidateRange(1,8)][int]$Jobs = 8", b"[ValidateRange(1,12)][int]$Jobs = 12")],
    "CheckLean.ps1": [
        (b"$compilerSlotCount = 8", b"$compilerSlotCount = 12"),
        (b"one of eight shared compiler slots", b"one of twelve shared compiler slots")],
    "verification/BuildLean.py": [(b"choices=range(1, 9), default=8", b"choices=range(1, 13), default=12")],
}


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest().upper()


def staged_json(path: Path, value: dict) -> Path:
    """Write a complete sibling temporary file for later atomic publication."""
    descriptor, name = tempfile.mkstemp(prefix=path.name + ".", suffix=".tmp", dir=path.parent)
    temporary = Path(name)
    try:
        with os.fdopen(descriptor, "w", encoding="utf-8", newline="\n") as stream:
            json.dump(value, stream, indent=2)
            stream.write("\n")
            stream.flush()
            os.fsync(stream.fileno())
    except BaseException:
        temporary.unlink(missing_ok=True)
        raise
    return temporary


def migrate(project: Path, pwsh: Path) -> dict:
    project = project.resolve(strict=True)
    verification = project / "verification"
    saved = verification / "process-cap-original-tools"
    original_path = verification / "process-cap-checkpoint-original.json"
    before_path = verification / "process-cap-before.json"
    checkpoint_path = verification / "parallel-checkpoint.json"
    evidence_path = verification / "process-cap-migration.json"
    if evidence_path.exists():
        raise ValueError("Process-cap migration evidence already exists; review before retrying.")
    original_bytes = original_path.read_bytes()
    original_hash = digest(original_bytes)
    if digest(checkpoint_path.read_bytes()) != original_hash:
        raise ValueError("The active checkpoint differs from the immutable original copy.")

    before_bytes = before_path.read_bytes()
    before_rows = json.loads(before_bytes.decode("utf-8-sig"))
    if not isinstance(before_rows, list) or len(before_rows) != len(BUILD_INPUTS):
        raise ValueError("The process-cap input snapshot must contain exactly eight entries.")
    before = {row["path"]: row["sha256"] for row in before_rows}
    if len(before) != len(BUILD_INPUTS) or set(before) != set(BUILD_INPUTS):
        raise ValueError("Unexpected or repeated original verification inputs.")
    old_hashes, new_hashes = {}, {}
    for relative in BUILD_INPUTS:
        old = (saved / relative.replace("/", "__")).read_bytes()
        new = (project / relative).read_bytes()
        expected = old
        for before_edit, after_edit in REPLACEMENTS.get(relative, []):
            if expected.count(before_edit) != 1:
                raise ValueError("An original process-cap edit anchor is not unique: " + relative)
            expected = expected.replace(before_edit, after_edit, 1)
        if relative == "verification/BuildLean.py" and (
                old.count(MEMORY_GUARD) != 1 or new.count(MEMORY_GUARD) != 1):
            raise ValueError("The reviewed memory-admission guard must remain unchanged.")
        if new != expected:
            raise ValueError("A verification input changed beyond the exact process-cap edits: " + relative)
        old_hashes[relative], new_hashes[relative] = digest(old), digest(new)
        if before[relative] != old_hashes[relative]:
            raise ValueError("The original tool snapshot does not match its recorded hash: " + relative)

    pwsh = pwsh.resolve(strict=True)
    shell_hash = digest(pwsh.read_bytes())
    common = ["warningsAsErrors:True", f"powerShell:{pwsh}", f"powerShellSha256:{shell_hash}"]
    def inputs_hash(hashes):
        return digest("\n".join([f"{name}:{hashes[name]}" for name in BUILD_INPUTS] + common).encode())
    old_input_hash, new_input_hash = inputs_hash(old_hashes), inputs_hash(new_hashes)
    checkpoint = json.loads(original_bytes.decode("utf-8-sig"))
    if checkpoint.get("warningsAsErrors") is not True or checkpoint.get("buildInputsSha256") != old_input_hash:
        raise ValueError("The checkpoint does not bind the exact original inputs, strict policy and shell.")

    spec = importlib.util.spec_from_file_location("process_cap_migration_scheduler", project / "verification/BuildLean.py")
    if spec is None or spec.loader is None:
        raise ValueError("Cannot read the validated scheduler module.")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    if module.BUILD_INPUTS != BUILD_INPUTS:
        raise ValueError("The scheduler verification-input contract differs.")
    paths, imports, order, _ = module.graph(project)
    entries = checkpoint.get("accepted", [])
    accepted = {entry["module"]: entry for entry in entries}
    if (len(accepted) != len(entries) or not set(accepted) <= set(order)
            or checkpoint.get("completed") != len(entries) or checkpoint.get("modules") != len(order)):
        raise ValueError("Unexpected, repeated or incorrectly counted checkpoint modules.")
    source_hashes, object_hashes = {}, {}
    for name, entry in accepted.items():
        if not isinstance(entry.get("warningFree"), bool):
            raise ValueError("Missing warning policy result: " + name)
        if not all(dep in accepted for dep in imports[name]):
            raise ValueError("The original checkpoint is not dependency-closed: " + name)
        rows = [f"{dep}:{accepted[dep]['sourceSha256']}:{accepted[dep]['objectSha256']}" for dep in imports[name]]
        if digest("\n".join(rows).encode()) != entry["dependenciesSha256"]:
            raise ValueError("An original import digest is invalid: " + name)
        obj = project / ".lake/build/lib/lean" / (name.replace(".", "/") + ".olean")
        if not obj.is_file() or digest(obj.read_bytes()) != entry["objectSha256"]:
            raise ValueError("An original compiled object changed: " + name)
        source_hashes[name] = digest(paths[name].read_bytes())
        object_hashes[name] = entry["objectSha256"]

    retained, retained_names, excluded = [], set(), []
    for name in order:
        if name not in accepted:
            continue
        entry = accepted[name]
        reasons = []
        if source_hashes[name] != entry["sourceSha256"]:
            reasons.append("source-changed")
        if entry["warningFree"] is not True:
            reasons.append("warningful")
        excluded_dependencies = [dep for dep in imports[name] if dep not in retained_names]
        if excluded_dependencies:
            reasons.append("excluded-dependency")
        if reasons:
            excluded.append({"module": name, "reasons": reasons,
                             "excludedDependencies": excluded_dependencies})
        else:
            retained.append(entry)
            retained_names.add(name)

    evidence = {
        "kind": "process-cap-only", "oldLimit": 8, "newLimit": 12,
        "leanThreadsPerProcessUnchanged": 2, "memoryGuardUnchanged": MEMORY_GUARD.decode(),
        "warmingSecondsUnchanged": 10, "matureAdmissionGiBUnchanged": 6,
        "matureHeadroomGiBUnchanged": 4, "incomingWorkerGiBUnchanged": 2,
        "additionalWarmingWorkerGiBUnchanged": 1,
        "checkingRulesAndCompilerArgumentsUnchanged": True,
        "originalCheckpointSha256": original_hash, "beforeSnapshotSha256": digest(before_bytes),
        "oldBuildInputsSha256": old_input_hash, "newBuildInputsSha256": new_input_hash,
        "oldToolHashes": old_hashes, "newToolHashes": new_hashes,
        "powerShellPath": str(pwsh), "powerShellSha256": shell_hash,
        "originalAcceptedRecords": len(entries), "retainedRecords": len(retained),
        "retainedModules": [entry["module"] for entry in retained],
        "excludedRecords": len(excluded), "excluded": excluded,
        "strictDependencyClosedCandidates": True,
        "finalCertificateMigrated": False, "finalFreshBuildStillRequired": True,
        "migratedUtc": datetime.now(timezone.utc).isoformat(),
    }
    checkpoint.update(buildInputsSha256=new_input_hash, accepted=retained, completed=len(retained),
                      complete=False, warningCount=0, warningModules=[], processCapMigration=evidence)
    checkpoint_temp = staged_json(checkpoint_path, checkpoint)
    evidence_temp = None
    try:
        evidence_temp = staged_json(evidence_path, evidence)
        # Recheck every frozen input and candidate immediately before publishing.
        for relative in BUILD_INPUTS:
            if digest((project / relative).read_bytes()) != new_hashes[relative]:
                raise ValueError("A verification input changed during migration: " + relative)
            if digest((saved / relative.replace("/", "__")).read_bytes()) != old_hashes[relative]:
                raise ValueError("An original tool snapshot changed during migration: " + relative)
        if digest(pwsh.read_bytes()) != shell_hash or digest(before_path.read_bytes()) != digest(before_bytes):
            raise ValueError("The shell or original input list changed during migration.")
        for name in accepted:
            obj = project / ".lake/build/lib/lean" / (name.replace(".", "/") + ".olean")
            if digest(paths[name].read_bytes()) != source_hashes[name] or digest(obj.read_bytes()) != object_hashes[name]:
                raise ValueError("A source or compiled object changed during migration: " + name)
        if digest(original_path.read_bytes()) != original_hash or digest(checkpoint_path.read_bytes()) != original_hash:
            raise ValueError("The active or immutable original checkpoint changed during migration.")
        # Both files are complete before publication. The checkpoint embeds the
        # full evidence, including if interruption occurs between the replaces.
        os.replace(checkpoint_temp, checkpoint_path)
        os.replace(evidence_temp, evidence_path)
    finally:
        checkpoint_temp.unlink(missing_ok=True)
        if evidence_temp is not None:
            evidence_temp.unlink(missing_ok=True)
    return evidence


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--project", type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument("--pwsh", type=Path, required=True)
    args = parser.parse_args()
    result = migrate(args.project, args.pwsh)
    print(json.dumps({name: result[name] for name in
                     ("retainedRecords", "excludedRecords", "finalCertificateMigrated")}))
