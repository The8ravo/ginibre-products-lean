"""Preserve a development checkpoint across the reviewed four-to-eight upgrade.

Only exact concurrency-limit edits are compatible. Compiler arguments, checking
rules and all other verification inputs must be byte-identical. This migrates
no final certificate: CheckMainClosure still requires a fresh run with no reuse.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
from pathlib import Path


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest().upper()


def migrate(project: Path, pwsh: Path) -> dict:
    saved = project / "verification/concurrency-upgrade-original-tools"
    spec = importlib.util.spec_from_file_location("current_scheduler", project / "verification/BuildLean.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    replacements = {
        "CheckProject.ps1": [(b"[ValidateRange(1,4)][int]$Jobs = 4", b"[ValidateRange(1,8)][int]$Jobs = 8")],
        "CheckLean.ps1": [
            (b"$compilerSlotCount = 4", b"$compilerSlotCount = 8"),
            (b"one of four shared compiler slots", b"one of eight shared compiler slots"),
            (b"occupies one of the four leases instead of becoming an uncounted fifth job.",
             b"occupies one of the bounded leases instead of becoming an uncounted job.")],
        "verification/BuildLean.py": [(b"choices=range(1, 5), default=4", b"choices=range(1, 9), default=8")],
    }
    old_hashes, new_hashes = {}, {}
    for relative in module.BUILD_INPUTS:
        old = (saved / relative.replace("/", "__")).read_bytes()
        new = (project / relative).read_bytes()
        expected = old
        for before, after in replacements.get(relative, []):
            if expected.count(before) != 1:
                raise ValueError("Unexpected concurrency edit anchor: " + relative)
            expected = expected.replace(before, after, 1)
        if new != expected:
            raise ValueError("A verification input changed beyond concurrency limits: " + relative)
        old_hashes[relative], new_hashes[relative] = digest(old), digest(new)

    pwsh = pwsh.resolve(strict=True)
    common = ["warningsAsErrors:True", f"powerShell:{pwsh}", f"powerShellSha256:{digest(pwsh.read_bytes())}"]
    def inputs_hash(hashes):
        return digest("\n".join([f"{n}:{hashes[n]}" for n in module.BUILD_INPUTS] + common).encode())
    checkpoint_path = project / "verification/parallel-checkpoint.json"
    original_bytes = checkpoint_path.read_bytes()
    checkpoint = json.loads(original_bytes.decode("utf-8-sig"))
    if checkpoint.get("warningsAsErrors") is not True or checkpoint.get("buildInputsSha256") != inputs_hash(old_hashes):
        raise ValueError("The old checkpoint does not bind the exact original checking inputs and shell.")
    paths, imports, order, _ = module.graph(project)
    entries = checkpoint.get("accepted", [])
    accepted = {entry["module"]: entry for entry in entries}
    if len(accepted) != len(entries) or not set(accepted) <= set(order):
        raise ValueError("Unexpected or repeated checkpoint modules.")
    retained, changed = [], []
    for name, entry in accepted.items():
        if not isinstance(entry.get("warningFree"), bool):
            raise ValueError("Missing warning policy result: " + name)
        obj = project / ".lake/build/lib/lean" / (name.replace(".", "/") + ".olean")
        if not obj.is_file() or digest(obj.read_bytes()) != entry["objectSha256"]:
            raise ValueError("A compiled object changed: " + name)
        if not all(dep in accepted for dep in imports[name]):
            raise ValueError("The old checkpoint is not dependency-closed: " + name)
        rows = [f"{d}:{accepted[d]['sourceSha256']}:{accepted[d]['objectSha256']}" for d in imports[name]]
        if digest("\n".join(rows).encode()) != entry["dependenciesSha256"]:
            raise ValueError("A recorded import digest is invalid: " + name)
        if digest(paths[name].read_bytes()) == entry["sourceSha256"]:
            retained.append(entry)
        else:
            changed.append(name)
    evidence = {
        "kind": "concurrency-limit-only", "oldLimit": 4, "newLimit": 8,
        "leanThreadsPerProcess": 2, "checkingRulesAndCompilerArgumentsUnchanged": True,
        "originalCheckpointSha256": digest(original_bytes),
        "oldBuildInputsSha256": inputs_hash(old_hashes), "newBuildInputsSha256": inputs_hash(new_hashes),
        "oldToolHashes": old_hashes, "newToolHashes": new_hashes,
        "retainedRecords": len(retained), "changedSourcesExcluded": changed,
        "finalCertificateMigrated": False, "finalFreshBuildStillRequired": True,
        "migratedUtc": datetime.now(timezone.utc).isoformat(),
    }
    (project / "verification/concurrency-upgrade-checkpoint-original.json").write_bytes(original_bytes)
    checkpoint.update(buildInputsSha256=inputs_hash(new_hashes), accepted=retained,
                      completed=len(retained), complete=False, concurrencyMigration=evidence)
    checkpoint_path.write_text(json.dumps(checkpoint, indent=2) + "\n", encoding="utf-8")
    (project / "verification/concurrency-upgrade-migration.json").write_text(
        json.dumps(evidence, indent=2) + "\n", encoding="utf-8")
    return evidence


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--project", type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument("--pwsh", type=Path, required=True)
    args = parser.parse_args()
    result = migrate(args.project.resolve(), args.pwsh)
    print(json.dumps({k: result[k] for k in ("retainedRecords", "changedSourcesExcluded", "finalCertificateMigrated")}))
