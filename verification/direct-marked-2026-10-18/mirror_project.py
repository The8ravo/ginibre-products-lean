"""Mirror an exact final private Site commit and a small explicit evidence list.

Default is a read-only plan. --apply copies regular files only, creates parent
directories as needed, and never deletes files or mutates either Git repository.
Run after final private Site packaging; use its full commit SHA unchanged.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import shutil
import sys

sys.dont_write_bytecode = True
from delivery_guard import (ARCHIVE_NAME, HERE, ROOT, SITE, committed_site_files,
                            git, require, safe_path, sha_file, verify_certificate,
                            verify_manuscript, verify_site_bytes)

# No recursive evidence copy. In particular, staged Lean source mirrors, page
# renders, large proof data, runtime directories and credentials are excluded.
REQUIRED_EVIDENCE = (
    "final-math-review.md",
    "final-readability-review.md",
    "pdf-review.json",
    "pdf-review.md",
    "pdf-figure-identity.json",
    "site-scope-audit.md",
    "integration.json",
    "delivery_guard.py",
    "mirror_project.py",
    "final_repository_check.py",
    "delivery-instructions.md",
)
MAX_EXTRA_EVIDENCE = 40
MAX_SINGLE_EVIDENCE_BYTES = 4 * 1024 * 1024
MAX_TOTAL_EVIDENCE_BYTES = 12 * 1024 * 1024
EVIDENCE_SUFFIXES = {".md", ".json", ".log", ".ps1", ".py", ".lean"}


def evidence_files(extras: list[str]) -> list[tuple[str, Path]]:
    require(len(extras) <= MAX_EXTRA_EVIDENCE, "Too many extra review files")
    names = list(REQUIRED_EVIDENCE) + extras
    require(len(names) == len(set(names)), "Duplicate evidence file")
    result = []
    for name in names:
        path = safe_path(HERE, name)
        require(path.is_file(), f"Missing explicit review evidence: {name}")
        require(path.suffix.lower() in EVIDENCE_SUFFIXES,
                f"Unsupported review evidence type: {name}")
        require(path.stat().st_size <= MAX_SINGLE_EVIDENCE_BYTES,
                f"Large review evidence is not part of this curated archive: {name}")
        require(not any(token in part.casefold() for part in Path(name).parts
                        for token in ("credential", "secret", "token")),
                f"Sensitive-looking evidence filename refused: {name}")
        result.append((name, path))
    require(sum(path.stat().st_size for _, path in result) <= MAX_TOTAL_EVIDENCE_BYTES,
            "Curated evidence archive exceeds its size limit")
    return result


def copy_verified(source: Path, target: Path, expected_sha: str) -> None:
    require(sha_file(source) == expected_sha, f"Source changed during delivery: {source}")
    require(not target.exists() or target.is_file(), f"Destination is not a regular file: {target}")
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(source, target)
    require(sha_file(target) == expected_sha, f"Mirrored bytes differ: {target}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--site-commit", required=True)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--plan", action="store_true", help="Explicit read-only plan (the default)")
    mode.add_argument("--apply", action="store_true", help="Copy only after every guard passes")
    parser.add_argument("--required-module", action="append", default=[],
                        help="Require this new module in the fresh certificate (repeatable)")
    parser.add_argument("--extra-evidence", action="append", default=[],
                        help="One explicit final audit/manifest under this review (repeatable)")
    arguments = parser.parse_args()

    names = committed_site_files(arguments.site_commit)
    verify_site_bytes(names)
    _certificate, proof = verify_certificate(tuple(arguments.required_module))
    manuscript = verify_manuscript()
    evidence = evidence_files(arguments.extra_evidence)
    site_hashes = {name: sha_file(safe_path(SITE, name, site_file=True)) for name in names}
    evidence_hashes = {name: sha_file(path) for name, path in evidence}
    root_site_names = {
        item.decode("utf-8").removeprefix("website/")
        for item in git(ROOT, "ls-files", "-z", "--", "website/").split(b"\0") if item
    }
    archive = ROOT / "verification" / ARCHIVE_NAME
    # Validate every absolute destination before any copy or directory creation.
    destinations = [(name, safe_path(ROOT / "website", name, site_file=True)) for name in names]
    archive_destinations = [(name, safe_path(archive, name)) for name, _ in evidence]
    for _, target in destinations + archive_destinations:
        target.resolve().relative_to(ROOT.resolve())
        require(not target.exists() or target.is_file(), f"Destination is not a regular file: {target}")
    manifest = safe_path(archive, "mirror-manifest.json")
    require(not manifest.exists() or manifest.is_file(), f"Manifest destination is not a regular file: {manifest}")

    report = {
        "mode": "applied" if arguments.apply else "read-only-plan",
        "checkedUtc": datetime.now(timezone.utc).isoformat(),
        "siteCommit": arguments.site_commit.lower(),
        "siteFiles": len(names),
        "siteCommittedBytesVerified": True,
        "proof": proof,
        "manuscript": manuscript,
        "archiveDirectory": str(archive),
        "reviewFiles": [{"path": name, "sha256": evidence_hashes[name],
                         "bytes": path.stat().st_size} for name, path in evidence],
        "preservedRootOnlyWebsiteFiles": sorted(root_site_names - set(names)),
        "deletedFiles": [],
        "gitMutations": [],
    }
    if arguments.apply:
        # All integrity checks above finish before the first production write.
        for name, target in destinations:
            copy_verified(safe_path(SITE, name, site_file=True), target, site_hashes[name])
        for name, target in archive_destinations:
            copy_verified(safe_path(HERE, name), target, evidence_hashes[name])
        # Recheck the source commit after copying; a concurrent change fails the run.
        require(committed_site_files(arguments.site_commit) == names,
                "Site committed file list changed during delivery")
        verify_site_bytes(names)
        manifest.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
