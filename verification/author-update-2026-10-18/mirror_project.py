"""Plan/apply the author-update mirror using static continuity only.

No Lean, compiler, checker, or test command is invoked. Apart from regular
copies, --apply removes exactly two manifest-bound obsolete website sources.
All other project-only website files remain. Git operations are read-only.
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
    git, obsolete_mirror_files, require, safe_path, sha_file,
    verify_manuscript, verify_site_bytes, verify_static_continuity)

REQUIRED_EVIDENCE = (
    "author-source-installed.json", "mathematical-delta-audit.json",
    "mathematical-delta-audit.md", "lean-pruning-manifest.json",
    "lean-cleanup-installed.json", "lean-pruning-review.md",
    "source-continuity.json", "cancelled-checkpoint.json", "fresh-console.log",
    "figure-qa.json", "pdf-review.json", "pdf-review.md",
    "native-compile.json",
    "pdf-qa/independent-visual-review.md", "author-update-2026-10-18.json",
    "delivery_guard.py", "mirror_project.py", "final_repository_check.py",
    "delivery-instructions.md",
)


def evidence_files(extras: list[str]) -> list[tuple[str, Path]]:
    require(len(extras) <= 35, "Too many explicit extra evidence files")
    names = list(REQUIRED_EVIDENCE) + extras
    require(len(names) == len(set(names)), "Duplicate evidence file")
    result = []
    for name in names:
        path = safe_path(HERE, name)
        require(path.is_file(), "Missing explicit final evidence: " + name)
        require(path.suffix.lower() in {".md", ".json", ".log", ".ps1", ".py", ".lean"},
                "Unexpected evidence file type: " + name)
        require(path.stat().st_size <= 4 * 1024 * 1024, "Oversized evidence file: " + name)
        require(not any(token in part.casefold() for part in Path(name).parts
                        for token in ("credential", "secret", "token")),
                "Sensitive-looking evidence path refused: " + name)
        result.append((name, path))
    require(sum(path.stat().st_size for _, path in result) <= 12 * 1024 * 1024,
            "Explicit evidence archive is too large")
    return result


def copy_verified(source: Path, target: Path, expected: str) -> None:
    require(sha_file(source) == expected, "Source changed before copy: " + str(source))
    require(not target.exists() or target.is_file(), "Destination is not a file: " + str(target))
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(source, target)
    require(sha_file(target) == expected, "Copied bytes differ: " + str(target))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--site-commit", required=True)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--plan", action="store_true", help="Read-only plan (default)")
    mode.add_argument("--apply", action="store_true")
    parser.add_argument("--extra-evidence", action="append", default=[])
    args = parser.parse_args()
    names = committed_site_files(args.site_commit)
    verify_site_bytes(names)
    _previous_certificate, continuity, _sources = verify_static_continuity()
    manuscript = verify_manuscript()
    obsolete = obsolete_mirror_files()
    require(not ({name for name, _, _ in obsolete} & set(names)),
            "Final Site tree still includes an obsolete source")
    evidence = evidence_files(args.extra_evidence)
    archive = ROOT / "verification" / ARCHIVE_NAME
    destinations = [(name, safe_path(ROOT / "website", name, site_file=True)) for name in names]
    archive_targets = [(name, safe_path(archive, name)) for name, _ in evidence]
    manifest_path = safe_path(archive, "mirror-manifest.json")
    for _, target in destinations + archive_targets + [("manifest", manifest_path)]:
        target.resolve().relative_to(ROOT.resolve())
        require(not target.exists() or target.is_file(), "Destination is not a file: " + str(target))
    site_hashes = {name: sha_file(safe_path(SITE, name, site_file=True)) for name in names}
    evidence_hashes = {name: sha_file(path) for name, path in evidence}
    root_only = {p.decode("utf-8").removeprefix("website/")
                 for p in git(ROOT, "ls-files", "-z", "--", "website/").split(b"\0") if p}
    planned_deletions = [{"path": "website/" + name, "oldSha256": digest,
                          "alreadyAbsent": not path.exists()}
                         for name, path, digest in obsolete]
    report = {
        "mode": "applied" if args.apply else "read-only-plan",
        "checkedUtc": datetime.now(timezone.utc).isoformat(),
        "siteCommit": args.site_commit.lower(), "siteFiles": len(names),
        "siteCommittedBytesVerified": True, "staticContinuity": continuity,
        "manuscript": manuscript, "archiveDirectory": str(archive),
        "reviewFiles": [{"path": name, "sha256": evidence_hashes[name],
                         "bytes": path.stat().st_size} for name, path in evidence],
        "authorizedObsoleteFiles": planned_deletions,
        "preservedRootOnlyWebsiteFiles": sorted(root_only - set(names) - {n for n, _, _ in obsolete}),
        "deletedFiles": [], "gitMutations": [],
        "leanCommandsExecuted": False, "currentFullVerificationClaimed": False,
    }
    if args.apply:
        for name, target in destinations:
            copy_verified(safe_path(SITE, name, site_file=True), target, site_hashes[name])
        for name, target in archive_targets:
            copy_verified(safe_path(HERE, name), target, evidence_hashes[name])
        # Only two literal allowlisted regular-file paths, checked against the
        # previous commit/manifest hash before any write, can be unlinked.
        for name, path, expected in obsolete:
            path.resolve().relative_to((ROOT / "website").resolve())
            path.resolve().relative_to(ROOT.resolve())
            if path.exists():
                require(path.is_file() and sha_file(path) == expected,
                        "Obsolete mirror changed; refusing deletion: " + str(path))
                path.unlink()
                report["deletedFiles"].append("website/" + name)
        require(committed_site_files(args.site_commit) == names, "Site changed during copy")
        verify_site_bytes(names)
        require(all(not path.exists() for _, path, _ in obsolete), "An obsolete mirror remains")
        manifest_path.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
