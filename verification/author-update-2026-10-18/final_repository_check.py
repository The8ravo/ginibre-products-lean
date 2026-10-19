"""Static index/HEAD byte integrity for the author update; no Lean recheck.

The prior certificate is historical. Retained source continuity, exact author
artifacts, Site blobs, archive evidence and the two deletions are checked only.
"""
from __future__ import annotations
import argparse
from datetime import datetime, timezone
import json
import sys
sys.dont_write_bytecode = True
from delivery_guard import (ALLOWED_REMOVALS, ARCHIVE_NAME, CERTIFICATE_PATH, HERE,
    ROOT, SITE, committed_site_files, git, git_blobs, read_json, regular_git_view,
    require, safe_path, sha_bytes, sha_file, verify_manuscript, verify_site_bytes,
    verify_static_continuity)
from mirror_project import REQUIRED_EVIDENCE


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--site-commit", required=True)
    parser.add_argument("--head", action="store_true", help="Check final HEAD instead of staged index")
    args = parser.parse_args()
    prefix = "HEAD:" if args.head else ":"
    names = committed_site_files(args.site_commit)
    verify_site_bytes(names)
    certificate, continuity, sources = verify_static_continuity()
    manuscript = verify_manuscript()
    paths, expected = list(sources), list(sources.values())
    for tool in certificate["tools"]:
        paths.append(tool["path"])
        expected.append(tool["sha256"].lower())
    for name in (CERTIFICATE_PATH, certificate["buildLog"], certificate["auditLog"],
                 "product RMT.tex", "product RMT.pdf"):
        paths.append(name)
        expected.append(sha_file(ROOT / name))
    # Root's author TeX resolves these external files before its embedded
    # fallback. Bind every vector asset and native figure source in Git too.
    root_figure_files = []
    for name in names:
        if name.startswith("dist/figures/"):
            target = "figures/" + name.removeprefix("dist/figures/")
        elif name.startswith("scripts/figure_sources/"):
            target = "figures/source/" + name.removeprefix("scripts/figure_sources/")
        else:
            continue
        raw = safe_path(SITE, name, site_file=True).read_bytes()
        require(safe_path(ROOT, target).read_bytes() == raw,
                "Root author figure asset differs from Site: " + target)
        paths.append(target)
        expected.append(sha_bytes(raw))
        root_figure_files.append(target)
    archive_prefix = "verification/" + ARCHIVE_NAME + "/"
    archive = ROOT / "verification" / ARCHIVE_NAME
    manifest_path = safe_path(archive, "mirror-manifest.json")
    manifest = read_json(manifest_path)
    require(manifest.get("mode") == "applied"
            and manifest.get("siteCommit") == args.site_commit.lower()
            and manifest.get("staticContinuity") == continuity
            and manifest.get("manuscript") == manuscript
            and manifest.get("leanCommandsExecuted") is False
            and manifest.get("currentFullVerificationClaimed") is False,
            "Applied mirror manifest does not bind this static author update")
    records = manifest["reviewFiles"]
    record_names = [record["path"] for record in records]
    require(len(records) == len(set(record_names)) and set(REQUIRED_EVIDENCE) <= set(record_names),
            "Archived evidence is missing or duplicated")
    for record in records:
        path = safe_path(archive, record["path"])
        require(sha_file(path) == record["sha256"].lower() and path.stat().st_size == record["bytes"],
                "Archived evidence changed: " + record["path"])
        paths.append(archive_prefix + record["path"])
        expected.append(record["sha256"].lower())
    paths.append(archive_prefix + "mirror-manifest.json")
    expected.append(sha_file(manifest_path))
    regular_git_view(ROOT, paths + ["website/" + name for name in names], head=args.head)
    # Absence must be staged/committed as well as present in the working tree.
    command = ("ls-tree", "-r", "--name-only", "-z", "HEAD") if args.head else ("ls-files", "-z")
    selected = {n.decode("utf-8") for n in git(ROOT, *command).split(b"\0") if n}
    selected_sources = {name for name in selected if name.endswith(".lean")
                        and (name.startswith("GinibreProducts/") or name.startswith("Audit/")
                             or "/" not in name)}
    require(selected_sources == set(sources),
            "Selected Git source set differs from the exact 578 statically compared sources")
    deleted_paths = list(ALLOWED_REMOVALS) + ["website/dist/sources/" + n for n in ALLOWED_REMOVALS]
    require(all(name not in selected and not safe_path(ROOT, name).exists() for name in deleted_paths),
            "Both obsolete sources and website copies must be absent from this Git view")
    blobs = git_blobs(ROOT, [prefix + path for path in paths])
    mismatches = [{"path": path, "expectedSha256": want, "gitSha256": sha_bytes(raw)}
                  for path, want, raw in zip(paths, expected, blobs, strict=True) if sha_bytes(raw) != want]
    site_blobs = git_blobs(SITE, ["HEAD:" + name for name in names])
    root_blobs = git_blobs(ROOT, [prefix + "website/" + name for name in names])
    mismatches.extend({"path": "website/" + name, "siteSha256": sha_bytes(a), "rootSha256": sha_bytes(b)}
                      for name, a, b in zip(names, site_blobs, root_blobs, strict=True) if a != b)
    report = {"status": "passed" if not mismatches else "failed",
        "view": "HEAD" if args.head else "index", "checkedUtc": datetime.now(timezone.utc).isoformat(),
        "siteCommit": args.site_commit.lower(), "staticContinuity": continuity,
        "currentSourcesCompared": len(sources), "historicalCertificateModules": 580,
        "publishedSiteFiles": len(names), "archivedReviewFiles": len(records),
        "rootFigureFilesCompared": len(root_figure_files),
        "confirmedDeletedPaths": deleted_paths, "manuscript": manuscript,
        "mismatches": mismatches, "leanCommandsExecuted": False,
        "currentFullVerificationClaimed": False}
    (HERE / ("repository-head-check.json" if args.head else "repository-index-check.json")).write_text(
        json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2, ensure_ascii=False))
    raise SystemExit(bool(mismatches))


if __name__ == "__main__":
    main()
