"""Verify the staged index or final HEAD against the fresh proof and Site bytes.

The module count is derived from the final certificate. This script is read-only
with respect to both repositories; its JSON report is written in this review.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
import sys

sys.dont_write_bytecode = True
from delivery_guard import (ARCHIVE_NAME, CERTIFICATE_PATH, HERE, ROOT, SITE, committed_site_files,
                            git, git_blobs, read_json, regular_git_view, require, safe_path,
                            sha_bytes, sha_file, verify_certificate,
                            verify_manuscript, verify_site_bytes)
from mirror_project import REQUIRED_EVIDENCE


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--site-commit", required=True)
    parser.add_argument("--head", action="store_true",
                        help="Check final HEAD; default checks the staged Git index")
    parser.add_argument("--required-module", action="append", default=[])
    arguments = parser.parse_args()
    prefix = "HEAD:" if arguments.head else ":"
    names = committed_site_files(arguments.site_commit)
    verify_site_bytes(names)
    certificate, proof = verify_certificate(tuple(arguments.required_module))
    manuscript = verify_manuscript()
    paths = [a["source"] for a in certificate["artifacts"]]
    expected = [a["sourceSha256"].lower() for a in certificate["artifacts"]]
    paths.extend(t["path"] for t in certificate["tools"])
    expected.extend(t["sha256"].lower() for t in certificate["tools"])
    for path in (CERTIFICATE_PATH, certificate["buildLog"], certificate["auditLog"],
                 "product RMT.tex", "product RMT.pdf"):
        paths.append(path)
        expected.append(sha_file(ROOT / path))
    archive_prefix = "verification/" + ARCHIVE_NAME + "/"
    archive = ROOT / "verification" / ARCHIVE_NAME
    manifest_path = safe_path(archive, "mirror-manifest.json")
    manifest = read_json(manifest_path)
    require(manifest.get("mode") == "applied"
            and manifest.get("siteCommit") == arguments.site_commit.lower()
            and manifest.get("proof", {}).get("certificateSha256") == proof["certificateSha256"]
            and manifest.get("manuscript") == manuscript,
            "Delivery archive manifest does not bind this final Site/proof/manuscript")
    records = manifest.get("reviewFiles", [])
    record_names = [record["path"] for record in records]
    require(len(records) == len(set(record_names))
            and set(REQUIRED_EVIDENCE) <= set(record_names),
            "Delivery archive omits required evidence or has duplicate entries")
    for record in records:
        path = safe_path(archive, record["path"])
        require(sha_file(path) == record["sha256"].lower()
                and path.stat().st_size == record["bytes"],
                f"Archived review evidence differs: {record['path']}")
        paths.append(archive_prefix + record["path"])
        expected.append(record["sha256"].lower())
    paths.append(archive_prefix + "mirror-manifest.json")
    expected.append(sha_file(manifest_path))
    regular_git_view(ROOT, paths + ["website/" + name for name in names], head=arguments.head)
    root_blobs = git_blobs(ROOT, [prefix + path for path in paths])
    mismatches = [
        {"path": name, "expectedSha256": want, "gitSha256": sha_bytes(raw)}
        for name, want, raw in zip(paths, expected, root_blobs, strict=True)
        if sha_bytes(raw) != want
    ]
    site_blobs = git_blobs(SITE, ["HEAD:" + name for name in names])
    mirror_blobs = git_blobs(ROOT, [prefix + "website/" + name for name in names])
    mismatches.extend(
        {"path": "website/" + name, "siteSha256": sha_bytes(site_raw),
         "rootSha256": sha_bytes(root_raw)}
        for name, site_raw, root_raw in zip(names, site_blobs, mirror_blobs, strict=True)
        if site_raw != root_raw
    )
    report = {
        "status": "passed" if not mismatches else "failed",
        "view": "HEAD" if arguments.head else "index",
        "checkedUtc": datetime.now(timezone.utc).isoformat(),
        "rootCommit": git(ROOT, "rev-parse", "HEAD").decode().strip(),
        "siteCommit": arguments.site_commit.lower(),
        "proofSources": len(certificate["artifacts"]),
        "verificationTools": len(certificate["tools"]),
        "publishedSiteFiles": len(names),
        "archivedReviewFiles": len(records),
        "proof": proof,
        "manuscript": manuscript,
        "mismatches": mismatches,
    }
    report_path = HERE / ("repository-head-check.json" if arguments.head else "repository-index-check.json")
    report_path.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2, ensure_ascii=False))
    raise SystemExit(bool(mismatches))


if __name__ == "__main__":
    main()
