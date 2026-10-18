"""Mirror one exact packaged Site commit and the current scoped review evidence.

Default: read-only plan. Pass --apply only after the fresh Lean verification and
private Site packaging succeed. This script never changes Git state and never
deletes files from the project. The Sites helper owns all Site Git mutations.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
ROOT = Path(r"C:\Users\Guangyi Zou\Desktop\product RMT")
SITE = HERE.parents[1] / "sites/ginibre-products"
GIT = r"C:\Program Files\Git\cmd\git.exe"
ARCHIVE_NAME = "marked-vertex-revision-2026-10-17"

# The final document, nine figure sources and Lean files are already mirrored
# through SITE or present in ROOT. Keep this archive limited to scoped evidence.
REQUIRED_REVIEW_FILES = (
    "pdf-qa.json", "browser-qa.json", "preflight.json", "preflight.py",
    "site-checks.json",
    "build_document.py", "check_pdf.py", "install_pdf.py", "check_site.py",
    "marked-vertices/bridge-plan.md",
    "marked-vertices/reconstruction-audit.md",
    "marked-vertices/marked-manuscript-math-review.md",
    "marked-vertices/marked-lean-statement-review.md",
    "marked-vertices/marked-lean-canonicity-addendum.md",
    "marked-vertices/marked-pdf-review.md",
    "marked-vertices/installed-lean.json",
    "marked-vertices/prepare_marked_revision.py",
    "marked-vertices/CheckLean.ps1",
    "marked-vertices/mapping/annotation-replay-audit.json",
    "marked-vertices/mapping/final-mapping-manifest.json",
    "marked-vertices/mapping/mapping-scope-audit.json",
    "marked-vertices/mapping/prepare_mapping.py",
    "marked-vertices/mapping/replay_annotations.py",
    "marked-vertices/verification/CheckMarkedVerticesAxioms.ps1",
    "marked-vertices/verification/marked-vertices-48-axiom-check.log",
    "marked-vertices/verification/marked-vertices-48-axiom-check.json",
    "marked-vertices/verification/marked-vertices-48-fresh-module.log",
    "marked-vertices/verification/marked-main-kernel-paths.json",
    "marked-vertices/verification/marked-main-kernel-paths.log",
    "marked-vertices/kernel-inspector/KernelDependencyPaths.lean",
    "marked-vertices/kernel-inspector/InspectMarkedKernelPaths.lean",
    "marked-vertices/kernel-inspector/RunMarkedKernelPaths.ps1",
    "marked-vertices/kernel-inspector/RUN-INSTRUCTIONS.md",
    "marked-vertices/kernel-inspector/inspector-ready.json",
    "mirror_project.py", "delivery-checklist.md", "owned-staging-paths.json",
)
OPTIONAL_REVIEW_FILES = (
    "mirror-manuscript-preflight.json",
    "marked-vertices/delivery-docs/install_docs.py",
    "marked-vertices/delivery-docs/STATUS.template.md",
    "marked-vertices/delivery-docs/README-alignment.template.md",
    "marked-vertices/delivery-docs/SITE-current-author.template.md",
    "marked-vertices/delivery-docs/install-receipt.json",
    "marked-vertices/delivery-qa/update_qa.py",
    "marked-vertices/verification/marked-class-projection-manifest.json",
    "marked-vertices/verification/marked-class-projection-axioms.log",
    "marked-vertices/verification/marked-flag-suppression-manifest.json",
    "marked-vertices/verification/marked-flag-suppression-axioms.log",
    "marked-vertices/verification/marked-lean-statement-sources.json",
    "marked-vertices/verification/marked-lean-statement-axioms-check.log",
    "marked-vertices/verification/marked-lean-canonicity-sources.json",
    "marked-vertices/verification/marked-lean-canonicity-axioms-check.log",
    "marked-vertices/verification/MarkedVertexSources.json",
    "marked-vertices/verification/MarkedVertexVerification.json",
    "marked-vertices/verification/MarkedVertexAxioms-final.log",
    "marked-vertices/verification/MarkedVertexAxioms-validation.log",
)


def git(repository: Path, *arguments: str) -> bytes:
    return subprocess.check_output([GIT, "-C", str(repository), *arguments])


def tracked(repository: Path, *pathspec: str) -> list[str]:
    return [item.decode("utf-8") for item in
            git(repository, "ls-files", "-z", *pathspec).split(b"\0") if item]


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def safe_path(base: Path, relative: str) -> Path:
    candidate = base / relative
    candidate.resolve().relative_to(base.resolve())
    if candidate.is_symlink():
        raise ValueError(f"Refusing symbolic link: {candidate}")
    return candidate


def verify_committed_bytes(names: list[str]) -> None:
    queries = "".join("HEAD:" + name + "\n" for name in names).encode("utf-8")
    result = subprocess.run([GIT, "-C", str(SITE), "cat-file", "--batch"],
                            input=queries, capture_output=True, check=True).stdout
    offset = 0
    for name in names:
        end = result.index(b"\n", offset)
        header = result[offset:end].split()
        if len(header) != 3 or header[1] != b"blob":
            raise ValueError(f"Expected ordinary committed file: {name}")
        size = int(header[2])
        offset = end + 1
        committed = result[offset:offset + size]
        offset += size + 1
        if safe_path(SITE, name).read_bytes() != committed:
            raise ValueError(f"Working and committed bytes differ: {name}")


def verify_fresh_certificate() -> dict:
    certificate = json.loads((ROOT / "verification/main-completion-verified.json")
                             .read_text(encoding="utf-8-sig"))
    if not (certificate.get("status") == "verified"
            and certificate.get("modulesVerified") == 546
            and certificate.get("sourceClosureFreshlyBuilt") is True
            and certificate.get("compilerExitCode") == 0
            and certificate.get("auditedClosedTargets") == 2
            and certificate.get("mainTheoremProved") is True
            and certificate.get("mainSupremumProved") is True):
        raise ValueError("The new 546-module fresh closure has not been certified")
    artifacts = certificate.get("artifacts", [])
    if len(artifacts) != 546:
        raise ValueError("Fresh certificate artifact count does not equal 546")
    for artifact in artifacts:
        if sha256(safe_path(ROOT, artifact["source"])).lower() != artifact["sourceSha256"].lower():
            raise ValueError(f"Certificate source changed: {artifact['source']}")
    if sha256(ROOT / "verification/main-completion-verified.json") != sha256(SITE / "dist/downloads/verification.json"):
        raise ValueError("Site verification download is not the fresh certificate")
    audit = json.loads((HERE / "marked-vertices/verification/marked-vertices-48-axiom-check.json")
                       .read_text(encoding="utf-8-sig"))
    if not (audit.get("status") == "passed" and audit.get("expectedCount") == 48
            and audit.get("certificateSha256", "").lower()
            == sha256(ROOT / "verification/main-completion-verified.json")
            and audit.get("auditSourceSha256", "").lower()
            == sha256(ROOT / "Audit/MarkedVertices.lean")
            and audit.get("auditLogSha256", "").lower()
            == sha256(HERE / "marked-vertices/verification/marked-vertices-48-fresh-module.log")):
        raise ValueError("The final 48-target axiom audit does not bind this fresh build")
    kernel = json.loads((HERE / "marked-vertices/verification/marked-main-kernel-paths.json")
                        .read_text(encoding="utf-8-sig"))
    if not (kernel.get("status") == "passed"
            and kernel.get("allRequiredValueProofPathsFound") is True
            and kernel.get("run", {}).get("projectInputsUnchanged") is True
            and kernel.get("run", {}).get("inspectorExitCode") == 0):
        raise ValueError("The final main proof-expression dependency audit did not pass")
    site_checks = json.loads((HERE / "site-checks.json").read_text(encoding="utf-8-sig"))
    if not (site_checks.get("status") == "passed" and site_checks.get("modulesVerified") == 546
            and site_checks.get("leanCertificateCheckedUtc") == certificate.get("checkedUtc")):
        raise ValueError("Final website checks do not bind this fresh 546-module certificate")
    if sha256(ROOT / "product RMT.pdf") != sha256(SITE / "dist/downloads/ginibre-products.pdf"):
        raise ValueError("ROOT and Site PDF bytes differ")
    return {"modules": 546, "checkedUtc": certificate.get("checkedUtc"),
            "currentSourceHashesMatch": True, "pdfDownloadMatches": True,
            "final48TargetAuditPassed": True, "mainProofDependencyPathsPassed": True,
            "finalWebsiteChecksPassed": True,
            **verify_manuscript_forms()}


def verify_manuscript_forms() -> dict:
    # The desktop author source embeds the complete TikZ fallback. The Site
    # download intentionally retains the independently reversible Lean links
    # and an external fallback. Bind each form to the same canonical source.
    revision = json.loads((SITE / "qa/manuscript-revision.json").read_text(encoding="utf-8-sig"))
    canonical = (SITE / "scripts/manuscript-baseline.tex").read_bytes()
    canonical_sha = hashlib.sha256(canonical).hexdigest()
    if canonical_sha != revision["approvedBaselineSha256"].lower():
        raise ValueError("Canonical manuscript differs from the reviewed source")
    standalone = ROOT / "product RMT.tex"
    expected_standalone_sha = (revision.get("currentStandaloneSourceSha256")
                               or revision.get("desktopStandaloneSourceSha256"))
    if not expected_standalone_sha or sha256(standalone) != expected_standalone_sha.lower():
        raise ValueError("Desktop standalone manuscript differs from its reviewed hash")
    annotated = (SITE / "scripts/annotated-product-RMT.tex").read_bytes()
    if (SITE / "dist/downloads/product-RMT.tex").read_bytes() != annotated:
        raise ValueError("Site TeX download differs from the reviewed annotated source")
    sys.path.insert(0, str(SITE / "scripts"))
    from annotate_manuscript import remove_annotations
    if remove_annotations(annotated.decode("utf-8-sig")).encode("utf-8") != canonical:
        raise ValueError("Removing Site annotations does not recover the canonical source exactly")
    input_command = r"\input{figures/source/embedded-figures.tex}"
    canonical_text = canonical.decode("utf-8-sig")
    if canonical_text.count(input_command) != 1:
        raise ValueError("Canonical manuscript must have one embedded-figure fallback input")
    fallback = (SITE / "scripts/figure_sources/embedded-figures.tex").read_text(encoding="utf-8").rstrip()
    expanded = canonical_text.replace(input_command, fallback).encode("utf-8")
    if standalone.read_bytes() != expanded:
        raise ValueError("Desktop standalone source is not the exact canonical source with embedded TikZ")
    return {"canonicalManuscriptSha256": canonical_sha,
            "standaloneManuscriptSha256": sha256(standalone),
            "siteAnnotatedManuscriptSha256": hashlib.sha256(annotated).hexdigest(),
            "siteAnnotationsRecoverCanonicalExactly": True,
            "standaloneEmbedsCanonicalTikzExactly": True}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--site-commit", required=True,
                        help="Exact 40-character commit returned by Sites packaging")
    parser.add_argument("--apply", action="store_true")
    arguments = parser.parse_args()
    expected = arguments.site_commit.lower()
    if len(expected) != 40 or any(c not in "0123456789abcdef" for c in expected):
        parser.error("--site-commit must be the exact full SHA")
    current = git(SITE, "rev-parse", "HEAD").decode().strip().lower()
    if current != expected:
        raise ValueError(f"Site HEAD {current} does not equal packaged commit {expected}")
    if git(SITE, "status", "--porcelain=v1", "--untracked-files=all").strip():
        raise ValueError("Site checkout is not clean after packaging")

    fresh_certificate = verify_fresh_certificate()
    names = tracked(SITE)
    verify_committed_bytes(names)
    required = [(name, safe_path(HERE, name)) for name in REQUIRED_REVIEW_FILES]
    for name, source in required:
        if not source.is_file():
            raise FileNotFoundError(f"Required current review artifact: {name}")
    optional = [(name, safe_path(HERE, name)) for name in OPTIONAL_REVIEW_FILES
                if safe_path(HERE, name).is_file()]
    archive_inputs = required + optional
    root_site_names = {name[len("website/"):] for name in tracked(ROOT, "--", "website/")}
    preserved_extras = sorted(root_site_names - set(names))
    archive = ROOT / "verification" / ARCHIVE_NAME
    evidence = [{"path": name, "sha256": sha256(source), "bytes": source.stat().st_size}
                for name, source in archive_inputs]

    report = {
        "mode": "applied" if arguments.apply else "read-only-plan",
        "siteCommit": current,
        "siteFiles": len(names),
        "siteCommittedBytesVerified": True,
        "freshCertificate": fresh_certificate,
        "preservedRootOnlyWebsiteFiles": preserved_extras,
        "archiveDirectory": str(archive),
        "reviewFiles": evidence,
        "deletedFiles": [],
    }
    if arguments.apply:
        for name in names:
            target = safe_path(ROOT / "website", name)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(safe_path(SITE, name), target)
        for name, source in archive_inputs:
            target = safe_path(archive, name)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(source, target)
        (archive / "mirror-manifest.json").write_text(
            json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
