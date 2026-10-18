#!/usr/bin/env python3
"""Install current, source-bound Site QA only after the frozen fresh build passes.

Default is a read-only dry run. --apply changes Site QA only; it never edits Lean,
the certificate, the manuscript, figures, downloads, or build/verifier scripts.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
NEW = HERE.parent
REVIEW = NEW.parent
WORKSPACE = REVIEW.parents[1]
DEFAULT_ROOT = Path(r"C:\Users\Guangyi Zou\Desktop\product RMT")
DEFAULT_SITE = WORKSPACE / "sites/ginibre-products"
SOURCE_SHA = "f005eb12584e5888b8d99071e4de7faa2b6c647db68438e24b81cd0944108a43"
ANNOTATED_SHA = "d376f483a17c1afa66a398655aca3f27548ce330295658ddba3352e86ba5754a"
STANDALONE_SHA = "62e8a0c4488eea7eabfbeb5c0dcea4809d3a4da9c36a31f9c4505996f497e635"
PDF_SHA = "8ec0f742f439ec93248038e52dd22fbeb20cfc8797cc5e861ccbf0cd3631795f"
MAIN_TEX_SHA = "7a4ba02f0b3dd7a753f3f0a30c8fa8d68d5bdd251870d15aa3bf3c18c67adf72"
MAIN_LEAN_SHA = "50edb83da2b30c0239b6cb4bb374a21074cdee93bffcc661d9909d913b8ec6ab"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def read_json(path: Path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def sha(path: Path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def need(condition: bool, message: str):
    if not condition:
        raise ValueError(message)


def matches(path: Path, digest: str):
    need(sha(path) == digest.lower(), f"Hash mismatch: {path}")


def rooted(root: Path, relative: str):
    result = (root / relative).resolve()
    need(result.is_relative_to(root.resolve()), f"Path escapes project: {relative}")
    return result


def check_fresh_build(root: Path):
    cert_path = root / "verification/main-completion-verified.json"
    checkpoint_path = root / "verification/parallel-checkpoint.json"
    cert, checkpoint = read_json(cert_path), read_json(checkpoint_path)
    need(cert.get("status") == "verified", "Fresh certificate is not verified")
    need(cert.get("modulesVerified") == 546, "Waiting for the fresh 546-module certificate")
    need(all(cert.get(k) is True for k in
             ["mainTheoremProved", "mainSupremumProved", "sourceClosureFreshlyBuilt", "mathlibTrackedTreeClean"]),
         "Fresh closure/main theorem/mathlib checks are incomplete")
    need(cert.get("compilerExitCode") == 0 and cert.get("auditedClosedTargets") == 2,
         "Main compilation or the exact two-target main audit did not pass")
    need(set(cert.get("permittedAxioms", [])) == ALLOWED_AXIOMS,
         "Main certificate does not have the exact permitted axioms")
    need(checkpoint.get("complete") is True and checkpoint.get("modules") == 546
         and checkpoint.get("completed") == 546 and checkpoint.get("reused") == 0,
         "Fresh checkpoint must be complete, 546/546, with zero reuse")
    need(checkpoint.get("warningsAsErrors") is True and checkpoint.get("warningCount") == 0
         and not checkpoint.get("warningModules"), "Fresh closure has warnings")
    accepted = checkpoint.get("accepted", [])
    need(len(accepted) == 546 and all(x.get("warningFree") is True for x in accepted),
         "Checkpoint does not record 546 warning-free modules")
    parse_time = lambda s: datetime.fromisoformat(s.replace("Z", "+00:00"))
    need(parse_time(cert["checkedUtc"]) >= parse_time(checkpoint["startedUtc"]),
         "Certificate predates the current fresh run")
    artifacts = cert.get("artifacts", [])
    need(len(artifacts) == 546 and len({a["module"] for a in artifacts}) == 546,
         "Certificate must contain exactly 546 distinct modules")
    for item in artifacts:
        matches(rooted(root, item["source"]), item["sourceSha256"])
        matches(rooted(root, item["object"]), item["objectSha256"])
    for item in cert.get("tools", []):
        matches(rooted(root, item["path"]), item["sha256"])
    need(len(cert.get("tools", [])) == 8, "Expected the eight original verifier inputs")
    for kind in ["buildLog", "auditLog"]:
        matches(rooted(root, cert[kind]), cert[kind + "Sha256"])
    matches(root / "GinibreProducts/Main/Theorem.lean", MAIN_LEAN_SHA)
    return cert, checkpoint, cert_path


def check_marked_audit(root: Path, receipt_path: Path, validation_path: Path):
    receipt = read_json(receipt_path)
    need(receipt.get("status") in {"passed", "verified"}, "48-target audit receipt has not passed")
    source = root / "Audit/MarkedVertices.lean"
    log = root / "verification/parallel-module-logs/Audit.MarkedVertices.log"
    source_text, log_text = source.read_text(encoding="utf-8-sig"), log.read_text(encoding="utf-8-sig")
    expected = re.findall(r"^#print axioms (.+)$", source_text, re.M)
    blocks = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log_text, re.S)
    empty = re.findall(r"'([^']+)' does not depend on any axioms", log_text)
    actual = [x[0] for x in blocks] + empty
    need(len(expected) == len(set(expected)) == len(actual) == len(set(actual)) == 48,
         "Marked audit must have exactly 48 distinct requests and results")
    need(set(expected) == set(actual), "Marked audit declaration names do not match exactly")
    axioms = {a.strip() for _, group in blocks for a in group.split(",") if a.strip()}
    need(axioms <= ALLOWED_AXIOMS, "Marked audit contains an unapproved axiom")
    need(not re.search(r"(?:^|:\s*)(?:error|warning):", log_text, re.M | re.I),
         "Marked audit module log contains diagnostics")
    validation = validation_path.read_text(encoding="utf-8-sig")
    need("all 48 exact selected declarations use only the permitted standard axioms" in validation,
         "Strict original verifier output does not confirm all 48 targets")
    for key, path in [("auditSourceSha256", source), ("auditLogSha256", log),
                      ("validationLogSha256", validation_path)]:
        if key in receipt:
            matches(path, receipt[key])
    return {"status": "passed", "selectedTargets": 48, "permittedAxioms": sorted(axioms),
            "auditSourceSha256": sha(source), "auditLogSha256": sha(log),
            "validationLogSha256": sha(validation_path), "receiptSha256": sha(receipt_path)}, log


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, default=DEFAULT_ROOT)
    ap.add_argument("--site", type=Path, default=DEFAULT_SITE)
    ap.add_argument("--audit-receipt", type=Path,
                    default=NEW / "verification/marked-vertices-48-axiom-check.json")
    ap.add_argument("--audit-validation-log", type=Path,
                    default=NEW / "verification/marked-vertices-48-axiom-check.log")
    ap.add_argument("--site-checks", type=Path, default=REVIEW / "site-checks.json")
    ap.add_argument("--kernel-receipt", type=Path,
                    default=NEW / "verification/marked-main-kernel-paths.json")
    ap.add_argument("--apply", action="store_true", help="Install validated reports into Site/qa")
    args = ap.parse_args()
    root, site = args.root.resolve(), args.site.resolve()
    cert, checkpoint, cert_path = check_fresh_build(root)
    audit, audit_log = check_marked_audit(root, args.audit_receipt, args.audit_validation_log)

    baseline, annotated = site / "scripts/manuscript-baseline.tex", site / "scripts/annotated-product-RMT.tex"
    pdf = site / "dist/downloads/ginibre-products.pdf"
    for path, digest in [(baseline, SOURCE_SHA), (annotated, ANNOTATED_SHA), (pdf, PDF_SHA),
                         (root / "product RMT.tex", STANDALONE_SHA),
                         (root / "product RMT.pdf", PDF_SHA),
                         (site / "dist/downloads/product-RMT.tex", ANNOTATED_SHA)]:
        matches(path, digest)
    sys.path.insert(0, str(site / "scripts"))
    from annotate_manuscript import remove_annotations
    recovered = remove_annotations(annotated.read_text(encoding="utf-8")).encode("utf-8")
    need(recovered == baseline.read_bytes(), "Annotations do not strip to the exact canonical manuscript")
    theorem = re.search(r"\\begin\{theorem\}.*?\\end\{theorem\}", baseline.read_text(encoding="utf-8"), re.S)
    need(theorem is not None and hashlib.sha256(theorem[0].encode()).hexdigest() == MAIN_TEX_SHA,
         "The original main theorem statement changed")

    checks = read_json(args.site_checks)
    need(checks.get("status") == "passed" and checks.get("modulesVerified") == 546
         and checks.get("leanCertificateCheckedUtc") == cert["checkedUtc"],
         "Run final check_site.py against this fresh certificate first")
    need(all(x.get("exitCode") == 0 for x in checks.get("checks", []))
         and len(checks.get("checks", [])) >= 11, "Final Site checks are incomplete")
    matches(site / "dist/downloads/verification.json", sha(cert_path))
    paper = read_json(site / "dist/paper.json")
    expected_counts = {"statements": 36, "figures": 9, "leanAnchors": 495, "symbols": 119,
                       "equationLinks": 71, "symbolOccurrences": 496, "explicitLeanReferences": 189}
    need(all(len(paper[k]) == v for k, v in expected_counts.items()), "Current paper navigation counts changed")
    need(not paper["diagnostics"].get("unsupported") and not paper["diagnostics"].get("unresolvedReferences"),
         "Current paper has unsupported content or unresolved references")
    math = read_json(site / "scripts/math-validation.json")
    need(math.get("status") == "passed" and math.get("count") == 918 and not math.get("errors"),
         "Current 918-formula math validation did not pass")
    need(math["articleHtmlSha256"] == hashlib.sha256(paper["articleHtml"].encode()).hexdigest(),
         "Math validation belongs to different article HTML")

    now = datetime.now(timezone.utc).isoformat()
    browser = read_json(REVIEW / "browser-qa.json")
    need(browser["status"] == "live-browser-unverified", "Review current browser QA scope before proceeding")
    pdf_report = read_json(REVIEW / "pdf-qa.json")
    need(pdf_report["status"] == "passed" and pdf_report["pages"] == 33 and pdf_report["sha256"] == PDF_SHA,
         "Current 33-page PDF review did not pass")
    pdf_report.update(pdf="dist/downloads/ginibre-products.pdf", matching_annotated_tex_sha256=ANNOTATED_SHA,
                      annotationsStripToExactPdfSource=True,
                      scope="Actual marked degree-two vertices; exact grouped fully contracted functions; Figures 2, 5 and 6.")
    pdf_report["visualReview"]["report"] = "marked-vertex-review/marked-pdf-review.md"

    curated = {
        "marked-manuscript-math-review.md": NEW / "marked-manuscript-math-review.md",
        "marked-lean-statement-review.md": NEW / "marked-lean-statement-review.md",
        "marked-lean-canonicity-addendum.md": NEW / "marked-lean-canonicity-addendum.md",
        "marked-pdf-review.md": NEW / "marked-pdf-review.md",
        "bridge-plan.md": NEW / "bridge-plan.md",
        "reconstruction-audit.md": NEW / "reconstruction-audit.md",
        "mapping-manifest.json": NEW / "mapping/final-mapping-manifest.json",
        "mapping-scope-audit.json": NEW / "mapping/mapping-scope-audit.json",
        "annotation-replay-audit.json": NEW / "mapping/annotation-replay-audit.json",
        "installed-lean.json": NEW / "installed-lean.json",
        "preflight.json": REVIEW / "preflight.json",
        "final-site-checks.json": args.site_checks,
        "marked-vertices-48-axiom-check.json": args.audit_receipt,
        "marked-vertices-48-axiom-check.log": args.audit_validation_log,
        "marked-vertices-48-axiom-output.log": audit_log,
    }
    if args.kernel_receipt.exists():
        kernel = read_json(args.kernel_receipt)
        need(kernel.get("status") in {"passed", "verified"}, "Present kernel-path inspection has not passed")
        need(kernel.get("allRequiredValueProofPathsFound") is True
             and kernel.get("run", {}).get("inspectorExitCode") == 0
             and kernel.get("run", {}).get("projectInputsUnchanged") is True,
             "Present kernel inspection has no successful genuine proof-path receipt")
        for item in kernel["run"]["inspectedProjectInputs"]:
            need(item["unchangedDuringInspection"] is True, "Kernel-inspected input changed")
            matches(rooted(root, item["path"]), item["sha256"])
        curated["marked-main-kernel-paths.json"] = args.kernel_receipt
    for path in curated.values():
        need(path.is_file() and path.stat().st_size < 2_000_000, f"Missing or unexpectedly large curated report: {path}")

    core = {"canonicalSourceSha256": SOURCE_SHA, "annotatedSourceSha256": ANNOTATED_SHA,
            "desktopStandaloneSourceSha256": STANDALONE_SHA,
            "downloadAnnotatedTexSha256": ANNOTATED_SHA,
            "pdfSha256": PDF_SHA, "pdfPages": 33, "mainTheoremTexSha256": MAIN_TEX_SHA,
            "mainTheoremLeanSourceSha256": MAIN_LEAN_SHA, "mainTheoremUnchanged": True}
    fresh = {"status": "verified", "modulesVerified": 546, "reused": 0, "warnings": 0,
             "checkedUtc": cert["checkedUtc"], "certificateSha256": sha(cert_path),
             "checkpointRunId": checkpoint["runId"], "auditedClosedMainTargets": 2,
             "permittedAxioms": sorted(ALLOWED_AXIOMS)}
    revision = read_json(site / "qa/manuscript-revision.json")
    for old, new in [("attachmentId", "historicalAttachmentId"),
                     ("attachmentStandaloneSha256", "historicalAttachmentStandaloneSha256")]:
        if old in revision:
            revision[new] = revision.pop(old)
    revision.update(approvedBaselineSha256=SOURCE_SHA, currentAnnotatedSourceSha256=ANNOTATED_SHA,
                    currentStandaloneSourceSha256=STANDALONE_SHA,
                    sourceIdentityNote="The current author-requested revision supersedes the historical pasted attachment; only annotations are stripped for exact canonical recovery.")
    reports = {
        "manuscript-revision.json": revision,
        "pdf-qa.json": pdf_report,
        "browser-qa.json": browser,
        "author-source-integration.json": {
            "status": "passed", "checkedUtc": now, **core,
            "scope": "Current marked-vertex manuscript/PDF, genuine retained-class Lean bridge and Site navigation. Earlier attachment versions remain historical.",
            "canonicalManuscriptRecoveredByteExactly": True,
            "comparisonTarget": "scripts/manuscript-baseline.tex (current author-requested revision)",
            "paperSha256": sha(site / "dist/paper.json"), "checks": checks,
            "mathValidation": math, "leanVerification": fresh, "markedVertexAudit": audit,
            "browserQa": browser, "counts": expected_counts,
        },
        "marked-vertex-revision.json": {
            "status": "passed-with-live-browser-unverified", "checkedUtc": now, **core,
            "scope": "Editorial comments 1-22 and the explicit decision to keep actual marked bivalent vertices.",
            "mathematicalConvention": {
                "Gamma": "Actual marked reduced graph; marked degree-two vertices count in its vertex and edge sets.",
                "S": "Auxiliary graph obtained by suppressing every degree-two vertex; marks transfer to sides.",
                "countIdentity": "The fully contracted function is the exact finite sum of actual Gamma fibres projecting to it.",
                "bounds": ["b <= s", "1 <= |V|-b <= 2h", "h+1 <= |E|-b <= 3h"],
                "analyticScope": "Sections 3-5 use the grouped S function, not an individual retained-Gamma fibre limit.",
                "canonicity": "Actual retained marked class is independent of pruning, suppression order and standard chart.",
            },
            "leanVerification": fresh, "markedVertexAudit": audit,
            "siteChecks": checks, "browserQa": browser,
            "changedFigureNumbers": [2, 5, 6], "figureCount": 9,
            "annotationRemovalRecoversCanonicalSource": True,
            "navigation": {"anchorsSha256": sha(site / "scripts/lean_anchors.json"),
                           "mapSha256": sha(site / "scripts/navigation_links.json"), **expected_counts},
            "curatedEvidence": [{"path": "marked-vertex-review/" + name, "sha256": sha(path)}
                                for name, path in curated.items()],
            "auditScopeNote": "Copied independent review reports preserve their own stated snapshots and scopes; they are not rewritten as a new audit of every analytic lemma. The final source/hash identity is recorded separately above. The mathematical review's optional Figure 6 caption suggestion was subsequently applied.",
        },
    }
    markdown = """# Actual marked-vertex revision

The manuscript retains actual marked degree-two vertices in Γ and counts them in
its edges and vertices. The size bounds include their number b. For reconstruction
and analysis, complete suppression gives an auxiliary minimum-degree-three graph
S. Its function is proved to be the exact finite sum of the actual Γ fibres above
it. The final main theorem statement is unchanged.

The Lean implementation uses genuine marked flag-map isomorphism classes,
choice-independent reduction, pointwise projection and exact cardinal/weighted
pushforward. The fresh full build verified all 546 modules without reuse or
warnings. The separate new audit checked 48 exact declarations against only the
standard permitted axioms. See the JSON receipt for hashes and check times.

The current PDF has 33 pages. All pages were reviewed in contact sheets and 17
complete pages were inspected independently. All 918 formulas parse; all 36
statements, 9 figures and reviewed Lean/navigation targets pass the final checks.

Live browser layout remains unverified because both browser-control entry points
failed to create/attach their preview sessions. Local HTTP returned 200 and the
frontend rendering/navigation tests passed. This limitation is not a reported
website defect and is not represented as a successful live browser inspection.

Earlier author-refresh reports remain historical. Copied independent reports keep
their original snapshot hashes and scope, including the mathematical review made
before the final Figure 6 caption refinement. The current artifact identities are
in `marked-vertex-revision.json`; no attachment byte-identity claim is made.
"""
    outputs = ["qa/" + name for name in reports] + ["qa/marked-vertex-revision.md"]
    outputs += ["qa/marked-vertex-review/" + name for name in curated]
    if args.apply:
        qa = site / "qa"
        qa.mkdir(exist_ok=True)
        for name, report in reports.items():
            (qa / name).write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="")
        (qa / "marked-vertex-revision.md").write_text(markdown, encoding="utf-8", newline="")
        evidence_dir = qa / "marked-vertex-review"
        evidence_dir.mkdir(exist_ok=True)
        for name, source in curated.items():
            (evidence_dir / name).write_bytes(source.read_bytes())
    print(json.dumps({"status": "installed" if args.apply else "validated-dry-run", "site": str(site),
                      "modules": 546, "markedAuditTargets": 48, "pdfPages": 33,
                      "liveBrowserQa": "unverified", "outputs": outputs}, indent=2))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, FileNotFoundError) as error:
        print("QA update blocked: " + str(error), file=sys.stderr)
        raise SystemExit(1)
