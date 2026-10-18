"""Install documentation only after the exact 546-module fresh check succeeds.

Run with --install for explicit writes. Without it, validate the fresh record
and write rendered previews beside this script. This script changes no proof
source or verification input.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
CANONICAL_SHA = "f005eb12584e5888b8d99071e4de7faa2b6c647db68438e24b81cd0944108a43"
PDF_SHA = "8ec0f742f439ec93248038e52dd22fbeb20cfc8797cc5e861ccbf0cd3631795f"
MAIN_SHA = "50edb83da2b30c0239b6cb4bb374a21074cdee93bffcc661d9909d913b8ec6ab"


def load(path: Path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition: bool, message: str):
    if not condition:
        raise SystemExit(f"Documentation not installed: {message}")


def verify(project: Path, site: Path):
    cert = load(project / "verification/main-completion-verified.json")
    cp = load(project / "verification/parallel-checkpoint.json")
    require(cert.get("status") == "verified", "fresh certificate is not verified")
    require(cert.get("modulesVerified") == 546, "certificate is not for 546 modules")
    require(cert.get("sourceClosureFreshlyBuilt") is True, "closure is not freshly built")
    require(cert.get("compilerExitCode") == 0, "compiler did not succeed")
    require(cert.get("mainTheoremProved") is True and cert.get("mainSupremumProved") is True,
            "both original main targets must be proved")
    require(cert.get("auditedClosedTargets") == 2, "main audit target count changed")
    require(set(cert.get("permittedAxioms", [])) == {"propext", "Classical.choice", "Quot.sound"},
            "permitted axioms changed")
    require(cert.get("mathlibTrackedTreeClean") is True, "pinned mathlib tree is not clean")
    require(cp.get("complete") is True, "fresh build is still running")
    require(cp.get("modules") == 546 and cp.get("completed") == 546, "checkpoint is incomplete")
    require(cp.get("reused") == 0 and cp.get("warningCount") == 0,
            "fresh build reused modules or has warnings")
    require(cp.get("warningsAsErrors") is True, "strict warning gate is disabled")
    artifacts = cert.get("artifacts", [])
    require(len(artifacts) == 546, "certificate artifact list is incomplete")
    for item in artifacts:
        require(digest(project / item["source"]) == item["sourceSha256"].lower(),
                f"source changed: {item['source']}")
    for prefix in ("buildLog", "auditLog"):
        require(digest(project / cert[prefix]) == cert[prefix + "Sha256"].lower(),
                f"{prefix} hash does not match")
    installed = load(HERE.parent / "installed-lean.json")
    sources = {item["source"]: item["sourceSha256"].lower() for item in artifacts}
    for item in installed["sources"]:
        require(sources.get(item["source"]) == item["sha256"],
                f"fresh certificate omits current revision: {item['source']}")
    require(digest(project / "GinibreProducts/Main/Theorem.lean") == MAIN_SHA,
            "original main theorem source changed")
    require(digest(site / "scripts/manuscript-baseline.tex") == CANONICAL_SHA,
            "approved manuscript source changed")
    require(digest(project / "product RMT.pdf") == PDF_SHA, "current PDF changed")
    return cert


def replace_section(text: str, start: str, end: str, replacement: str) -> str:
    require(text.count(start) == 1 and text.count(end) == 1,
            "README replacement anchors are not unique")
    left = text.index(start)
    right = text.index(end, left)
    return text[:left] + replacement.rstrip() + "\n\n" + text[right:]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, required=True)
    parser.add_argument("--site", type=Path, required=True)
    parser.add_argument("--install", action="store_true")
    args = parser.parse_args()
    project, site = args.project.resolve(), args.site.resolve()
    cert = verify(project, site)
    status = (HERE / "STATUS.template.md").read_text(encoding="utf-8").replace(
        "{{CHECKED_UTC}}", cert["checkedUtc"])
    readme = replace_section(
        (project / "README.md").read_text(encoding="utf-8"),
        "## Lean alignment, simplification and statement audit",
        "## Proof organization",
        (HERE / "README-alignment.template.md").read_text(encoding="utf-8"))
    site_text = (site / "README.md").read_text(encoding="utf-8")
    site_start = ("The latest author version retains the nine diagrams" if
                  "The latest author version retains the nine diagrams" in site_text else
                  "The current manuscript retains marked bivalent vertices")
    site_readme = replace_section(
        site_text, site_start, "Click an underlined symbol",
        (HERE / "SITE-current-author.template.md").read_text(encoding="utf-8"))
    outputs = [(project / "STATUS.md", status),
               (project / "README.md", readme),
               (site / "README.md", site_readme)]
    rendered = []
    for target, text in outputs:
        out = target if args.install else HERE / (
            "SITE-README.preview.md" if target == site / "README.md" else target.name + ".preview.md")
        out.write_text(text, encoding="utf-8", newline="\n")
        rendered.append({"path": str(out), "sha256": digest(out)})
    receipt = {"status": "installed" if args.install else "rendered-preview",
               "checkedUtc": cert["checkedUtc"], "certificateSha256": digest(
                   project / "verification/main-completion-verified.json"),
               "documents": rendered}
    (HERE / "install-receipt.json").write_text(
        json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
