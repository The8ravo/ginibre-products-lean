"""Package the exact current TeX with its original vector illustrations."""
import argparse
import hashlib
import json
from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED

SITE = Path(__file__).resolve().parent.parent


def package(source):
    raw = source.read_bytes()
    paper = json.loads((SITE / "dist/paper.json").read_text(encoding="utf-8"))
    digest = hashlib.sha256(raw).hexdigest()
    if digest != paper["metadata"]["source"]["sha256"]:
        raise ValueError("Source download must be the exact currently rendered manuscript")
    downloads = SITE / "dist/downloads"
    (downloads / "product-RMT.tex").write_bytes(raw)
    target = downloads / "product-RMT-source.zip"
    members = {"product RMT.tex": raw}
    for path in sorted((SITE / "dist/figures").iterdir()):
        if path.is_file() and path.suffix in {".pdf", ".svg"}:
            members["figures/" + path.name] = path.read_bytes()
    sources = SITE / "scripts/figure_sources"
    if sources.is_dir():
        for path in sorted(sources.iterdir()):
            if path.is_file():
                members["figures/source/" + path.name] = path.read_bytes()
    members["README.txt"] = (
        "Compile product RMT.tex with a current LaTeX installation including TikZ.\n"
        "The seven external vector PDF figures are in figures/.\n"
        "All eight figures also have embedded TikZ versions in the TeX; the source\n"
        "therefore compiles on its own when the external figures are unavailable.\n"
        "The website uses matching SVG artwork. Source code is in figures/source/.\n"
        "The original main theorem, model and trace normalization are unchanged.\n"
        "The website's Earlier PDF link is a historical snapshot; this TeX and\n"
        "the online paper are the illustrated revision.\n"
    ).encode("utf-8")
    with ZipFile(target, "w", ZIP_DEFLATED) as z:
        for name, content in members.items():
            z.writestr(name, content)
    with ZipFile(target) as z:
        if z.testzip() is not None or z.read("product RMT.tex") != raw:
            raise ValueError("Source package validation failed")
        if any(z.read(name) != content for name, content in members.items()):
            raise ValueError("Source package member differs from current asset")
    receipt = {"status": "passed", "texSha256": digest,
               "archiveSha256": hashlib.sha256(target.read_bytes()).hexdigest(),
               "members": {name: hashlib.sha256(content).hexdigest() for name, content in members.items()},
               "sameSourceAsRenderedPaper": True}
    (SITE / "qa/manuscript-downloads.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    return {"status": "passed", "memberCount": len(members), "sourceSha256": digest}


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source", type=Path, required=True)
    print(json.dumps(package(ap.parse_args().source), indent=2))
