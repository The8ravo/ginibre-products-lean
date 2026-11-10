#!/usr/bin/env python3
"""Check symbol/equation navigation against the exact manuscript and Lean sources."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
from annotate_manuscript import remove_annotations
from generate_paper import DEFAULT_LEAN, DEFAULT_TEX, PaperParser, SCRIPT_DIR, SITE_DIR, lean_declarations
from navigation_links import indexed_navigation, load_navigation
from manuscript_revision import approved_baseline


def audit(source, lean_root, paper_path, output):
    raw = source.read_bytes()
    text = raw.decode("utf-8-sig")
    paper = json.loads(paper_path.read_text(encoding="utf-8"))
    if hashlib.sha256(raw).hexdigest() != paper["metadata"]["source"]["sha256"]:
        raise ValueError("Navigation and manuscript hashes differ")
    baseline, revision, _ = approved_baseline(SCRIPT_DIR)
    if remove_annotations(text).encode("utf-8") != baseline:
        raise ValueError("The annotated manuscript does not recover the approved revision")
    parser = PaperParser(text)
    parser.parse()
    config = load_navigation(SCRIPT_DIR / "navigation_links.json")
    symbols, equations, occurrences = indexed_navigation(config, parser, paper["leanAnchors"])
    if (symbols, equations, occurrences) != (paper["symbols"], paper["equationLinks"], paper["symbolOccurrences"]):
        raise ValueError("Published navigation differs from the current reviewed map and annotations")
    modules = {row["path"]: row for row in json.loads((SITE_DIR / "dist/proof-data.json").read_text(encoding="utf-8"))["modules"]}
    used_names = {name for entry in symbols + equations for name in entry["leanAnchorIds"]}
    checked, files = [], {}
    for anchor in paper["leanAnchors"]:
        if anchor["id"] not in used_names:
            continue
        relative = anchor["file"]
        if relative not in files:
            path = lean_root / relative
            files[relative] = (hashlib.sha256(path.read_bytes()).hexdigest(), lean_declarations(path))
        digest, declarations = files[relative]
        if digest != anchor["sourceSha256"] or digest != modules[relative]["sha256"]:
            raise ValueError("Navigation source hash mismatch: " + relative)
        actual = declarations[anchor["name"]]
        if any(actual[key] != anchor[key] for key in ("qualifiedName", "kind", "line", "signature", "sourceEndLine")):
            raise ValueError("Navigation declaration changed: " + anchor["id"])
        checked.append(anchor["id"])
    if set(checked) != used_names:
        raise ValueError("Not every navigation declaration was checked")
    report = {"status": "passed", "scope": "Exact navigation/source/document audit; not a Lean compilation certificate",
              "sourceSha256": hashlib.sha256(raw).hexdigest(), "originalRecoveredByteExactly": True,
              "originalSha256": revision["approvedBaselineSha256"], "mathematicalContentChanged": False,
              "baselineScope": "Author manuscript; unchanged by the annotation step",
              "historicalMainTheoremUnchanged": revision["historicalMainTheoremUnchanged"],
              "symbolCount": len(symbols), "symbolsWithInlineLinks": sum(entry["occurrenceCount"] > 0 for entry in symbols),
              "glossaryOnlySymbols": sum(entry["occurrenceCount"] == 0 for entry in symbols),
              "inlineSymbolLinkCount": len(occurrences), "equationCount": len(equations),
              "numberedEquationCount": sum(entry["number"] is not None for entry in equations),
              "unlabeledDisplayCount": sum(entry["sourceKind"] == "display" for entry in equations),
              "equationRoles": dict(Counter(entry["role"] for entry in equations)),
              "checkedUniqueDeclarations": len(checked), "checkedSourceFiles": len(files),
              "targetHashesAndSignaturesChecked": True,
              "unlinkedResearchItems": config.get("unlinkedResearchItems", []),
              "symbols": symbols, "equations": equations}
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    return {key: value for key, value in report.items() if key not in {"symbols", "equations", "unlinkedResearchItems"}}


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source", type=Path, default=DEFAULT_TEX)
    ap.add_argument("--lean-root", type=Path, default=DEFAULT_LEAN)
    ap.add_argument("--paper", type=Path, default=SITE_DIR / "dist/paper.json")
    ap.add_argument("--output", type=Path, default=SITE_DIR / "qa/navigation-coverage.json")
    args = ap.parse_args()
    if args.source is None or args.lean_root is None:
        ap.error("Supply --source and --lean-root explicitly")
    print(json.dumps(audit(args.source, args.lean_root, args.paper, args.output), indent=2))
