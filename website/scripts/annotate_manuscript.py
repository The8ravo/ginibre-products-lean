#!/usr/bin/env python3
"""Create a review copy containing explicit Lean references; never edit input."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
from generate_paper import DEFAULT_LEAN, DEFAULT_TEX, SCRIPT_DIR, SITE_DIR, PaperParser, selected_lean_anchors, statement_keys
from navigation_links import strip_navigation_annotations

PREAMBLE = r"""
% BEGIN LEAN REFERENCE MACRO (annotation only)
\providecommand{\leanref}[1]{%
  \par\noindent{\footnotesize\textsf{Lean: }\nolinkurl{#1}}\par}
% END LEAN REFERENCE MACRO
"""


def remove_annotations(value):
    value = strip_navigation_annotations(value)
    value = re.sub(r"\n% BEGIN LEAN REFERENCE MACRO \(annotation only\)\n.*?% END LEAN REFERENCE MACRO\n", "", value, flags=re.S)
    return re.sub(r"\n% BEGIN LEAN REFERENCES [^\n]+\n.*?% END LEAN REFERENCES\n", "", value, flags=re.S)


def annotate(source, lean_root, output, config):
    if source.resolve() == output.resolve():
        raise ValueError("The review copy must have a different path from the original manuscript")
    raw = source.read_bytes()
    original = raw.decode("utf-8-sig")
    if r"\leanref{" in original:
        raise ValueError("Input already has Lean annotations; use the original unannotated manuscript")
    parser = PaperParser(original)
    parser.parse()
    anchors, diagnostics = selected_lean_anchors(lean_root, parser.label_map, config)
    if diagnostics:
        raise ValueError("Resolve source-index diagnostics before annotating: " + json.dumps(diagnostics))
    edits, inventory = [], []
    for node in parser.nodes:
        if node["kind"] != "statement":
            continue
        linked = [a for a in anchors if set(a["statementLabels"]) & statement_keys(node)]
        if not linked:
            inventory.append({"id": node["id"], "number": node["number"], "references": []})
            continue
        lines = ["", "% BEGIN LEAN REFERENCES " + node["id"]]
        for anchor in linked:
            lines.append(r"\leanref{" + anchor["qualifiedName"] + "}")
        lines.extend(["% END LEAN REFERENCES", ""])
        edits.append((node["_end"], "\n".join(lines)))
        inventory.append({"id": node["id"], "number": node["number"], "references": [a["qualifiedName"] for a in linked]})
    begin_document = original.index(r"\begin{document}")
    edits.append((begin_document, PREAMBLE))
    annotated = original
    for offset, value in sorted(edits, reverse=True):
        annotated = annotated[:offset] + value + annotated[offset:]
    recovered = remove_annotations(annotated).encode("utf-8")
    if recovered != raw:
        raise RuntimeError("Annotation removal did not recover the original manuscript bytes exactly")
    output.write_text(annotated, encoding="utf-8", newline="")
    if source.read_bytes() != raw:
        raise RuntimeError("The original manuscript changed")
    report = {"status": "passed", "originalSha256": hashlib.sha256(raw).hexdigest(),
              "annotatedSha256": hashlib.sha256(output.read_bytes()).hexdigest(),
              "recoveredOriginalSha256": hashlib.sha256(recovered).hexdigest(),
              "originalRecoveredExactly": True, "byteExactRecovery": True,
              "mathematicalContentChanged": False,
              "statementCount": len(inventory), "annotationCount": sum(len(x["references"]) for x in inventory),
              "statements": inventory}
    qa = SITE_DIR / "qa"
    qa.mkdir(exist_ok=True)
    (qa / "annotation-preservation.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    return report


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source", type=Path, default=DEFAULT_TEX)
    ap.add_argument("--lean-root", type=Path, default=DEFAULT_LEAN)
    ap.add_argument("--output", type=Path, default=SCRIPT_DIR / "annotated-product-RMT.tex")
    ap.add_argument("--anchors", type=Path, default=SCRIPT_DIR / "lean_anchors.json")
    args = ap.parse_args()
    if args.source is None or args.lean_root is None:
        ap.error("Supply --source and --lean-root explicitly")
    report = annotate(args.source, args.lean_root, args.output, args.anchors)
    print(json.dumps({key: report[key] for key in ("statementCount", "annotationCount", "originalRecoveredExactly", "mathematicalContentChanged", "annotatedSha256")}, indent=2))


if __name__ == "__main__":
    main()
