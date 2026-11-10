#!/usr/bin/env python3
"""Add reviewed symbol/equation links in place; prove exact original recovery."""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
from generate_paper import PaperParser, SCRIPT_DIR, SITE_DIR
from navigation_links import load_navigation, strip_navigation_annotations, symbol_calls
from annotate_manuscript import remove_annotations

SITE_URL = "https://ginibre-products-paper.zouguangyi2001.chatgpt.site/"
PREAMBLE = r"""
% BEGIN LEAN NAVIGATION MACROS (annotation only)
\providecommand{\leansymbol}[2]{\href{https://ginibre-products-paper.zouguangyi2001.chatgpt.site/\#symbol-#1}{#2}}
\providecommand{\leanequation}[1]{%
  \par\noindent{\scriptsize\hfill\href{https://ginibre-products-paper.zouguangyi2001.chatgpt.site/\#equation-#1}{Lean correspondence\ifcsname r@#1\endcsname\ (\ref*{#1})\fi}}\par}
% END LEAN NAVIGATION MACROS
"""


def math_ranges(parser):
    ranges = [(node["_start"], node["_end"]) for node in parser.nodes
              if node["kind"] in {"equation", "display"}]
    # Keep display formulas and figure captions navigable without changing
    # embedded TikZ source or scanning the same formula twice.
    excluded = list(ranges)
    for node in parser.nodes:
        if node["kind"] == "figure":
            first = node["captionOffset"]
            last = first + len(node["caption"])
            excluded.extend(((node["_start"], first), (last, node["_end"])))
    body_start, body_end = parser.document_range
    text = parser.text
    position = body_start
    visible = []
    for start, stop in sorted(excluded):
        if position < start:
            visible.append((position, start))
        position = max(position, stop)
    visible.append((position, body_end))
    token = re.compile(r"\\(?:[A-Za-z]+|.)|\$")
    for first, last in visible:
        opening = None
        for match in token.finditer(text, first, last):
            delimiter = match.group()
            if opening is None and delimiter in {r"\(", "$"}:
                opening = (match.end(), r"\)" if delimiter == r"\(" else "$")
            elif opening and delimiter == opening[1]:
                ranges.append((opening[0], match.start()))
                opening = None
        if opening:
            raise ValueError("Unclosed inline formula")
    return sorted(set(ranges))


def annotate(source: Path, config_path: Path, original_path: Path, output: Path | None = None):
    raw = source.read_bytes()
    baseline = strip_navigation_annotations(raw.decode("utf-8-sig"))
    original_bytes = original_path.read_bytes()
    if remove_annotations(baseline).encode("utf-8") != original_bytes:
        raise ValueError("Baseline does not recover the designated original manuscript byte for byte")
    parser = PaperParser(baseline)
    parser.parse()
    config = load_navigation(config_path)
    patterns = []
    for entry in config["symbols"]:
        for alias in entry.get("match", []):
            if not alias or "&" in alias or r"\\" in alias:
                raise ValueError("Unsafe or empty symbol match")
            # Exact reviewed TeX spellings; tolerate source line wrapping only.
            pattern = re.escape(alias)
            pattern = re.sub(r"(?:\\\s)+", r"\\s*", pattern)
            if alias[0].isalpha():
                pattern = r"(?<![A-Za-z\\])" + pattern
            if alias[-1].isalnum():
                pattern += r"(?![A-Za-z0-9])"
            patterns.append((re.compile(pattern), entry["id"], len(alias)))
    edits, counts = [], Counter()
    for start, stop in math_ranges(parser):
        fragment = parser.text[start:stop]
        candidates = []
        for pattern, ident, width in patterns:
            candidates.extend((start + hit.start(), start + hit.end(), ident, width)
                              for hit in pattern.finditer(fragment))
        selected, occupied_until = [], start
        for first, last, ident, width in sorted(candidates, key=lambda hit: (hit[0], -hit[3])):
            if first < occupied_until:
                continue
            selected.append((first, last, ident))
            occupied_until = last
        for first, last, ident in selected:
            content = baseline[first:last]
            edits.append((first, last, r"\leansymbol{" + ident + "}{" + content + "}"))
            counts[ident] += 1
    equations_by_label = {entry["label"]: entry for entry in config["equations"]}
    displays_by_id = {entry["targetId"]: entry["label"] for entry in config["equations"] if entry.get("targetId")}
    linked_labels = []
    for node in parser.nodes:
        if node["kind"] != "math":
            continue
        labels = [label for row in node["rows"] for label in row["labels"] if label in equations_by_label]
        labels += [displays_by_id[row["id"]] for row in node["rows"] if row["id"] in displays_by_id]
        if labels:
            text = "\n% BEGIN LEAN EQUATION LINKS " + node["id"] + "\n"
            text += "".join(r"\leanequation{" + label + "}\n" for label in labels)
            text += "% END LEAN EQUATION LINKS\n"
            edits.append((node["_end"], node["_end"], text))
            linked_labels.extend(labels)
    if set(linked_labels) != set(equations_by_label):
        raise ValueError("A mapped equation label is absent from the manuscript")
    begin = baseline.index(r"\begin{document}")
    edits.append((begin, begin, PREAMBLE))
    annotated = baseline
    for start, stop, text in sorted(edits, reverse=True):
        annotated = annotated[:start] + text + annotated[stop:]
    # Make the old statement references usable in the PDF, too. This is inside
    # the already removable statement-reference macro block.
    annotated = annotated.replace(r"\textsf{Lean: }\nolinkurl{#1}",
        r"\textsf{Lean: }\href{" + SITE_URL + r"\#lean/decl/#1}{\nolinkurl{#1}}")
    if remove_annotations(annotated).encode("utf-8") != original_bytes:
        raise ValueError("Navigation annotation removal changed the original mathematical manuscript")
    target = output or source
    target.write_bytes(annotated.encode("utf-8"))
    report = {"status": "passed", "scope": "Navigation annotations only; no Lean proof or mathematics edited",
              "sourceSha256": hashlib.sha256(raw).hexdigest(),
              "annotatedSha256": hashlib.sha256(target.read_bytes()).hexdigest(),
              "originalSha256": hashlib.sha256(original_bytes).hexdigest(),
              "originalRecoveredByteExactly": True, "mathematicalContentChanged": False,
              "symbolCount": len(config["symbols"]), "symbolLinkCount": sum(counts.values()),
              "symbolOccurrences": dict(counts), "equationLinkCount": len(linked_labels),
              "equationLabels": linked_labels}
    (SITE_DIR / "qa").mkdir(exist_ok=True)
    (SITE_DIR / "qa/navigation-preservation.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({key: report[key] for key in ("status", "symbolCount", "symbolLinkCount",
        "equationLinkCount", "annotatedSha256", "originalRecoveredByteExactly", "mathematicalContentChanged")}, indent=2))
    return report


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source", type=Path, required=True)
    ap.add_argument("--original", type=Path, required=True)
    ap.add_argument("--config", type=Path, default=SCRIPT_DIR / "navigation_links.json")
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    annotate(args.source, args.config, args.original, args.output)
