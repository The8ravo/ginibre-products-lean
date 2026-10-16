#!/usr/bin/env python3
"""Validate every generated formula with the existing local KaTeX bundle.

No installation or network access. This checks mathematical TeX parsing, not
browser layout. It changes only paper.json diagnostics and this script folder's
audit receipt. Run again after regenerating paper.json.
"""

import argparse
import hashlib
from html.parser import HTMLParser
import json
from pathlib import Path
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True
from generate_paper import SITE_DIR, SCRIPT_DIR


def resolve_node(requested: Path | None = None, home_dir: Path | None = None) -> Path:
    """Use the caller's choice, ordinary PATH, or an installed local bundle."""
    if requested is not None:
        candidate = requested.expanduser()
        if candidate.is_file():
            return candidate.resolve()
        found = shutil.which(str(candidate))
        if found:
            return Path(found)
        raise FileNotFoundError("The --node executable was not found; supply an existing path or command.")
    found = shutil.which("node")
    if found:
        return Path(found)
    bundled = (home_dir or Path.home()) / ".cache" / "codex-runtimes" / "codex-primary-runtime" / "dependencies" / "node" / "bin" / "node.exe"
    if bundled.is_file():
        return bundled
    raise FileNotFoundError("Node.js was not found. Supply --node or make node available on PATH; this validator installs nothing.")


class FormulaIndex(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.stack = []
        self.formulas = []
        self.current = None

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        parent_id = next((a.get("id") for _, a in reversed(self.stack) if a.get("id")), None)
        self.stack.append((tag, attrs))
        if "math" in attrs.get("class", "").split():
            if self.current is not None:
                raise ValueError("Unexpected nested raw math elements")
            self.current = {"context": attrs.get("id") or parent_id, "depth": len(self.stack), "text": ""}
        if tag in {"br", "hr", "img", "input", "meta", "link"}:
            self.stack.pop()

    def handle_data(self, data):
        if self.current is not None:
            self.current["text"] += data

    def handle_endtag(self, tag):
        if self.current is not None and self.current["depth"] == len(self.stack):
            raw = self.current["text"].strip()
            if raw.startswith(r"\[") and raw.endswith(r"\]"):
                tex, display = raw[2:-2], True
            elif raw.startswith(r"\(") and raw.endswith(r"\)"):
                tex, display = raw[2:-2], False
            else:
                raise ValueError(f"Unexpected math delimiters: {raw[:80]!r}")
            self.formulas.append({"context": self.current["context"], "display": display, "tex": tex})
            self.current = None
        if self.stack:
            self.stack.pop()


NODE_VALIDATOR = r"""
const fs = require('fs');
const katex = require(process.argv[1]);
const input = JSON.parse(fs.readFileSync(0, 'utf8'));
const formulas = input.formulas;
const allowedSymbols = new Set(input.symbolIds.map(id => '#symbol-' + id));
const errors = [];
for (let i = 0; i < formulas.length; i++) {
  const formula = formulas[i];
  try {
    katex.renderToString(formula.tex, {
      displayMode: formula.display, throwOnError: true,
      trust: (context) => {
        if (context.command === '\\href' && allowedSymbols.has(context.url)) return true;
        throw new Error('Unapproved trusted math command or navigation URL');
      }, strict: 'error', output: 'htmlAndMathml'
    });
  } catch (error) {
    errors.push({index: i, ...formula, message: error.message});
  }
}
process.stdout.write(JSON.stringify({version: katex.version, count: formulas.length,
  inlineCount: formulas.filter(x => !x.display).length,
  displayCount: formulas.filter(x => x.display).length, errors}));
"""


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--paper", type=Path, default=SITE_DIR / "dist" / "paper.json")
    ap.add_argument("--katex", type=Path, default=SITE_DIR / "dist" / "vendor" / "katex" / "katex.js")
    ap.add_argument("--node", type=Path,
                    help="Node executable path or command; otherwise use PATH, then an existing local runtime bundle")
    args = ap.parse_args()
    try:
        node = resolve_node(args.node)
    except FileNotFoundError as error:
        ap.error(str(error))
    paper = json.loads(args.paper.read_text(encoding="utf-8"))
    index = FormulaIndex()
    index.feed(paper["articleHtml"])
    process = subprocess.run([str(node), "-e", NODE_VALIDATOR, str(args.katex.resolve())],
                             input=json.dumps({"formulas": index.formulas,
                                               "symbolIds": [entry["id"] for entry in paper.get("symbols", [])]}), text=True, encoding="utf-8",
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True)
    report = json.loads(process.stdout)
    report.update({"status": "passed" if not report["errors"] else "failed",
                   "articleHtmlSha256": hashlib.sha256(paper["articleHtml"].encode("utf-8")).hexdigest(),
                   "katexSha256": hashlib.sha256(args.katex.read_bytes()).hexdigest(),
                   "options": {"throwOnError": True, "strict": "error",
                               "trust": "Only href commands to exact reviewed #symbol-ID fragments"},
                   "scope": "Formula parsing using the local KaTeX library; browser layout is separate"})
    (SCRIPT_DIR / "math-validation.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    paper["diagnostics"]["mathValidation"] = {key: value for key, value in report.items() if key != "errors"}
    if not report["errors"]:
        paper["diagnostics"]["mathRendering"] = f"All {report['count']} formulas parsed with local KaTeX {report['version']}; browser layout remains a separate check"
    args.paper.write_text(json.dumps(paper, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, ensure_ascii=False, indent=2))
    return 1 if report["errors"] else 0


if __name__ == "__main__":
    sys.exit(main())
