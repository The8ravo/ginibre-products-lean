"""Content-level checks; no Lean compiler, browser, network or dependencies."""

from collections import Counter
import argparse
import hashlib
import html
from html.parser import HTMLParser
import json
from pathlib import Path
import re
import sys
import unittest
from unittest.mock import patch
from urllib.parse import unquote

sys.dont_write_bytecode = True
from generate_paper import DEFAULT_LEAN, DEFAULT_TEX, PaperParser, SCRIPT_DIR, SITE_DIR, discover_default_inputs, lean_declarations, strip_comments
from annotate_manuscript import remove_annotations
from validate_math import resolve_node
from navigation_links import unwrap_symbols

TEST_SOURCE = None
TEST_LEAN_ROOT = DEFAULT_LEAN


class HtmlIndex(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.ids = []
        self.links = []
        self.tags = []

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        self.tags.append(tag)
        if "id" in attrs:
            self.ids.append(attrs["id"])
        if tag == "a":
            self.links.append(attrs.get("href", ""))


def small_paper(body):
    return """\n\\documentclass{article}
\\newtheorem{theorem}{Theorem}[section]
\\newtheorem{lemma}[theorem]{Lemma}
\\title{A <safe> title}
\\author{A Writer\\thanks{An Institute}}
\\date{2026}
\\begin{document}
\\begin{abstract}Abstract.\\end{abstract}
""" + body + "\n\\end{document}\n"


class ReproducibilityTests(unittest.TestCase):
    def test_repository_inputs_take_precedence_over_stage_and_desktop(self):
        repo = SCRIPT_DIR / "example-clone"
        home = SCRIPT_DIR / "example-home"
        existing = {repo / "product RMT.tex", repo / "GinibreProducts/Main/Theorem.lean",
                    repo / "work/GinibreProducts/GinibreProducts/Main/Theorem.lean",
                    home / "Desktop/product RMT/product RMT.tex"}
        with patch.object(Path, "is_file", autospec=True, side_effect=lambda p: p in existing):
            self.assertEqual(discover_default_inputs(repo / "website", home),
                             (repo / "product RMT.tex", repo, "repository"))

    def test_current_staging_layout_has_only_a_home_relative_fallback(self):
        stage = SCRIPT_DIR / "example-stage"
        home = SCRIPT_DIR / "example-home"
        lean = stage / "work/GinibreProducts"
        source = home / "Desktop/product RMT/product RMT.tex"
        existing = {lean / "GinibreProducts/Main/Theorem.lean", source}
        with patch.object(Path, "is_file", autospec=True, side_effect=lambda p: p in existing):
            self.assertEqual(discover_default_inputs(stage / "sites/ginibre-products", home),
                             (source, lean, "staging"))

    def test_incomplete_clone_does_not_read_an_unrelated_desktop_paper(self):
        repo = SCRIPT_DIR / "incomplete-clone"
        home = SCRIPT_DIR / "example-home"
        existing = {repo / "GinibreProducts/Main/Theorem.lean", home / "Desktop/product RMT/product RMT.tex"}
        with patch.object(Path, "is_file", autospec=True, side_effect=lambda p: p in existing):
            self.assertEqual(discover_default_inputs(repo / "website", home),
                             (None, None, "explicit-paths-required"))

    def test_explicit_node_precedes_path(self):
        requested = SCRIPT_DIR / "node-explicit.exe"
        with patch.object(Path, "is_file", return_value=True), patch("validate_math.shutil.which") as which:
            self.assertEqual(resolve_node(requested), requested.resolve())
            which.assert_not_called()

    def test_path_node_precedes_an_installed_bundle(self):
        executable = SCRIPT_DIR / "path-node"
        with patch("validate_math.shutil.which", return_value=str(executable)), patch.object(Path, "is_file") as is_file:
            self.assertEqual(resolve_node(), executable)
            is_file.assert_not_called()

    def test_bundle_is_used_only_when_installed(self):
        home = SCRIPT_DIR / "example-home"
        bundled = home / ".cache/codex-runtimes/codex-primary-runtime/dependencies/node/bin/node.exe"
        with patch("validate_math.shutil.which", return_value=None), patch.object(Path, "is_file", autospec=True, side_effect=lambda p: p == bundled):
            self.assertEqual(resolve_node(home_dir=home), bundled)
        with patch("validate_math.shutil.which", return_value=None), patch.object(Path, "is_file", return_value=False):
            with self.assertRaisesRegex(FileNotFoundError, "--node"):
                resolve_node(home_dir=home)


class ParserTests(unittest.TestCase):
    def test_explicit_lean_references_keep_order_and_statement_ownership(self):
        p = PaperParser(small_paper(r"""
\section{A}
\begin{theorem}\label{first}Text.\end{theorem}
\leanref{Example.firstProof}
\leanref{Example.firstBound}
\begin{proof}Proof.\end{proof}
\begin{lemma}\label{second}More.\end{lemma}
\leanref{Example.secondProof}
"""))
        root = p.parse()
        statements = [n for n in p.nodes if n["kind"] == "statement"]
        self.assertEqual(statements[0]["_leanRefs"], ["Example.firstProof", "Example.firstBound"])
        self.assertEqual(statements[1]["_leanRefs"], ["Example.secondProof"])
        self.assertEqual(len(p.lean_annotations), 3)
        self.assertFalse(p.diagnostics)
        self.assertNotIn("leanref", "".join(p.render(n) for n in root))

    def test_orphan_lean_reference_is_an_error(self):
        p = PaperParser(small_paper(r"\leanref{Example.orphan}\section{A}Text."))
        p.parse()
        self.assertTrue(any(d["code"] == "leanref-without-statement" and d["severity"] == "error" for d in p.diagnostics))

    def test_shared_statement_and_equation_counters(self):
        source = small_paper(r"""
\section{First}\label{s}
\begin{theorem}\label{t}Text.\end{theorem}
\begin{lemma}\label{l}More.\end{lemma}
\begin{align} a&=b\label{a}\\ c&=d\notag\\ e&=f\label{e}\end{align}
\section{Second}
\begin{lemma}\label{l2}Text.\end{lemma}
\begin{equation}x=y\label{x}\end{equation}
""")
        p = PaperParser(source)
        p.parse()
        self.assertEqual({key: p.label_map[key]["number"] for key in ("s", "t", "l", "a", "e", "l2", "x")},
                         {"s": "1", "t": "1.1", "l": "1.2", "a": "1.1", "e": "1.2", "l2": "2.1", "x": "2.1"})

    def test_nested_math_row_breaks_are_not_equation_counters(self):
        p = PaperParser(small_paper(r"""
\section{A}
\begin{align}
A&=\begin{pmatrix}1&2\\3&4\end{pmatrix}\label{m}\\
B&=\substack{x\\y}\label{b}
\end{align}
"""))
        p.parse()
        self.assertEqual(p.label_map["m"]["number"], "1.1")
        self.assertEqual(p.label_map["b"]["number"], "1.2")

    def test_safe_html_accents_and_unknown_constructs(self):
        p = PaperParser(small_paper(r"""
\section{A}
<script>alert('x')</script> M\"obius and \emph{safe <text>}. \mystery{retained payload}

\begin{unhandled}Every word remains.\end{unhandled}
"""))
        root = p.parse()
        rendered = "".join(p.render(node) for node in root)
        self.assertIn("&lt;script&gt;", rendered)
        self.assertNotIn("<script>", rendered)
        self.assertIn("Möbius", rendered)
        self.assertIn("retained payload", rendered)
        self.assertIn("Every word remains.", rendered)
        self.assertTrue(any(x["code"] == "unsupported-text-command" for x in p.diagnostics))
        self.assertTrue(any(x["code"] == "unsupported-environment" for x in p.diagnostics))

    def test_comments_do_not_remove_escaped_percent_or_change_lines(self):
        source = "First \\% retained. % comment\nSecond.\n"
        clean = strip_comments(source)
        self.assertEqual(len(clean), len(source))
        self.assertEqual(clean.count("\n"), source.count("\n"))
        self.assertIn(r"\% retained.", clean)
        self.assertNotIn("comment", clean)


class ActualManuscriptTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.paper = json.loads((SITE_DIR / "dist" / "paper.json").read_text(encoding="utf-8"))
        generated_name = cls.paper["metadata"]["source"]["fileName"]
        review_copy = SCRIPT_DIR / generated_name
        cls.source_path = TEST_SOURCE or (review_copy if review_copy.is_file() else DEFAULT_TEX)
        cls.original_bytes = cls.source_path.read_bytes()
        cls.parser = PaperParser(cls.original_bytes.decode("utf-8-sig"))
        cls.parser.parse()
        cls.index = HtmlIndex()
        cls.index.feed(cls.paper["articleHtml"])

    def test_all_manuscript_sections_statements_proofs_labels_and_references(self):
        d = self.paper["diagnostics"]
        self.assertEqual((d["sectionCount"], d["statementCount"], d["proofCount"]), (6, 19, 16))
        self.assertEqual((d["sourceLabelCount"], d["resolvedLabelCount"]), (100, 100))
        self.assertEqual(len(self.paper["references"]), 97)
        self.assertEqual(d["sourceInventory"], d["parsedInventory"])
        self.assertEqual(list(d["parsedInventory"]), sorted(d["parsedInventory"]))
        self.assertEqual(d["unresolvedReferences"], [])
        self.assertEqual(d["unsupported"], [])
        self.assertEqual(len(self.paper["bibliography"]), 1)
        self.assertEqual(self.paper["bibliography"][0]["key"], "liu2025edge")

    def test_exact_shared_numbering(self):
        labels = self.paper["labels"]
        expected = {"main-theorem": "1.1", "main-limit": "1.3", "exact-wick-formula": "2.1",
                    "connected-wick-cumulant": "2.1", "reduced-graph-lemma": "2.3",
                    "Fuss-Catalan-coefficients": "3.1", "corner-tree-table": "3.2",
                    "exact-reconstruction": "3.2", "graph-integral-definition": "5.3",
                    "moving-fiber-riemann": "5.4", "all-graph-bound": "5.7",
                    "one-face": "6.1", "two-faces": "6.2", "two-faces-exact": "6.7"}
        self.assertEqual({key: labels[key]["number"] for key in expected}, expected)

    def test_every_content_node_is_present_once_with_unique_real_anchors(self):
        counts = Counter(self.index.ids)
        self.assertTrue(all(value == 1 for value in counts.values()))
        for node in self.parser.nodes:
            if node["kind"] in {"paragraph", "heading", "statement", "proof", "math", "equation", "display"}:
                self.assertEqual(counts[node["id"]], 1, node["id"])
        for label in self.paper["labels"]:
            self.assertEqual(counts[label], 1, label)
        for link in self.index.links:
            if link.startswith("#"):
                self.assertIn(unquote(link[1:]), counts)
        self.assertNotIn("script", self.index.tags)
        self.assertNotIn("iframe", self.index.tags)

    def test_all_display_formula_tex_and_inline_formula_delimiters_survive(self):
        article = self.paper["articleHtml"]
        for item in self.paper["math"]:
            self.assertIn(html.escape(r"\[" + item["renderTex"] + r"\]"), article, item["id"])
        self.assertEqual(html.unescape(article).count(r"\begin{array}"), 5)
        self.assertEqual(html.unescape(article).count(r"\begin{pmatrix}"), 1)
        self.assertEqual(html.unescape(article).count(r"\begin{cases}"), 1)
        source_inline = len(re.findall(re.escape(r"\("), self.parser.text[self.parser.document_range[0]:self.parser.document_range[1]]))
        self.assertEqual(article.count('<span class="math">'), source_inline)

    def test_final_main_proof_and_bibliography_are_retained(self):
        main = next(x for x in self.paper["statements"] if x["id"] == "main-theorem")
        self.assertEqual(len(main["proofIds"]), 1)
        proof = next(x for x in self.paper["proofs"] if x["id"] == main["proofIds"][0])
        parsed_proof = next(n for n in self.parser.nodes if n["id"] == proof["id"])
        self.assertEqual(proof["source"]["line"], parsed_proof["source"]["line"])
        self.assertIn("The finite partition sum gives", self.paper["sections"][-1]["html"])
        self.assertIn('id="references"', self.paper["sections"][-1]["html"])
        self.assertIn("arxiv.org/abs/2508.17838v2", self.paper["sections"][-1]["html"])

    def test_original_hash_and_every_lean_source_location(self):
        self.assertEqual(hashlib.sha256(self.original_bytes).hexdigest(), self.paper["metadata"]["source"]["sha256"])
        configured = json.loads((SCRIPT_DIR / "lean_anchors.json").read_text(encoding="utf-8"))
        self.assertEqual(len(self.paper["leanAnchors"]), len(configured))
        for anchor in self.paper["leanAnchors"]:
            path = TEST_LEAN_ROOT / anchor["file"]
            raw = path.read_bytes()
            self.assertEqual(hashlib.sha256(raw).hexdigest(), anchor["sourceSha256"])
            line = raw.decode("utf-8-sig").splitlines()[anchor["line"] - 1]
            self.assertRegex(line, r"\b" + re.escape(anchor["name"]) + r"\b")
            self.assertEqual(anchor["verification"], "source-index-only")
            self.assertIn(anchor["signature"], raw.decode("utf-8-sig"))
            self.assertTrue(anchor["retainedModule"])
            declaration = lean_declarations(path)[anchor["name"]]
            self.assertEqual(anchor["qualifiedName"], declaration["qualifiedName"])
            self.assertEqual(anchor["sourceEndLine"], declaration["sourceEndLine"])
        main = next(x for x in self.paper["leanAnchors"] if x["name"] == "MainTheoremStatement")
        self.assertEqual(main["kind"], "def")
        self.assertEqual(main["role"], "specification")
        proofs = {x["qualifiedName"]: x for x in self.paper["leanAnchors"] if x["role"] == "proof"}
        for name in ("GinibreProducts.mainTheorem", "GinibreProducts.mainSupremum"):
            self.assertIn(name, proofs)
            self.assertEqual(proofs[name]["kind"], "theorem")
            self.assertEqual(proofs[name]["file"], "GinibreProducts/Main/Theorem.lean")
            self.assertIn("main-theorem", proofs[name]["manuscriptLabels"])
        main_statement = next(x for x in self.paper["statements"] if x["id"] == "main-theorem")
        self.assertEqual(main_statement["leanAnchorIds"][:2], ["GinibreProducts.mainTheorem", "GinibreProducts.mainSupremum"])

    def test_every_numbered_statement_has_reviewed_explicit_correspondence(self):
        anchors = {a["qualifiedName"]: a for a in self.paper["leanAnchors"]}
        modules = {m["path"] for m in json.loads((SITE_DIR / "dist/proof-data.json").read_text(encoding="utf-8"))["modules"]}
        self.assertEqual(len(self.paper["statements"]), 19)
        for statement in self.paper["statements"]:
            self.assertTrue(statement["leanAnchorIds"], statement["id"])
            self.assertTrue(statement["leanNotes"], statement["id"])
            if self.parser.lean_annotations:
                self.assertEqual(statement["annotationSource"], "tex")
            if statement["kind"] == "definition":
                self.assertTrue(any(anchors[x]["role"] == "definition" for x in statement["leanAnchorIds"]))
                self.assertFalse(any(anchors[x]["role"] == "proof" for x in statement["leanAnchorIds"]))
            for name in statement["leanAnchorIds"]:
                self.assertIn(name, anchors)
                self.assertIn(anchors[name]["file"], modules)
                self.assertTrue(anchors[name]["note"])
        if self.parser.lean_annotations:
            self.assertEqual(len(self.paper["explicitLeanReferences"]), sum(len(s["leanAnchorIds"]) for s in self.paper["statements"]))

    def test_annotations_preserve_original_manuscript_bytes(self):
        source = self.original_bytes.decode("utf-8-sig")
        recovered = remove_annotations(source).encode("utf-8")
        expected = "d097105515674bbd44b86a4f3cdcd91ae1d4ad34c38b381eab38711b54a1d0a2"
        self.assertEqual(hashlib.sha256(recovered).hexdigest(), expected)
        original = PaperParser(recovered.decode("utf-8"))
        original.parse()
        self.assertEqual([n["tex"] for n in original.nodes if n["kind"] in {"equation", "display"}],
                         [unwrap_symbols(n["tex"]) for n in self.parser.nodes if n["kind"] in {"equation", "display"}])


class LeanSourceIndexTests(unittest.TestCase):
    def test_namespace_and_same_line_attributes_are_indexed_without_comment_decoys(self):
        source = "namespace Outer\n/- theorem falseName : False := by sorry -/\nnamespace Inner\n@[simp] theorem actual (n : Nat) : n = n := by rfl\nend Inner\nend Outer\n"
        with patch.object(Path, "read_text", return_value=source):
            indexed = lean_declarations(Path("unused.lean"))
        self.assertEqual(set(indexed), {"actual"})
        self.assertEqual(indexed["actual"]["qualifiedName"], "Outer.Inner.actual")
        self.assertEqual(indexed["actual"]["signature"], "theorem actual (n : Nat) : n = n")
        self.assertEqual(indexed["actual"]["line"], 4)

    def test_local_let_in_result_type_does_not_truncate_signature(self):
        source = "namespace Outer\ntheorem actual :\n    letI : Fintype Nat := exampleInstance;\n    True := by trivial\nend Outer\n"
        with patch.object(Path, "read_text", return_value=source):
            declaration = lean_declarations(Path("unused.lean"))["actual"]
        self.assertEqual(declaration["signature"], "theorem actual :\n    letI : Fintype Nat := exampleInstance;\n    True")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(add_help=False)
    ap.add_argument("--source", type=Path)
    ap.add_argument("--lean-root", type=Path, default=DEFAULT_LEAN)
    args, remaining = ap.parse_known_args()
    TEST_SOURCE, TEST_LEAN_ROOT = args.source, args.lean_root
    unittest.main(argv=[sys.argv[0], *remaining], verbosity=2)
