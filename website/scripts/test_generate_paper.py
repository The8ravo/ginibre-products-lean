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
import tempfile
import unittest
from unittest.mock import patch
from urllib.parse import unquote

sys.dont_write_bytecode = True
from generate_paper import DEFAULT_LEAN, DEFAULT_TEX, PaperParser, SCRIPT_DIR, SITE_DIR, STATEMENTS, discover_default_inputs, generate, lean_declarations, load_figure_manifest, strip_comments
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
        self.images = []

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        self.tags.append(tag)
        if "id" in attrs:
            self.ids.append(attrs["id"])
        if tag == "a":
            self.links.append(attrs.get("href", ""))
        if tag == "img":
            self.images.append(attrs)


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
    def test_paragraph_target_does_not_attach_to_the_previous_equation(self):
        p = PaperParser(small_paper(r"""
\section{Main}\subsection{Part}\label{part}
\begin{equation}x=y\label{before}\end{equation}
\paragraph{Details and bounds.}\label{details}More text.
\begin{lemma}\label{after}Result.\end{lemma}
\begin{equation}y=z\label{after-eq}\end{equation}
"""))
        root = p.parse()
        target = p.bindings['details']
        self.assertEqual(target['kind'], 'heading')
        self.assertEqual(target['level'], 4)
        self.assertIsNone(target['number'])
        self.assertEqual(p.label_map['details']['kind'], 'paragraph')
        self.assertEqual(p.uid_map[target['_parentUid']]['id'], 'part')
        self.assertNotEqual(target['id'], p.label_map['before']['id'])
        self.assertEqual(p.label_map['before']['number'], '1.1')
        self.assertEqual(p.label_map['after-eq']['number'], '1.2')
        self.assertEqual(p.label_map['after']['number'], '1.1')
        rendered = ''.join(p.render(n) for n in root)
        self.assertIn('paper-paragraph-heading', rendered)
        self.assertIn('Details and bounds.</h5>', rendered)
        self.assertNotIn(r'\paragraph', rendered)
        self.assertFalse(p.diagnostics)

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

    def test_appendix_resets_printed_counters_without_resetting_section_order(self):
        p = PaperParser(small_paper(r"""
\section{Main}\label{s-main}
\begin{theorem}\label{main}Text.\end{theorem}
\begin{equation}x=y\label{main-eq}\end{equation}
\appendix
\section{First appendix}\label{app-a}
\subsection{Part}\label{app-part}
\begin{lemma}\label{app-lemma}Text.\end{lemma}
\begin{align}a&=b\label{app-eq}\\c&=d\notag\\e&=f\label{app-eq-two}\end{align}
\section{Second appendix}\label{app-b}
\begin{theorem}\label{app-theorem}Text.\end{theorem}
\begin{equation}x=z\label{app-final-eq}\end{equation}
"""))
        root = p.parse()
        expected = {"s-main": "1", "main": "1.1", "main-eq": "1.1", "app-a": "A", "app-part": "A.1",
                    "app-lemma": "A.1", "app-eq": "A.1", "app-eq-two": "A.2", "app-b": "B",
                    "app-theorem": "B.1", "app-final-eq": "B.1"}
        self.assertEqual({key: value["number"] for key, value in p.label_map.items()}, expected)
        headings = [n for n in root if n["kind"] == "heading" and n["level"] == 1]
        self.assertEqual([n["sectionIndex"] for n in headings], [1, 2, 3])
        self.assertEqual([n["appendix"] for n in headings], [False, True, True])
        self.assertEqual(p.bindings["app-theorem"]["sectionIndex"], 3)
        self.assertEqual(p.uid_map[p.bindings["app-part"]["_parentUid"]]["id"], "app-a")
        self.assertFalse(p.diagnostics)

    def test_registered_figures_keep_caption_math_labels_positions_and_global_numbers(self):
        with tempfile.TemporaryDirectory() as temporary:
            asset_root = Path(temporary)
            (asset_root / "figures").mkdir()
            (asset_root / "figures/graph.svg").write_text('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 10 10"/>', encoding="utf-8")
            manifest = {"graph": {"src": "figures/graph.svg", "alt": 'A "quoted" <graph> & vertices', "pdf": "figures/graph.pdf"}}
            p = PaperParser(small_paper(r"""
\section{Main}\label{main}
\begin{figure}[htbp]
\centering\paperfigure{graph}
\caption[Short]{A \emph{colored} graph with \(x=y\); see Section~\ref{main}.\label{fig:first}}
\label{fig:alias}
\end{figure}
\appendix\section{More}
\begin{figure}\includegraphics[width=.8\linewidth]{figures/graph.pdf}\caption{Second.}\label{fig:second}\end{figure}
See Figure~\ref{fig:first} and Figure~\ref{fig:second}.
"""), figure_manifest=manifest, asset_root=asset_root)
            root = p.parse()
            rendered = "".join(p.render(n) for n in root)
            figures = [n for n in p.nodes if n["kind"] == "figure"]
            self.assertEqual([n["number"] for n in figures], ["1", "2"])
            self.assertEqual(p.label_map["fig:first"]["kind"], "figure")
            self.assertEqual(p.label_map["fig:first"]["display"], "Figure 1")
            self.assertEqual(p.label_map["fig:alias"]["id"], "fig:first")
            self.assertEqual(figures[1]["sectionIndex"], 2)
            self.assertEqual(figures[0]["source"]["line"], p.original[:figures[0]["_start"]].count("\n") + 1)
            self.assertEqual(p.line(figures[0]["captionOffset"]), p.original[:figures[0]["captionOffset"]].count("\n") + 1)
            self.assertIn('<em>colored</em>', rendered)
            self.assertIn(html.escape(r"\(x=y\)"), rendered)
            self.assertIn('data-reference-kind="figure"', rendered)
            self.assertNotIn("graph.pdf", rendered)
            self.assertNotIn('<graph>', rendered)
            index = HtmlIndex()
            index.feed(rendered)
            self.assertEqual([image["src"] for image in index.images], ["figures/graph.svg"] * 2)
            self.assertEqual(index.images[0]["alt"], manifest["graph"]["alt"])
            self.assertEqual(index.tags.count("picture"), 2)
            self.assertEqual(index.tags.count("figcaption"), 2)
            self.assertTrue(all(count == 1 for count in Counter(index.ids).values()))
            self.assertFalse(p.diagnostics)

    def test_native_tikz_uses_a_registered_label_match(self):
        with tempfile.TemporaryDirectory() as temporary:
            asset_root = Path(temporary)
            (asset_root / "figures").mkdir()
            (asset_root / "figures/graph.svg").write_text('<svg/>', encoding="utf-8")
            p = PaperParser(small_paper(r"""
\section{A}
\begin{figure}\centering
\begin{tikzpicture}[scale=1]\node at (0,0) {\(x\)};\end{tikzpicture}
\caption{Graph.}\label{fig:graph}\end{figure}
"""), figure_manifest={"graph": {"src": "figures/graph.svg", "alt": "One vertex"}}, asset_root=asset_root)
            root = p.parse()
            rendered = "".join(p.render(n) for n in root)
            self.assertIn('src="figures/graph.svg"', rendered)
            self.assertNotIn("tikzpicture", rendered)
            self.assertFalse(p.diagnostics)

    def test_figure_paths_cannot_become_remote_urls_or_leave_registered_assets(self):
        unsafe = ["../graph.svg", "figures/../graph.svg", "figures/sub/../../graph.svg", "/figures/graph.svg",
                  "https://example.test/graph.svg", "//example.test/graph.svg", "figures/%2e%2e/graph.svg",
                  "figures/graph.svg?download=1", "figures/graph.svg#fragment", r"figures\graph.svg", "figures/graph.pdf"]
        for src in unsafe:
            with self.subTest(src=src):
                p = PaperParser(small_paper(r"\section{A}\begin{figure}\paperfigure{graph}\caption{Graph.}\label{fig:graph}\end{figure}"),
                                figure_manifest={"graph": {"src": src, "alt": "A graph"}})
                root = p.parse()
                rendered = "".join(p.render(n) for n in root)
                self.assertTrue(any(d["code"] == "unsafe-or-missing-figure-asset" and d["severity"] == "error" for d in p.diagnostics))
                self.assertNotIn("<img", rendered)

    def test_unregistered_and_incomplete_figures_are_errors(self):
        p = PaperParser(small_paper(r"\section{A}\begin{figure}\paperfigure{unknown}\end{figure}"), figure_manifest={})
        p.parse()
        self.assertEqual({d["code"] for d in p.diagnostics}, {"unregistered-figure", "figure-caption-count"})

    def test_registered_missing_file_and_empty_alt_are_errors(self):
        with tempfile.TemporaryDirectory() as temporary:
            asset_root = Path(temporary)
            (asset_root / "figures").mkdir()
            for exists, alt in [(False, "A graph"), (True, "")]:
                if exists:
                    (asset_root / "figures/graph.svg").write_text('<svg/>', encoding="utf-8")
                p = PaperParser(small_paper(r"\section{A}\begin{figure}\paperfigure{graph}\caption{Graph.}\end{figure}"),
                                figure_manifest={"graph": {"src": "figures/graph.svg", "alt": alt}}, asset_root=asset_root)
                p.parse()
                self.assertTrue(any(d["code"] == "unsafe-or-missing-figure-asset" for d in p.diagnostics))

    def test_full_generation_keeps_appendix_ownership_and_registered_figure_metadata(self):
        with tempfile.TemporaryDirectory() as temporary:
            site = Path(temporary)
            scripts = site / "scripts"
            scripts.mkdir()
            (site / "dist/figures").mkdir(parents=True)
            (site / "dist/figures/graph.svg").write_text('<svg/>', encoding="utf-8")
            manifest_path = scripts / "figure_manifest.json"
            manifest_path.write_text(json.dumps({"figures": {"graph": {"src": "figures/graph.svg", "alt": "One graph"}}}), encoding="utf-8")
            anchors_path = scripts / "lean_anchors.json"
            anchors_path.write_text("[]", encoding="utf-8")
            source = site / "paper.tex"
            source.write_text(small_paper(r"""
\textbf{Keywords.} Example.
\section{Main}\label{main}
\begin{theorem}\label{main-theorem}Text.\end{theorem}
\appendix\section{First appendix}\label{app-a}
\begin{lemma}\label{lemma-a}Text.\end{lemma}
\begin{equation}x=y\label{eq-a}\end{equation}
\section{Second appendix}\label{app-b}
\begin{lemma}\label{lemma-b}Text.\end{lemma}
\begin{figure}\paperfigure{graph}\caption{See \(x=y\) and Appendix~\ref{app-a}.}\label{fig:graph}\end{figure}
See Figure~\ref{fig:graph} and \eqref{eq-a}.
""").replace(r"\begin{abstract}", r"\hfill{\textit{A dedication.}}" + "\n\n" + r"\begin{abstract}"),
                              encoding="utf-8")
            original = source.read_bytes()
            with patch("generate_paper.SITE_DIR", site):
                result = generate(source, site, site / "reproduced-paper.json", anchors_path, manifest_path)
            self.assertEqual([section["number"] for section in result["sections"]], ["1", "A", "B"])
            self.assertEqual([statement["sectionId"] for statement in result["statements"]], ["main", "app-a", "app-b"])
            self.assertEqual([statement["number"] for statement in result["statements"]], ["1.1", "A.1", "B.1"])
            self.assertEqual(result["figures"][0]["sectionId"], "app-b")
            self.assertEqual(result["figures"][0]["asset"]["src"], "figures/graph.svg")
            self.assertIn('class="math"', result["figures"][0]["captionHtml"])
            self.assertEqual({reference["label"]: reference["targetKind"] for reference in result["references"]},
                             {"app-a": "section", "fig:graph": "figure", "eq-a": "equation"})
            self.assertEqual(result["diagnostics"]["unsupported"], [])
            self.assertIn("<em>A dedication.</em>", result["preAbstractHtml"])
            self.assertIn("<strong>Keywords.</strong> Example.", result["frontMatterHtml"])
            article = result["articleHtml"]
            self.assertLess(article.index("A dedication."), article.index("Abstract."))
            self.assertLess(article.index("Abstract."), article.index("Keywords."))
            self.assertEqual(result["diagnostics"]["figureCount"], result["diagnostics"]["sourceFigureCount"])
            self.assertEqual(source.read_bytes(), original)
            self.assertEqual(json.loads((site / "reproduced-paper.json").read_text(encoding="utf-8")), result)

    def test_safe_html_accents_and_unknown_constructs(self):
        p = PaperParser(small_paper(r"""
\section{A}
<script>alert('x')</script> M\"obius, Erd\H{o}s, and \emph{safe <text>}. \mystery{retained payload}

\begin{unhandled}Every word remains.\end{unhandled}
"""))
        root = p.parse()
        rendered = "".join(p.render(node) for node in root)
        self.assertIn("&lt;script&gt;", rendered)
        self.assertNotIn("<script>", rendered)
        self.assertIn("Möbius", rendered)
        self.assertIn("Erdős", rendered)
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
        cls.baseline_bytes = (SCRIPT_DIR / "manuscript-baseline.tex").read_bytes()
        cls.baseline = PaperParser(cls.baseline_bytes.decode("utf-8-sig"))
        cls.baseline.parse()
        cls.index = HtmlIndex()
        cls.index.feed(cls.paper["articleHtml"])

    def test_all_manuscript_sections_statements_proofs_labels_and_references(self):
        d = self.paper["diagnostics"]
        source = self.parser.text[slice(*self.parser.document_range)]
        inventory = {env: len(re.findall(r"\\begin\s*\{" + env + r"\}", source))
                     for env in sorted(STATEMENTS | {"proof"})}
        sections = len(re.findall(r"\\section\*?\s*\{", source))
        statements = sum(count for env, count in inventory.items() if env != "proof")
        source_labels = re.findall(r"\\label\s*\{([^{}]+)\}", self.parser.text)
        self.assertEqual((d["sectionCount"], d["statementCount"], d["proofCount"]), (sections, statements, inventory["proof"]))
        self.assertEqual((d["sourceLabelCount"], d["resolvedLabelCount"]), (len(source_labels), len(source_labels)))
        self.assertEqual(set(self.paper["labels"]), set(source_labels))
        self.assertEqual(len(self.paper["references"]), len(re.findall(r"\\(?:eqref|ref)\s*\{([^{}]+)\}", source)))
        self.assertEqual(d["sourceInventory"], inventory)
        self.assertEqual(d["sourceInventory"], d["parsedInventory"])
        self.assertEqual(list(d["parsedInventory"]), sorted(d["parsedInventory"]))
        self.assertEqual(d["unresolvedReferences"], [])
        self.assertEqual(d["unsupported"], [])
        self.assertEqual([entry["key"] for entry in self.paper["bibliography"]],
                         re.findall(r"\\bibitem\s*(?:\[[^\]]+\])?\s*\{([^{}]+)\}", source))
        self.assertIn("LZ25", [entry["key"] for entry in self.paper["bibliography"]])

    def test_exact_shared_numbering(self):
        self.assertEqual({key: (label["number"], label["kind"], label["id"], label["display"])
                          for key, label in self.paper["labels"].items()},
                         {key: (label["number"], label["kind"], label["id"], label["display"])
                          for key, label in self.baseline.label_map.items()})
        self.assertEqual(self.paper["labels"]["thm:main"]["number"], "1.1")
        self.assertEqual(self.paper["labels"]["thm:leading-singular-values"]["number"], "1.2")
        self.assertEqual(self.paper["labels"]["eq:main-comparison"]["number"], "1.3")
        appendix_sections = [section for section in self.paper["sections"] if section.get("appendix")]
        baseline_appendices = [node for node in self.baseline.nodes
                               if node["kind"] == "heading" and node["level"] == 1 and node["appendix"]]
        self.assertEqual([section["number"] for section in appendix_sections],
                         [node["number"] for node in baseline_appendices])
        for statement in self.paper["statements"]:
            parsed = next(n for n in self.parser.nodes if n["kind"] == "statement" and n["id"] == statement["id"])
            self.assertEqual(statement["sectionId"], self.paper["sections"][parsed["sectionIndex"] - 1]["id"])

    def test_every_content_node_is_present_once_with_unique_real_anchors(self):
        counts = Counter(self.index.ids)
        self.assertTrue(all(value == 1 for value in counts.values()))
        for node in self.parser.nodes:
            if node["kind"] in {"paragraph", "heading", "statement", "proof", "math", "equation", "display", "figure"}:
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
        source_math = "\n".join(node["tex"] for node in self.parser.nodes if node["kind"] in {"equation", "display"})
        math_environments = set(re.findall(r"\\begin\{([^{}]+)\}", source_math))
        for env in math_environments:
            wrappers = sum(n["aligned"] for n in self.parser.nodes if n["kind"] in {"equation", "display"}) if env == "aligned" else 0
            self.assertEqual(html.unescape(article).count(r"\begin{" + env + "}"), source_math.count(r"\begin{" + env + "}") + wrappers, env)
        start, end = self.parser.document_range
        prose = self.parser.text[start:end]
        # Displays are checked above. Math inside their text is part of the display.
        blocks = [n for n in self.parser.nodes if n["kind"] in {"figure", "equation", "display"}]
        for block in reversed(blocks):
            prose = prose[:block["_start"] - start] + block.get("caption", " ") + prose[block["_end"] - start:]
        source_inline = len(re.findall(re.escape(r"\("), prose)) + len(re.findall(r"(?<!\\)\$", prose)) // 2
        self.assertEqual(article.count('<span class="math">'), source_inline)

    def test_final_main_proof_and_bibliography_are_retained(self):
        for label in ("thm:main", "thm:leading-singular-values"):
            main = next(x for x in self.paper["statements"] if x["id"] == label)
            self.assertEqual(len(main["proofIds"]), 1)
            proof = next(x for x in self.paper["proofs"] if x["id"] == main["proofIds"][0])
            parsed_proof = next(n for n in self.parser.nodes if n["id"] == proof["id"])
            self.assertEqual(proof["source"]["line"], parsed_proof["source"]["line"])
            owning_sections = [section for section in self.paper["sections"] if 'id="' + proof["id"] + '"' in section["html"]]
            self.assertEqual(len(owning_sections), 1)
            self.assertIn(self.parser.render(parsed_proof), owning_sections[0]["html"])
        self.assertIn('id="references"', self.paper["articleHtml"])
        self.assertIn("arxiv.org/abs/2508.17838v2", self.paper["articleHtml"])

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
        proofs = {x["qualifiedName"]: x for x in self.paper["leanAnchors"] if x["role"] == "proof"}
        targets = ("GinibreProducts.traceComparisonWithWishart", "GinibreProducts.mixedTraceMoments_uniformlyBounded",
                   "GinibreProducts.mainTheorem", "GinibreProducts.mainSupremum")
        for name in targets:
            self.assertIn(name, proofs)
            self.assertEqual(proofs[name]["kind"], "theorem")
            self.assertIn("thm:main", proofs[name]["manuscriptLabels"])
        main_statement = next(x for x in self.paper["statements"] if x["id"] == "thm:main")
        self.assertEqual(main_statement["leanAnchorIds"][:len(targets)], list(targets))

    def test_numbered_statements_keep_their_reviewed_correspondences(self):
        anchors = {a["qualifiedName"]: a for a in self.paper["leanAnchors"]}
        modules = {m["path"] for m in json.loads((SITE_DIR / "dist/proof-data.json").read_text(encoding="utf-8"))["modules"]}
        self.assertEqual(len(self.paper["statements"]), sum(n["kind"] == "statement" for n in self.baseline.nodes))
        self.assertTrue(any(statement["leanAnchorIds"] for statement in self.paper["statements"]))
        for statement in self.paper["statements"]:
            if not statement["leanAnchorIds"]:
                self.assertEqual(statement["leanNotes"], [], statement["id"])
                continue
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

    def test_annotations_preserve_approved_revised_manuscript_bytes(self):
        source = self.original_bytes.decode("utf-8-sig")
        recovered = remove_annotations(source).encode("utf-8")
        self.assertEqual(recovered, self.baseline_bytes)
        original = PaperParser(recovered.decode("utf-8"))
        original.parse()
        self.assertEqual([n["tex"] for n in original.nodes if n["kind"] in {"equation", "display"}],
                         [unwrap_symbols(n["tex"]) for n in self.parser.nodes if n["kind"] in {"equation", "display"}])

    def test_all_source_figures_have_one_local_asset_caption_and_real_reference_target(self):
        figures = self.paper["figures"]
        parsed = [node for node in self.parser.nodes if node["kind"] == "figure"]
        expected_labels = {"fig:" + slug for slug in ("trace-word", "wick-data", "ribbon-corners", "reduction",
                                                     "first-path-full", "corner-slots-full", "color-path", "vertex-matrix",
                                                     "ft-polytope", "cycle-root-factors")}
        self.assertEqual({label for figure in figures for label in figure["labels"]}, expected_labels)
        self.assertEqual(self.paper["diagnostics"]["figureCount"], self.paper["diagnostics"]["sourceFigureCount"])
        self.assertEqual([item["id"] for item in figures], [item["id"] for item in parsed])
        self.assertEqual([item["number"] for item in figures], [str(index) for index in range(1, len(parsed) + 1)])
        self.assertEqual(len(self.index.images), len(figures))
        self.assertEqual(self.index.tags.count("figure"), len(figures))
        self.assertEqual(self.index.tags.count("figcaption"), len(figures))
        manifest = load_figure_manifest(SCRIPT_DIR / "figure_manifest.json")
        self.assertEqual({figure["asset"]["slug"] for figure in figures}, set(manifest))
        for figure, source_node, image in zip(figures, parsed, self.index.images):
            self.assertEqual(figure["source"], source_node["source"])
            self.assertEqual(figure["captionSource"]["line"], self.parser.line(source_node["captionOffset"]))
            self.assertEqual(figure["caption"], source_node["caption"])
            self.assertEqual(image["src"], figure["asset"]["src"])
            self.assertEqual(image["alt"], figure["asset"]["alt"])
            self.assertTrue((SITE_DIR / "dist" / image["src"]).is_file())
            for label in figure["labels"]:
                self.assertEqual(self.paper["labels"][label]["kind"], "figure")
                self.assertEqual(self.paper["labels"][label]["id"], figure["id"])
        for reference in self.paper["references"]:
            self.assertEqual(reference["targetKind"], self.paper["labels"][reference["label"]]["kind"])


class LeanSourceIndexTests(unittest.TestCase):
    def test_namespace_and_same_line_attributes_are_indexed_without_comment_decoys(self):
        source = "namespace Outer\n/- theorem falseName : False := by sorry -/\nnamespace Inner\n@[simp] theorem actual (n : Nat) : n = n := by rfl\nend Inner\nend Outer\n"
        with patch.object(Path, "read_bytes", return_value=source.encode("utf-8")):
            indexed = lean_declarations(Path("unused.lean"))
        self.assertEqual(set(indexed), {"actual"})
        self.assertEqual(indexed["actual"]["qualifiedName"], "Outer.Inner.actual")
        self.assertEqual(indexed["actual"]["signature"], "theorem actual (n : Nat) : n = n")
        self.assertEqual(indexed["actual"]["line"], 4)

    def test_local_let_in_result_type_does_not_truncate_signature(self):
        source = "namespace Outer\ntheorem actual :\n    letI : Fintype Nat := exampleInstance;\n    True := by trivial\nend Outer\n"
        with patch.object(Path, "read_bytes", return_value=source.encode("utf-8")):
            declaration = lean_declarations(Path("unused.lean"))["actual"]
        self.assertEqual(declaration["signature"], "theorem actual :\n    letI : Fintype Nat := exampleInstance;\n    True")

    def test_crlf_signatures_and_definition_slices_preserve_verified_bytes(self):
        source = ("namespace Outer\r\ndef actual (n : Nat) :\r\n    Nat := n\r\n\r\n"
                  "theorem next : True := by trivial\r\nend Outer\r\n")
        with patch.object(Path, "read_bytes", return_value=source.encode("utf-8")):
            declaration = lean_declarations(Path("unused.lean"))["actual"]
        self.assertEqual(declaration["signature"], "def actual (n : Nat) :\r\n    Nat")
        self.assertIn(declaration["signature"], source)
        self.assertEqual(declaration["definitionSource"], "def actual (n : Nat) :\r\n    Nat := n")
        self.assertEqual((declaration["line"], declaration["sourceEndLine"]), (2, 3))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(add_help=False)
    ap.add_argument("--source", type=Path)
    ap.add_argument("--lean-root", type=Path, default=DEFAULT_LEAN)
    args, remaining = ap.parse_known_args()
    TEST_SOURCE, TEST_LEAN_ROOT = args.source, args.lean_root
    unittest.main(argv=[sys.argv[0], *remaining], verbosity=2)
