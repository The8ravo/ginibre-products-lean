"""Semantic safeguards for reversible links and exact correspondence metadata."""
import json
from pathlib import Path
import unittest

from navigation_links import braced, linked_math, load_navigation, strip_navigation_annotations, symbol_calls, unwrap_symbols
from generate_paper import PaperParser, SITE_DIR


class AnnotationTests(unittest.TestCase):
    def test_nested_math_groups_survive_byte_exactly(self):
        tex = r"a+\leansymbol{mass}{\ell_{K,a}\{b\}}^2"
        self.assertEqual(unwrap_symbols(tex), r"a+\ell_{K,a}\{b\}^2")
        self.assertEqual(linked_math(tex), r"a+\href{#symbol-mass}{\ell_{K,a}\{b\}}^2")

    def test_links_cannot_nest_or_supply_a_url_as_an_id(self):
        for tex in (r"\leansymbol{javascript:bad}{x}", r"\leansymbol{x}{\leansymbol{y}{z}}"):
            with self.assertRaises(ValueError):
                linked_math(tex)

    def test_annotation_blocks_remove_without_touching_neighbors(self):
        source = "A\n% BEGIN LEAN NAVIGATION MACROS (annotation only)\nignored\n% END LEAN NAVIGATION MACROS\nB"
        self.assertEqual(strip_navigation_annotations(source), "AB")
        source = "A\n% BEGIN LEAN EQUATION LINKS eq\nignored\n% END LEAN EQUATION LINKS\nB"
        self.assertEqual(strip_navigation_annotations(source), "AB")

    def test_equation_annotation_does_not_attach_to_a_statement(self):
        source = r"""\begin{document}
\section{A}
\begin{equation}x=y\label{e}\end{equation}
\leanequation{e}
\end{document}"""
        parser = PaperParser(source)
        parser.parse()
        self.assertEqual([entry["label"] for entry in parser.equation_annotations], ["e"])
        self.assertEqual(parser.lean_annotations, [])
        self.assertEqual(parser.label_map["e"]["number"], "1.1")
        self.assertFalse(parser.diagnostics)


class PublishedNavigationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.paper = json.loads((SITE_DIR / "dist/paper.json").read_text(encoding="utf-8"))

    def test_all_navigation_targets_are_real_source_anchors(self):
        anchors = {entry["id"]: entry for entry in self.paper["leanAnchors"]}
        symbols = self.paper.get("symbols", [])
        equations = self.paper.get("equationLinks", [])
        self.assertTrue(symbols, "Published paper must include its reviewed notation map")
        self.assertTrue(equations, "Published paper must include equation correspondences")
        for entry in symbols + equations:
            self.assertTrue(entry["note"])
            self.assertEqual(entry["leanAnchorIds"], list(dict.fromkeys(entry["qualifiedNames"])))
            for name in entry["leanAnchorIds"]:
                self.assertIn(name, anchors)
                self.assertTrue(anchors[name]["sourceSha256"])
        for entry in equations:
            if entry.get("targetId"):
                self.assertEqual(entry["targetId"], entry["equationId"])
                self.assertTrue(entry["targetTexSha256"])
                self.assertTrue(any(row["id"] == entry["equationId"] for row in self.paper["math"]))
            else:
                self.assertEqual(self.paper["labels"][entry["label"]]["id"], entry["equationId"])
                self.assertEqual(self.paper["labels"][entry["label"]]["kind"], "equation")

    def test_every_symbol_href_has_a_reviewed_id(self):
        symbols = {entry["id"] for entry in self.paper.get("symbols", [])}
        self.assertTrue(symbols)
        occurrences = self.paper.get("symbolOccurrences", [])
        self.assertTrue(occurrences)
        self.assertTrue(all(entry["symbolId"] in symbols for entry in occurrences))
        self.assertEqual(len(occurrences), sum(entry["occurrenceCount"] for entry in self.paper["symbols"]))


if __name__ == "__main__":
    unittest.main(verbosity=2)
