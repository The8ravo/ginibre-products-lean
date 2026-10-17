"""Source packages must carry every input while preserving author bytes."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
from zipfile import ZipFile

import package_manuscript as packaging


class SourcePackageTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.site = self.root / "site"
        for folder in ("dist/figures", "scripts/figure_sources", "qa"):
            (self.site / folder).mkdir(parents=True, exist_ok=True)
        self.source = self.root / "article/main.tex"
        self.source.parent.mkdir()
        self.site_patch = patch.object(packaging, "SITE", self.site)
        self.site_patch.start()
        self.addCleanup(self.site_patch.stop)

    def manuscript(self, raw):
        self.source.write_bytes(raw)
        (self.site / "dist/paper.json").write_text(json.dumps({
            "metadata": {"source": {"sha256": hashlib.sha256(raw).hexdigest()}}
        }), encoding="utf-8")

    def test_external_figure_fallback_and_exact_tex_bytes_are_in_archive(self):
        raw = b"% UTF-8 and CRLF retained\r\n\\input{figures/source/embedded-figures.tex}\r\n"
        fallback = b"% fallback bytes\r\n\\def\\figure{native TikZ}\r\n"
        self.manuscript(raw)
        (self.site / "scripts/figure_sources/embedded-figures.tex").write_bytes(fallback)
        packaging.package(self.source)
        downloads = self.site / "dist/downloads"
        self.assertEqual((downloads / "product-RMT.tex").read_bytes(), raw)
        with ZipFile(downloads / "product-RMT-source.zip") as archive:
            self.assertEqual(archive.read("product RMT.tex"), raw)
            self.assertEqual(archive.read("figures/source/embedded-figures.tex"), fallback)
            readme = archive.read("README.txt").decode("utf-8")
            self.assertIn("requires these companion input files", readme)
            self.assertNotIn("compiles on its own", readme)
        receipt = json.loads((self.site / "qa/manuscript-downloads.json").read_text())
        self.assertEqual(receipt["requiredTexInputs"], ["figures/source/embedded-figures.tex"])

    def test_recursive_inputs_resolve_from_main_directory(self):
        self.manuscript(b"\\input{parts/one}\n")
        (self.source.parent / "parts").mkdir()
        (self.source.parent / "parts/one.tex").write_bytes(b"\\input{parts/two.tex}\r\n")
        (self.source.parent / "parts/two.tex").write_bytes(b"exact nested bytes\r\n")
        packaging.package(self.source)
        with ZipFile(self.site / "dist/downloads/product-RMT-source.zip") as archive:
            self.assertEqual(archive.read("parts/one.tex"), b"\\input{parts/two.tex}\r\n")
            self.assertEqual(archive.read("parts/two.tex"), b"exact nested bytes\r\n")

    def test_missing_dependency_rejects_before_download_is_replaced(self):
        self.manuscript(b"\\input{missing}\n")
        downloads = self.site / "dist/downloads"
        downloads.mkdir()
        tex = downloads / "product-RMT.tex"
        tex.write_bytes(b"previous reviewed download")
        with self.assertRaisesRegex(ValueError, "Missing source input"):
            packaging.package(self.source)
        self.assertEqual(tex.read_bytes(), b"previous reviewed download")
        self.assertFalse((downloads / "product-RMT-source.zip").exists())

    def test_comments_are_not_input_dependencies(self):
        self.assertEqual(packaging.input_paths(
            b"% \\input{missing}\n\\% literal percent % \\input{also-missing}\n"
            b"\\input{real} % trailing comment\n"), ["real.tex"])

    def test_unsafe_or_dynamic_paths_are_rejected(self):
        for value in (b"../secret", b"C:/secret", b"/secret", b"#1"):
            with self.subTest(path=value), self.assertRaises(ValueError):
                packaging.input_paths(b"\\input{" + value + b"}")

    def test_wrong_rendered_source_rejects_before_writing(self):
        self.manuscript(b"original")
        self.source.write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "exact currently rendered manuscript"):
            packaging.package(self.source)
        self.assertFalse((self.site / "dist/downloads").exists())


if __name__ == "__main__":
    unittest.main()
