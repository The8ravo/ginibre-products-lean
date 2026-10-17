# Ginibre figure source package

These are original vector figures. Mathematical labels are native TeX math,
not Unicode text positioned by a separate drawing library. The same TikZ body
produces the external PDF, outlined SVG, and the article's native TikZ fallback.

## Build

Run `python build_figures.py` in this directory when it contains the nine `.tikz`
files and `captions.json`. Alternatively use
`python build_figures.py --source-dir PATH_TO_FLAT_SOURCE_DIRECTORY`.

The script requires an installed TeX distribution with TikZ, standalone,
Latin Modern, amsmath and amssymb, and Poppler's `pdftocairo`, `pdfinfo`,
`pdffonts` and `pdftoppm`. The Windows default is
`C:\texlive\2023\bin\windows`; use `--texbin` to override it. Missing packages
are reported as errors; the script never installs packages or enables shell escape.

Outputs are in `output/pdf`, `output/svg`, `output/png` (150 dpi previews),
`output/tikz`, and `output/source` (a portable copy of this package). A complete
nine-figure build writes `manifest.json` and
`output/tikz/embedded-figures.tex`. Preliminary subset builds write explicitly
named `.partial` manifests/fallbacks and must not be used for delivery.
Use `--reuse-unchanged` to rebuild only modified source bodies while regenerating
the complete nine-figure manifest and fallback file. Reuse requires exact source,
PDF and SVG hashes, and the unchanged normalized TikZ body.

## Checks

Every PDF is one page and at most 478 pt wide including its two 4 pt margins.
All TeX fonts must be embedded and subsetted. Every SVG contains outlined TeX
glyphs and vector drawing paths, with no raster images, foreign objects or text
elements. The manifest records dimensions, font names and source/PDF/SVG hashes.
Compilation rejects missing glyphs, overfull boxes and LaTeX warnings.

The article fallback macros are named
`\csname ginibreFigure@SLUG\endcsname`; they require TikZ and the normal
article math packages. They wrap each source body in a local group.
Only standalone figures are compiled by this script, never the full article.
