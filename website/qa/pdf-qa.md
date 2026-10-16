PDF export QA: PASS. No rendering defect or unresolved reference was found in the reviewed scope.

Reviewed the exact accepted 27-page annotated PDF, `paper-build/ginibre-products-annotated.pdf`, with SHA-256 `B95B9EC076F9A2F7217391B9E77F7120A5C87469B47958D4C24DD8DD552FFED2`. The approved annotation source SHA-256 is `3A6BC9AD48CAC8F26EF4A6DCAAAFDA923CD4B0637443257A71F15FA2FA89614A`. Both files remained unchanged during QA. Every listed exported copy is byte-identical to the reviewed PDF: `C:\Users\Guangyi Zou\Documents\Codex\2026-10-14\tr\sites\ginibre-products\dist\downloads\ginibre-products.pdf`; `C:\Users\Guangyi Zou\Desktop\product RMT\product RMT.pdf`.

All 27 pages were extracted with pypdf and Poppler and rendered at 96 dpi. All five contact sheets were visually inspected. Full 160 dpi pages 1, 2, 4, 5, 9, 10, 11, 13, 14, 16, 18, 19, 21, 22, 25, 26, 27 were inspected individually, covering every annotation page plus the first and last pages.

| Check | Result |
| --- | --- |
| Page count, size and footers | 27 US Letter pages; footer numbers 1 through 27 match |
| Lean reference text | All 79 occurrences (78 unique exact names) extracted; all 19 statement annotation groups present |
| Annotation layout | All 79 labels visually checked; readable and inside the text area, including the longest 88-character name |
| Embedded fonts | All 33 font entries embedded, subsetted and Unicode-mapped |
| Unresolved references | No `??` markers in either extraction; all 98 internal link annotations resolve to existing named destinations |
| Missing/clipped glyphs | No replacement/NUL characters or off-page glyph bounds |
| Build log | No actual warnings, errors, missing-character diagnostics or overfull/underfull boxes |
| Renderer | No rendering warnings or errors |
| Dense mathematics | Cases, matrix parentheses, fractions, products/sums, scripts, equation numbers and blue references intact on detailed pages |
| First and last pages | Title, author affiliations, abstract, footnotes, final proof and reference entry fit cleanly |

The 19 private-use text-extraction characters on pages 9 and 11 are component glyphs of the large case braces and matrix parentheses. Their complete delimiters were visually checked at 160 dpi. All annotation names fit inside the current text area; the annotation macro also permits line breaks within long qualified names. The furthest annotation glyph is at x = 511.21 points on the 612-point-wide page.

No unresolved QA issues were found. This review covers rendering and export, and does not establish mathematical correctness or completion of the Lean formalization. External URI availability was not checked. No TeX, Lean, frontend, hosting or Desktop-original changes were made by the PDF QA agent.

Evidence is saved in `paper-build/qa/annotated`: all 27 overview images, 17 detail images, five contact sheets, both text extractions, per-page text, metadata/font/link/bounds checks, render logs and `qa-manifest.json`.
