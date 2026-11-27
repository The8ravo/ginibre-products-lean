# GOE edge statistics for products of real Ginibre matrices

This private reader presents the manuscript by Dang-Zheng Liu and Guangyi Zou
with its PDF, TeX, figures, and links to Lean declarations.

Lean proves Theorem 1.1, including both uniform moment bounds. The verification
panel identifies the source commit from the last warning-free incremental build.
Theorem 1.2 and its Tracy–Widom
consequence are manuscript results. The Lean links distinguish exact
statements from supporting results.

## Preview

From this directory, run:

```powershell
python -m http.server 8766 --bind 127.0.0.1 --directory dist
```

Open http://127.0.0.1:8766/. KaTeX and the figures are served locally.

## Regenerate

From the Lean project's `website` directory:

```powershell
python scripts/build_proof_data.py --project .. --output dist --repository-commit 50ae21a50eb9b886b4eff32636958606c97450a3
python scripts/annotate_manuscript.py --source scripts/manuscript-baseline.tex --lean-root .. --output scripts/annotated-product-RMT.tex
python scripts/annotate_navigation.py --source scripts/annotated-product-RMT.tex --original scripts/manuscript-baseline.tex
python scripts/generate_paper.py --source scripts/annotated-product-RMT.tex --lean-root ..
python scripts/package_manuscript.py --source scripts/annotated-product-RMT.tex
python scripts/validate_math.py
```

The proof-data generator matches the verification record to the current Lean
source and audit logs. GitHub declaration links use the checked source commit.
The manuscript contains its
TikZ figure sources. Put the PDF compiled from the author baseline in
`dist/downloads/ginibre-products.pdf` and the rendered images in
`dist/figures/` before packaging. Publication uses the existing project ID in
`.openai/hosting.json` and owner-only access.
