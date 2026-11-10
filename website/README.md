# GOE edge statistics for products of real Ginibre matrices

This private reader presents the manuscript by Dang-Zheng Liu and Guangyi Zou,
with its PDF, TeX, figures, and links to related Lean declarations.

The historical Lean proof establishes the trace comparison with real Wishart.
The newest manuscript uses a different reconstruction proof based on a
two-state edge kernel. Lean links distinguish exact statements and supporting
results. The joint limit of the largest singular values and the Tracy–Widom
consequence are manuscript results with no closed Lean theorem in this project.
The verification panel identifies which targets the historical build checked.

## Preview

From this directory, run:

```powershell
python -m http.server 8766 --bind 127.0.0.1 --directory dist
```

Open http://127.0.0.1:8766/. KaTeX and the figures are served locally.

## Regenerate

With this directory inside the Lean project as `website`:

```powershell
python scripts/build_proof_data.py --project .. --output dist
python scripts/publish_prior_main_verification.py --project .. --output dist
python scripts/annotate_manuscript.py --source scripts/manuscript-baseline.tex --lean-root .. --output scripts/annotated-product-RMT.tex
python scripts/annotate_navigation.py --source scripts/annotated-product-RMT.tex --original scripts/manuscript-baseline.tex
python scripts/generate_paper.py --source scripts/annotated-product-RMT.tex --lean-root ..
python scripts/package_manuscript.py --source scripts/annotated-product-RMT.tex
python scripts/validate_math.py
```

The prior-certificate command is for revisions without a fresh full build.
It verifies the historical logs and the hashes of the original main theorem's
dependency closure before publishing the prior record.

The TeX contains its own TikZ figure sources. Put the current compiled PDF in
`dist/downloads/ginibre-products.pdf` and the matching rendered images in
`dist/figures/` before packaging. Publication uses the existing project ID in
`.openai/hosting.json` and owner-only access.
