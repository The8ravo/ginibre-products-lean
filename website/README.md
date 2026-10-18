# Ginibre products: the paper and its Lean formalization

This website presents the original manuscript *High trace moments of real
Ginibre products* by Dang-Zheng Liu and Guangyi Zou. Its paper reader follows
the academic layout of the Axiom prime-gaps paper site, with an original
Ginibre identity and the complete manuscript rather than a summary.

The site includes the PDF, annotated manuscript source, cross-references,
reviewed exact Lean references covering every numbered statement, clickable
symbol occurrences, a searchable notation key, reviewed equation
correspondences, a searchable source explorer, actual module imports,
and a verification record tied to the exact published Lean sources.
The two main proofs are `GinibreProducts.mainTheorem` and
`GinibreProducts.mainSupremum`.

## Preview locally

There is no package installation or JavaScript build step. From this
`website` directory, serve the supplied `dist` folder:

```powershell
python -m http.server 8766 --bind 127.0.0.1 --directory dist
```

Open `http://127.0.0.1:8766/`. An HTTP server is needed for the source and
content files loaded by the reader. All fonts, formulas, scripts, and
downloads are supplied locally; there is no analytics service or external
runtime asset request.

## Regenerate from the Lean repository

With this directory saved as `website` inside the Lean project, run:

```powershell
python scripts/build_proof_data.py --project .. --output dist
python scripts/annotate_manuscript.py --source scripts/manuscript-baseline.tex --lean-root .. --output scripts/annotated-product-RMT.tex
python scripts/annotate_navigation.py --source scripts/annotated-product-RMT.tex --original scripts/manuscript-baseline.tex
python scripts/generate_paper.py --source scripts/annotated-product-RMT.tex --lean-root ..
python scripts/package_manuscript.py --source scripts/annotated-product-RMT.tex
python scripts/test_generate_paper.py
python scripts/validate_math.py
python scripts/test_proof_data.py
python scripts/audit_statement_coverage.py
python scripts/audit_navigation_coverage.py
python scripts/test_navigation_links.py
node frontend-tests/test-render.cjs
node frontend-tests/test-navigation.cjs
```

The content generator preserves the original numbering and reports unknown
constructs, missing labels, and unresolved references. The math validator
checks every formula with the bundled KaTeX library. See `scripts/README.md`
for its schema and command options.

The current manuscript retains marked bivalent vertices in the reduced ribbon
graph `Γ`, including them in its vertex and edge counts. Figures 2, 5 and 6
have been updated. For the chain estimates, fully contracting those vertices
gives an auxiliary graph `S`; an exact regrouping of the original Wick
gluings connects its counts to the marked `Γ` counts. The Lean proof now
constructs both reductions, proves independence of the reduction choices,
and uses this regrouping in the positive-defect argument. The main theorem's
statement is unchanged. The general finite-multiplier convolution proof from
the previous revision remains in use.

The PDF has 33 pages and is compiled from the same approved baseline as the
online manuscript. The annotated TeX adds reversible Lean navigation to that
text. `qa/manuscript-revision.json` identifies the baseline;
`qa/marked-vertex-revision.json` records the current mathematical and proof
checks. The source audit checks declaration names, signatures, current lines
and file hashes. The reader distinguishes definitions, specifications, direct
proofs and composed results. `qa/annotation-preservation.json`,
`qa/statement-coverage.json`, `qa/navigation-preservation.json` and
`qa/navigation-coverage.json` bind the displayed statements and navigation to
the current source. `qa/pdf-qa.json` records the PDF, source and figure hashes,
compilation and visual checks. The source bundle includes its TikZ fallback;
keep `figures/source/embedded-figures.tex` beside the manuscript.

The manuscript uses `\Gamma` for the reduced ribbon graph and `\Upsilon`
for the original ribbon graph; the figures and PDF agree.

Click an underlined symbol to read its formal correspondence and open the
exact Lean definition. Each mapped display has a compact **Lean** control;
the note distinguishes definitions, identities, and composed results. The
**Notation key** searches both symbols and equations. PDF/TeX annotations
use stable `#symbol-ID`, `#equation-LABEL`, and `#lean/decl/QUALIFIED_NAME`
routes into this same private reader. Generic variables are not all assigned
an unrelated definition, and an unsupported quantitative rate is not
presented as proved by a qualitative limit.

`build_proof_data.py` derives the actual local import closure and copies its
source files with SHA-256 hashes and declaration line numbers. A verified
badge requires the successful fresh-build record, both closed main targets,
the permitted axioms, the same complete source closure, all eight checker
input hashes, and matching compiler/audit log hashes. A changed or incomplete
record produces a pending badge and exposes no stale certificate download.

Run the Lean project's `verification/CheckMainClosure.ps1` before regenerating
the final verification data. The website itself does not run Lean, and a
source-navigation link alone is not a proof certificate. “Uses” links are
actual manuscript cross-references. Explorer dependency links are source
module imports.

## Private publication

`.openai/hosting.json` identifies the existing Sites project and its `dist`
static output. The deployed site is restricted to the owner's account by
Sites access controls. The GitHub repository is separately private. Search
engine exclusion is also included in the HTML and `robots.txt`.

Publish through the Sites source workflow: push the exact source commit,
package that same commit, then save and deploy with the owner-private
operation. Keep source credentials in memory only. The hosting configuration
contains no password or token.

The third-party KaTeX license is preserved under `dist/vendor/katex/LICENSE`.
