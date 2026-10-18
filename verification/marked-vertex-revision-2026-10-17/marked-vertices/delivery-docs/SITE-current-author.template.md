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

