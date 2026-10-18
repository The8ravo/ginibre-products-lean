## Lean alignment, simplification and statement audit

The current manuscript retains marked bivalent vertices in the reduced graph
`Γ`, including them in its edge and vertex counts. The formal model records
the original face marks as corners, proves that the resulting marked graph
does not depend on pruning or suppression choices, and derives the corrected
degree bounds. Fully contracting its remaining bivalent vertices gives an
auxiliary graph `S` of minimum degree three. The exact fibre equivalence in
`Ribbon/MarkedReductionPushforward.lean` regroups the `Γ` counts by `S` while
preserving the original Wick gluings and their weights.

`Main/ActualPositiveCounts.lean` now uses this regrouping. The chain and
fixed-graph estimates apply to the grouped counts; they are not asserted for
each individual `Γ` fibre. The two original main theorem types and the
manuscript's main statement are unchanged. The fresh certificate recompiles
all 546 modules without warnings or checkpoint reuse. The marked-vertex
definitions and bridges also have a dedicated 48-target axiom audit.

The general finite-multiplier convolution proof remains in the actual
decorated-edge calculation: `Estimates/FiniteFussMultiplier.lean` proves its
finite series, critical mass and product envelope;
`Limits/FiniteMultiplierConvolution.lean` proves its uniform bound and leading
asymptotic; `Decorations/LiteralFiniteMultiplier.lean` identifies the literal
multiplier used by `Limits/LiteralSingularEdge.lean`. The earlier cleanup
removed four unused theorem interfaces and one definition (97 lines), in
addition to the preceding 600-line cleanup.

All 36 numbered manuscript statements have reviewed Lean correspondences;
some formulas use composed bridges. The stronger Berry–Esseen rate in the
one-face proof remains outside the literal formal scope; the uniform limit
needed there is proved. Current evidence is in
`website/qa/marked-vertex-revision.json`. Earlier reports retain their own
revision dates and source hashes.

