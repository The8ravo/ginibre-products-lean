# General multiplier-convolution implementation

Final source freeze: 2026-10-17. All four targeted module checks passed with exit code zero and no Lean diagnostics. The coordinating root owns the subsequent fresh whole-project check and strict assembled axiom audit; those results are not claimed here.

## Changes

- Added `GinibreProducts/Estimates/FiniteFussMultiplier.lean`. `FiniteFussMultiplier K ι` represents arbitrary finite nonnegative combinations of the actual shifted independent Fuss powers, with an arbitrary universe-polymorphic finite index type. `Bounded c0 s0` permits arbitrary fixed real `c0` and natural `s0`. The exact coefficient sum is the finite critical evaluation. The module proves coefficient positivity, summability, positive mass iff nonzero series, and the uniform product envelope with constant `(4^s0 * fussPowerBoundConstant c0)^2`. Normalized mass-one and product-bound APIs include wrappers taking the manuscript's nonzero-series assumption.
- Added `GinibreProducts/Limits/FiniteMultiplierConvolution.lean`. This proves the singular coefficient bound and quantitative exact-mass relative error from the general represented multiplier, then their normalized forms. `normalized_singular_raw_relative_error` uses `bCoefficientLeading K (x+y)`, which is exactly the manuscript's prefactor times `(x+y)^(-3/2)`. `normalized_singular_convolution_uniform` chooses its integer threshold before the factor count, finite index type, multiplier, weights, and coefficient indices. Only `c0,s0` and the requested tolerance determine that threshold. The positive-mass premise is derived internally from `series ≠ 0`.
- Added `GinibreProducts/Decorations/LiteralFiniteMultiplier.lean`. The genuine literal multiplier is represented by its original double finite expansion, retaining both actual end records and one retained corner per side. Exact series and critical-mass identities and the derived bounds `(c0,s0)=(8,4)` connect that representation to the new general theorem.
- Changed the proofs in `GinibreProducts/Limits/LiteralSingularEdge.lean` to use that representation and the new general prefactor-bound and relative-error theorems. The existing constant, nonnegativity statement, boundary-bound statement, and relative-error statement retain their original types. The zero-mass case remains covered by the unnormalized results. No other existing Lean source was edited by this implementation subtask.

The general theorem is not restricted to `(8,4)`; those constants appear only in the actual decorated-edge specialization. Internal coefficient-algebra and cutoff-modulus helpers were made private where they are not cross-module interfaces. The original proof content and the useful general APIs were retained.

## Targeted evidence

| Final module | Final successful check log |
|---|---|
| `Estimates/FiniteFussMultiplier.lean` | `FiniteFussMultiplier-05.log` |
| `Limits/FiniteMultiplierConvolution.lean` | `FiniteMultiplierConvolution-02.log` |
| `Decorations/LiteralFiniteMultiplier.lean` | `literal-finite-multiplier-check-1.log` |
| `Limits/LiteralSingularEdge.lean` | `LiteralSingularEdge-03.log` |

The generic algebra helper's separate `FiniteFussMultiplier-audit.log` checks arbitrary parameter and universe quantifiers and reports only `propext`, `Classical.choice`, and `Quot.sound` for the selected key declarations, without `sorryAx`. The coordinating root's strict axiom audit remains the assembled check. The four final source files contain no `sorry` or `axiom` tokens.

`finite-multiplier-frozen-sources.json` records the final SHA-256 hashes and confirms that the saved review copies match the installed sources. `LiteralSingularEdge.before.lean` preserves the original edited file. A direct comparison of the three original theorem declaration types against that backup found all unchanged, after whitespace normalization. No main-theorem declaration was edited.

The independent read-only semantic audit is recorded separately in `new-convolution-contract-audit.md`; it checks the arbitrary multiplier contract, threshold order, exact raw leading term, zero coefficient axis, literal finite expansion, actual proof routing, and unchanged old interfaces. Source hashes in that report identify its reviewed version.
