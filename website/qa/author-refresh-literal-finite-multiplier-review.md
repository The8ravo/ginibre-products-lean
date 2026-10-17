# Literal finite-multiplier bridge

Assigned production module: `GinibreProducts/Decorations/LiteralFiniteMultiplier.lean`. This agent created this module only and did not change any existing Lean file for this part of the author alignment.

The module constructs `LiteralBlockEdgeData.finiteMultiplier` from the actual separated expansion of `multiplierSeries`. Its finite index is

```
Fin (min leftIndex.val rightIndex.val + 1) ×
Fin (max leftIndex.val rightIndex.val + 1).
```

Every weight is one. The two shifts are `sideFiniteShift` of the original side records, and the tree-series exponents are their `sideFiniteExposed` values. The first side is `true`, so it retains `corner0` and the first formal variable; the second retains `corner1` and the second variable. Duplicate monomials are kept with their actual multiplicities by the two-index sum.

The reviewable proof interfaces are:

| Declaration | Exact role |
|---|---|
| `finiteMultiplier_termSeries` | Each abstract shifted-power term equals its original `termSeries`. |
| `finiteMultiplier_series` | The complete finite sum equals the actual `multiplierSeries`. |
| `finiteMultiplier_bounded` | The shifts are at most 4 and both exponents are at most `8(K+1)`, derived from actual side records. |
| `finiteMultiplier_criticalMass` | For `K > 0`, the abstract critical mass equals the exact `multiplierAmplitude`; no positivity or division premise is introduced. |

The bounds therefore have no dependence on the number of summands, the color choices, or the vertex degrees. The mass identity uses the general multiplier's proved total-mass formula and the existing actual literal weighted-mass identity. It does not replace the amplitude by an estimate.

The author-math integration agent rewrote the two existing statements in `Limits/LiteralSingularEdge.lean` to call the general finite-multiplier prefactor bound and relative-error theorem with this representation. The bridge specializes the new general constant at `(c₀,s₀) = (8,4)`, which is definitionally the original `sideFiniteCoefficientConstant²`. The existing literal statement types and constants can therefore be preserved.

The bridge targeted compilation passed on its first check, with compiler exit code 0 and zero warnings or errors. `literal-finite-multiplier-check-1.log` records the check; `literal-finite-multiplier-evidence.json` records the source and object hashes and the exact new declaration list. The actual singular-edge integration check and the final global source-closure verification remain the parent workflow's responsibility.
