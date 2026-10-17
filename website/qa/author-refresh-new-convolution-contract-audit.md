# New finite-multiplier convolution: independent contract audit

Status: **source contract audit complete; no substantive mismatch found** with the author’s Lemma 4.4. The final sources were rechecked after the implementation author’s source-freeze notice and the last proof-script cleanup. This reviewer did not run Lean, edit project sources, or edit the website. Compilation evidence remains separate from this independent source audit.

## Scope and target

The target is `author-input.tex`, lines 1668–1736, label `chain-multiplier-convolution`, SHA-256 `77F3660F80577E1177095FA8FB7CBD0E915D4FFDF70C6EE650B96E751884F794`. The requested comparison covers:

- `GinibreProducts/Estimates/FiniteFussMultiplier.lean`;
- `GinibreProducts/Limits/FiniteMultiplierConvolution.lean`;
- `GinibreProducts/Decorations/LiteralFiniteMultiplier.lean`;
- `GinibreProducts/Limits/LiteralSingularEdge.lean`.

Relevant coefficient, critical-mass, convolution, literal-side, direct-edge, and downstream graph interfaces were also read. This is a scoped mathematical and source-contract audit, not an independent formal build certificate or a full-manuscript audit.

## Contract ledger

| Author requirement | Lean evidence | Verdict |
|---|---|---|
| Every integer `K ≥ 1` | Public estimates assume `hK : 0 < K`, equivalent for natural `K` | Matches |
| Arbitrary finite nonnegative linear combination of `u^alpha v^beta F_K(u)^mu F_K(v)^nu` | `FiniteFussMultiplier K ι` has an arbitrary `[Fintype ι]`, real `weight`, natural exponents, and only `weight_nonneg`; `series_eq_monomials` identifies its actual formal sum | Matches |
| Coefficients and number of terms may depend on `K` | The uniform theorem quantifies `K`, then `ι`, then `d`; no bound on `Fintype.card ι` or on the weights is required | Matches |
| Fixed arbitrary `c0,s0` | `Bounded c0 s0` states both shift bounds and both real exponent bounds `≤ c0 * (K+1)`; the constant is `((4^s0) * fussPowerBoundConstant c0)^2` | Matches |
| Nonzero series has positive critical value | `criticalMass_pos_of_series_ne_zero`, and the stronger equivalence `criticalMass_pos_iff_series_ne_zero` | Matches |
| True normalized coefficients, nonnegative and summing to one | `total_mass` identifies the convergent actual weighted coefficient sum with the finite critical evaluation; `normalized_summable`, `normalized_nonneg`, and `normalized_total_mass_of_series_ne_zero` give the stated probability array | Matches |
| Product envelope independent of coefficients and term count | `coefficient_bound`, followed by `normalized_bound_of_series_ne_zero`; the only constant is `finiteFussMultiplierConstant c0 s0` | Matches |
| All-index normalized convolution upper bound | `normalized_singular_coefficient_bound` uses `d.series * bivariateFussPsi K`, divides by `d.criticalMass`, and bounds every `x,y : ℕ` by a constant times `(K+1)⁻¹ sideWeight(x+y)` | Matches |
| Relative asymptotic uniform in `K` and the whole multiplier | `normalized_singular_raw_relative_error` gives an explicit common error; `normalized_singular_convolution_uniform` chooses `T` before `K,ι,d,x,y` | Matches |
| Raw leading scale `(p+q)^(-3/2)` | The uniform theorem divides by `bCoefficientLeading K (x+y)`; `bCoefficientLeading_eq_prefactor` identifies this exactly with the author’s prefactor times `(x+y)^(-3/2)` | Matches |
| Actual literal application | `finiteMultiplier_series`, `finiteMultiplier_bounded`, and `finiteMultiplier_criticalMass` are applied directly by both existing edge theorems | Matches |
| Zero axes, zero mass, and direct exceptions | Checked below | Matches within the scoped interfaces |

The statements permit arbitrary real `c0`, which includes and slightly strengthens the author’s nonnegative range. A negative `c0` admits no nonzero bounded multiplier for positive `K`; this introduces no extra hypothesis in the requested range.

## Normalization and uniformity checks

For each summand, the implemented critical mass is

`weight i * rho K^(alpha i + beta i) * tau K^(mu i + nu i)`.

It is positive whenever the weight is positive. A nonzero represented series forces some positive weight, since nonnegative weights with none positive are all zero. Summability is proved for each shifted Fuss power and for the finite bivariate sum before `total_mass` identifies the actual coefficient sum. Thus the division is by the genuine `A(rho_K,rho_K)`, rather than an unrelated amplitude or a supplied certificate. The normalized envelope and total mass have public versions assuming exactly `series ≠ 0`.

The convolution error has the form

`D(L,M) = (44 + 6 M)/L + 25932 C(c0,s0) (M+1)^(-1/2)`.

The source first proves the corresponding mass-weighted error without dividing by the multiplier mass. Normalization then cancels that mass. The raw leading-term conversion adds only `3/(x+y)`. Choosing `L = 2(M+1)^2` and `T = L+M` bounds the full relative error by

`28/(M+1) + 25932 C(c0,s0) (M+1)^(-1/2)`,

which tends to zero before any `K`, index type, weights, or terms are selected. Consequently the cutoff depends only on `c0,s0,epsilon`. No fixed-decoration limit, lower amplitude bound, restriction on `x/y`, or relation between the coefficient indices and `K` is substituted for the author’s uniform statement.

The exact leading-term identity is

`bCoefficientLeading K n = sqrt(K)/(sqrt(2*pi)*(K+1)^(3/2)) * n^(-3/2)`

for positive `K,n`. `sideWeight n` is `(n+1)^(-3/2)`. The explicit raw error is therefore essential, and is present.

## Boundary and application checks

`bivariateFussPsi` is the genuine formal series `v` times the divided difference of `z F_K(z)^K`. Its coefficient is zero when the second index is zero and otherwise equals `b_{K,x+y}`. Hence the finite rectangular convolution in Lean agrees with the author’s sum over `r≤p,s≤q-1`: the apparent extra `s=q` terms vanish. The upper bounds cover `p=0`, `q=0`, and `(0,0)`. The asymptotic cutoff is positive, so the raw leading-term denominator is used only for positive total degree.

The unnormalized error and majorant allow a zero multiplier mass. Normalized results require `series ≠ 0` and derive positivity before division. Empty index types and all-zero weights therefore do not become falsely normalized probability arrays.

The literal bridge uses the actual double finite index set

`Fin(min(leftIndex,rightIndex)+1) × Fin(max(leftIndex,rightIndex)+1)`

with weights one. Its exponents are the shifts and exposed-corner counts of the original side records. The exact formal identity is obtained from the existing finite separated expansion, rather than from a coefficient bound. The existing side lemmas establish `Bounded 8 4`, independently of vertex degree. The mass identity is with the original `multiplierAmplitude`, including both end records and one assigned retained corner per side.

Both `literal_singular_edge_coefficient_bound` and `literal_singular_edge_coefficient_error` now invoke the generic finite-multiplier results, rewrite with these exact series/mass identities, and keep their former statement types and constants. In the specialization, `finiteFussMultiplierConstant 8 4` is definitionally `sideFiniteCoefficientConstant^2`.

The bridge represents the whole-graph edge factor with the assigned retained corners. The author’s preceding `G_delta_e` omits those corners. This distinction is preserved: the generic lemma covers either bounded multiplier; the new concrete bridge is the actual whole-graph factor. It does not redefine the author’s corner-free `G_delta_e`.

Direct words remain in the regular branch: `graphLiteralFullEdgeSeries` selects `LiteralDirectEdgeData.series` on the direct case and its exact split assigns singular contribution zero. The direct coefficient product bound, critical-mass identity, and finite-word conventions are unchanged. No singular asymptotic is applied to a direct word or a zero singular contribution.

## Existing conclusions and review limits

The two old edge theorem signatures were compared directly with the bundled pre-change source copy in `website/dist/sources`. Their statements and constants are unchanged; their proofs now go through the new bridge. `LiteralEdgeCoefficient`, `SideFiniteFactors`, `DirectSideFactors`, `LiteralSingularGraph`, `LiteralTrivalentGraph`, and `LiteralFullSeries` are byte-identical to that comparison copy at review time. This preserves the direct branch and the existing graph-level use of the edge theorems.

The principal target modules `Main/Theorem.lean`, `Main/TargetEquivalence.lean`, `Main/TraceTransfer.lean`, and `Main/FullTraceTransfer.lean` are also byte-identical to that copy. Two other `Main` helper modules differ through separate removal of auxiliary conditional-profile/finite-expansion APIs; their diffs contain no replacement or weakening of the final main target. No claim is made here about deletion policy outside the convolution task.

The actual application path is present: `LiteralTrivalentGraph.lean` invokes `literalSingularGraphSideSum_error`, whose proof invokes the two routed edge theorems. A read-only traversal of the local imports from `GinibreProducts.Main.Theorem` found all four scoped modules in its 531-module project import closure. This is structural dependency evidence, not a new build claim.

No `sorry`, `admit`, or new `axiom` occurs in the four scoped files in the reviewed source. This static observation is separate from successful Lean elaboration. The last source changes removed a redundant `ring` after `dsimp`, then reduced the final routed-bound step to `exact h` because the constants agree by definition. A fresh normalized-text comparison after that last simplification confirms that all three pre-existing theorem signatures in `LiteralSingularEdge.lean` are unchanged.

## Final source binding

The final recheck is bound to these SHA-256 hashes:

| File | SHA-256 |
|---|---|
| `Estimates/FiniteFussMultiplier.lean` | `4A01A40A173B7239CC8A72677E31835FC90E12807E05AE0F0F75C35B648E0C55` |
| `Limits/FiniteMultiplierConvolution.lean` | `3DFE7AF4DEFBA2631EA071A56E9CFEE0F351E6A651983B262689CF9722DB4CE1` |
| `Decorations/LiteralFiniteMultiplier.lean` | `B345A87F185149DD8D59B31DDCAB4C6C53B21EE9981C4AB8E57EE00022E47578` |
| `Limits/LiteralSingularEdge.lean` | `1F20B4F9D753F5CA19792DEE589187B3E21A4072DF1CE9CCFE8D2DD42735791D` |

## Findings

No substantive mathematical/formal contract mismatch has been identified in the scoped source. No scoped mathematical or interface repair remains requested. The final pass rechecked the generic representation, nonzero-to-positive-mass bridge, normalized sum and envelope, all-index convolution bound, common relative error, raw leading term, uniform quantifier order, literal application, and boundary/direct cases. Compilation and whole-project certification belong to the implementation authors’ separate evidence.
