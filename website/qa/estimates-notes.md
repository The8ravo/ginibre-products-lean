# Sections 4–5 and analytic appendices

The requested fragments are `section-4.tex`, `section-5.tex`, and `appendices.tex`. They are derived from `baseline-plain.tex`; neither baseline nor the original manuscript or Site has been edited.

## Structural changes

- Section 4 states `chain-coefficient-bounds` first, after defining every symbol in its statement: the critical values, reversed chain indices, divided differences, split kernels, endpoint weights, `w`, and `b_K`. The explicit matrix calculation and positive split follow. The main estimate has a delayed proof, with the new label `chain-coefficient-proof` identifying its location. No kernel formula is being used as an unproved identity: the early formulas define the split series, and `positive-kernel-split` later proves that they add to the chain matrix.
- The complete statement and proof of `uniform-fuss-estimates` move to Appendix A, labeled `uniform-coefficients-appendix`. All its hypotheses, estimates, constants, and coefficient formulas are unchanged.
- Section 5 opens with the trivalent color sum `((K+1)^2/2)^V`. In `decoration-sum-bound`, the exact identity and its proof now precede the general bound. Both proof parts and every display are retained.
- The former graph-integral and trivalent-survival subsections are one subsection, “The fixed-graph limit.” The integral, lattice measure, moving-face Riemann sum, vanishing estimate, weighted decoration error, and exact cancellation remain in their dependency order.
- The complete statement and proof of `side-convolution-bound` move to Appendix B, labeled `face-convolution-appendix`. Its consumers now cite it exactly: `moving-fiber-riemann`, `fixed-diagram-limit`, and `one-pattern-bound`. The first of these had used the same face-convolution estimate implicitly in the baseline.
- The all-graph bound remains the last subsection. Every positive-index appearance of `C_{K,h}(n)` in Section 5, including the finite-index limit and all matching-count estimates, is replaced by the explicit sum of `mathfrak F_{K,S,zeta}(n)` over the marked reduced classes with `|E(S)|-|V(S)|=h`.
- The fragments retain all 47 baseline labels from Sections 4–5 exactly once. Moving the lemmas changes their printed numbers; integration should use labels, not the old printed numbers.

## Proof contract and mathematical checks

| Module | Inputs and exact parameter range | Output and downstream use | Check made |
|---|---|---|---|
| Main chain estimate, `chain-coefficient-bounds` | `K>=1`, `1<=a,b<=K`, integer `x,y>=0`; asymptotic as `min(x,y)->infinity`, uniformly in `K,a,b`; fixed reduced graph for multiplication by finite factors | The original `C/(K+1)` singular bound, `C d_{K,ab}` product bound, and `b_K ell_{K,a} ell_{K,b}(x+y)^(-3/2)` asymptotic | The theorem-first order introduces no circular dependence. Its proof still uses the explicit finite multiplier, the positive split, the scalar coefficient lemma, and the small/large convolution decomposition. The weighted tail and the fixed-graph extension are retained. |
| Scalar coefficients, `uniform-fuss-estimates` | Each fixed `c_0<infinity`; nonnegative integer `nu,m,M`; `nu<=c_0(K+1)`; `K>=1`; the `b` formulas require `m>=1` | Uniform power and tail bounds, exact scalar coefficient, upper bound, and relative `O(m^-1)` asymptotic | The binomial-probability identity and Lagrange coefficient are unchanged. The moved proof still handles `nu=0` separately. |
| Decoration sum, `decoration-sum-bound` | Connected reduced ribbon graph, minimum degree at least three, `h=E-V>0`, prescribed labeled oriented faces and marked sides; all `J` and all `m` in the face-count lattice | General coefficient bound with `C_s^E(K+1)^h`; exact trivalent weight | The local minus/plus endpoint sums and four corner weights give `1+3c(K-c)/K`, and summing `c=0,...,K` gives `(K+1)^2/2`. Loop half-edges remain separate. The general power count is still `V-d+sum_v(a_v-b_v)-(E-d)<=E-V`. The absolute per-side exponent bound `8(K+1)` is retained, so the all-graph constant does not acquire vertex-degree dependence. |
| Face convolution, `side-convolution-bound` | Nonnegative integer `n,ell_1,ell_2`; `c=ell_1/4`, including `c=0` | Original estimate with `C^(ell_1+ell_2) sqrt(c+1) [e(1+n/(c+1))]^c` | The cases `c=0`, `0<c<1`, and `c>=1` remain separate. The proof uses this estimate only in its stated range. |
| Moving side-length sum, `moving-fiber-riemann` | Fixed marked reduced graph; `K=o(N)`; locally uniform face totals in `(0,infinity)^s` | Finite continuous graph integral and the `a_N^(E/2)` lattice scaling | Free coordinates, marked factors, and edge factors give `2E-s+s-3E/2=E/2`. The omitted face coordinate has lattice covolume one. The boundary bound retains exponent `1/4` and the one-side-face exception. The moved convolution lemma supplies the cited face bound with the remaining total of order `a_N`. |
| Fixed graph, `fixed-diagram-limit` | Same fixed-graph and compact-total regime; `h>0` | Only trivalent `J=empty` survives; limiting factor `(8 pi^(3/2))^-h` | `3h-E>=0` and the power `a_N^(-(3h-E+|J|)/2)` are unchanged. Uniform errors are factored by `a_N^(E/2)b_K^E W_delta` before summing colors. Direct substitution gives `b_K^3 ((K+1)^2/2)^2 alpha_K^(3/2)=1/(8 pi^(3/2))`. |
| All graphs, `all-graph-bound` | `K=o(N)`; `U` has compact closure in `(0,infinity)^s`; `n/a_N in U`; separate ranges `1<=h<=6p` and `h>6p` | The original summable moderate-index bound, vanishing large-index tail, and double-limit tail | The map count, `h+1<=E<=3h`, sum over all `J`, and maximizing argument are retained. The matching proof bounds the actual sum of fibres with index `h`; dropping terminal matching and connectedness enlarges the sum. The factorial majorant, `M_{6p+1}<=(C_U p^-2)^p`, and consecutive ratio `O_U(p^-1/2)` remain unchanged. |

This is a scoped proof-contract and algebra check of the reorganization. It assumes the baseline reconstruction bijection and marking convention from Sections 2–3. It is not an independent certification of the entire manuscript or of the cited external source.

## Original issues and limits of this check

1. **Presentation problem, minor:** the baseline moving-face proof used its face convolution bound without naming `side-convolution-bound`. The revised text makes this dependency explicit. No stronger convolution statement is asserted.
2. **Presentation problem, minor:** the original global `C_{K,h}` notation obscured the different types of objects at `h>0` and `h=-1,0`. Section 5 now contains only actual marked reduced-fibre sums. The exceptional states must retain separate definitions in the root integration; they must not be represented by minimum-degree-three reduced graphs.
3. No new mathematical obstruction was found in the checked Section 4–5 dependency chain. No missing baseline argument has been silently supplied, and no assumption, normalization, constant, exponent, or theorem strength has been changed. The original local proof strategy, including its tail and weighted-error arguments, is preserved. The whole-manuscript reconstruction and external-input audits remain separate work.

## Section 6 interface for root integration

Root will keep `C_{K,-1}` and `C_{K,0}` as locally defined exceptional-only notation at the start of Section 6. No replacements of these eleven exceptional occurrences are required. Their definitions must identify the actual original connected Wick gluings: trees for `h=-1`, and gluings whose pruned graph is a cycle for `h=0`. The table of possible `(s,chi,h)` values remains unchanged. This local convention is separate from the positive-index reduced-fibre sums in Section 5.

The comparison proof should describe `fixed-genus-limit-equation` as the finite sum of actual marked fibres of each fixed positive index. Its finite positive part is `1<=h<H`; the separately compared exceptional terms from `one-face-tree-limit`, `one-face-cycle-limit`, and `two-faces-asymptotic` then complete the connected expansion. `all-graph-tail` applies to the positive-index fibre sums only. The existing continuity and moment–cumulant steps do not change.

Root also plans to replace “rooted plane tree” by “Fuss–Catalan tree” in the exceptional tree argument, after defining that class precisely in Section 3. This terminology must preserve the contour-color and marked-corner bijection used by `one-face-tree-exact`; it makes no change to the tree count or its normalization.

## Source and build checks

- A source scan found all 47 original Section 4–5 labels exactly once, no unresolved references in a derived full-source wrapper, balanced LaTeX environments, and no `C_{K,h}` in the revised fragments.
- Every baseline display from Sections 4–5 is retained in the fragments or appendices. The only changed display contents are the seven authorized replacements of `C_{K,h}` by fibre sums and punctuation in the moved definition of `psi_K`. The added normalization display repeats existing definitions consistently.
- The derived wrapper `estimates-check.tex`, using baseline Sections 1–3 and 6, compiled successfully with the desktop LaTeX compiler. This verifies the source and references at this stage. Final integrated pagination, annotations, figures, and rendered-page inspection belong to the root integration; no visual-layout or full-proof-closure claim is made here.
