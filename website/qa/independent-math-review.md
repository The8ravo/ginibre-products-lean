# Independent mathematical review of the notation revision

Baseline: `notation-audit/prior-plain.tex`, SHA-256 `2c96875f1c552ea771eaeb8c816ab27465fa856f18eac0dac2a61f522ec52ca9`.

Reviewed final source: `final-plain.tex`, SHA-256 `11fe5c7b2b15e141118deffca9fb2f9ee6ad5b88ddf6eb0c68b9e170b39aee1f`. This includes the five-alias revision, the four additional notation cuts, the corrected Figure 8 example, and the decorated-edge-first Section 4. The final compact chain-figure caption was checked after the Section 4 freeze; it preserves the three block words, exponent 10, two independent corners, endpoint-turn ownership and separate loop half-edges.

## Finding

No unresolved mathematical objection was found in the checked alias substitutions, the four additional notation cuts, the corrected chain example, or the new organization of Section 4. The main theorem is unchanged. The model and normalizations match after expanding `P_N P_N^T` into the same ordered product defining `Q_N`. All 131 prior labels remain; the new source has 137 labels without duplication, and all nine selected aliases are absent. This is a scoped revision audit. It does not certify the whole article's proof closure, external inputs, Lean compilation, website publication, or full-document layout.

## Two prior presentation problems with mathematical consequences

1. **Exact coefficients versus their asymptotic.** The prior roadmap said the leading term's coefficients depend on the sum of the two side lengths. That is true for the scalar divided difference, subject to its support condition, but need not be true after multiplication by the finite endpoint factor. There is a concrete counterexample: for `K=2,a=b=2`, the singular term is `uv^2 (f-g)(f+g)^2/(u-v)`. Its coefficients at `(x,y)=(1,4)` and `(2,3)` are 73 and 74, respectively, despite equal sum 5. The revised wording limits sum-only dependence to the coefficient bound and leading asymptotic. No formal coefficient lemma is weakened or changed.

2. **The middle `121` excursion.** Three retained blocks `01210` have exponent 11 and do not themselves identify either of the retained peak edges. To illustrate the author's requested paired `121` excursion, the corrected middle retained block is `010`; its color-1 upper-turn corner is restored by one hanging edge from 1 to 2, traversed out and back. The retained chain is now `01210101210`. The displayed corner contributions are `3+1+2+1+3=10` per side and there are three upper turns, so its weight is `(uv)^3(fg)^10`. The inset shows just one of the two independent corners at the middle degree-two vertex, with factor `zF_2(z)^2`. Its caption explicitly retains the independent restoration on the other side. This fixes the explanatory mismatch without identifying retained chain edges.

Two further wording ambiguities were flagged and are resolved in the final source: the roadmap now says that the branch weight depends on the root color and how the boundary passes through the corner, rather than suggesting a different tree series for each root color; and Figure 2 explicitly places the repeated matrix entry after the indicated index identifications, rather than suggesting a covariance identity for unrestricted indices.

## Decorated-edge-first Section 4

The first proposition now concerns the already defined full edge series `G_delta_e`, rather than presenting the raw chain-matrix coefficient lemma as the section's main conclusion. It states a nonnegative singular/regular split, the singular coefficient bound and asymptotic normalized by the two finite end-chain critical values, and a regular product bound normalized by the finite regular critical value. A direct chain has zero singular part and the entire finite direct-chain series as its regular part.

The displayed singular normalization is exactly the old endpoint factor after substituting `a=K-i_x`, `b=K-i_y`; the factor `(K-i_x)(K-i_y) tau_K^(-i_x-i_y)/(K+1)^2` and the scalar square-root prefactor are unchanged. The proof keeps the raw matrix coefficient lemma after the explicit kernel and positive split and then multiplies by the end factors. Together the ends have powers at most `4K` and monomial shifts at most two per variable; adding the raw finite multiplier gives powers at most `6K` and shifts at most three. Appendix A therefore supplies coefficient bounds and summable tails with one absolute constant, uniform in all `K` and edge decorations. This proves the singular extension by the same normalized convolution argument.

For a direct chain, at most one lower turn gives at most two upper turns and four monotone runs. The proof uses the sufficient bound `d<=7K`: at most `4K` monotone vertices and three turns, each exposing at most `K` corners. Its shifts satisfy `t<=2`. Applying Appendix A separately in the two variables proves its product bound, including the single-edge case.

The proposition does not divide a block-containing full `G_delta_e` by its critical value, which can diverge. It also does not assert that the whole edge series is uniformly asymptotic to its singular part. This distinction is essential: the ratio of regular to singular critical amplitudes can grow with `K` for some allowed end data. The independent regular bound is retained for the later sum over decorations and graphs. Retained-vertex corner factors and original marks remain excluded from `G_delta_e` and are added in the whole-graph product as before.

This is a newly packaged proposition with an explicit composed proof from the existing reconstruction identity, raw chain estimates and uniform tree-series bounds. It does not change the main theorem or claim a new standalone exported Lean declaration.

## Exact substitutions and preserved conditions

The five removed aliases were names for expressions, not additional assumptions or estimates:

- The scalar divided difference is written directly as `v(uF_K(u)^K-vF_K(v)^K)/(u-v)`. The `v` prefactor remains. Its coefficient is zero for `y=0`, and is `b_{K,x+y}` for `x>=0,y>=1`. Positivity follows from the nonnegative coefficients of `zF_K(z)^K`.
- The finite factor is `uvfg Theta_{a-1}(f,g) Theta_{b-1}(f,g)`. Since `{a,b}={min(a,b),max(a,b)}`, this is the same factor as before. Its critical mass is still `rho_K^2 ab tau_K^(a+b)`; therefore the normalized `t_{ij}` still sum to one.
- The endpoint factor is written directly as `rho_K a tau_K^a`. For terminal lower colors `i_x,i_y`, the product becomes `(K-i_x)(K-i_y) tau_K^(-i_x-i_y)/(K+1)^2`, using `rho_K tau_K^K=1/(K+1)`. All such factors are positive because the terminal lower colors are at most `K-1`; no new zero division appears in normalization.
- The regular critical mass remains `rho_K^2 min(a,b) tau_K^(a+b-1)`. Its pointwise bound by `1/(K+1)` is retained. The unused row, column and total-sum statements can be deleted together with their alias; they have no downstream consumer.
- The scalar asymptotic prefactor is `sqrt(K)/(sqrt(2 pi)(K+1)^(3/2))`. Its `E`-th power combines with `a_N^(E/2)` as `(K a_N/(2 pi(K+1)^3))^(E/2)`. The trivalent cancellation identity is unchanged. Replacing a bound `C/(K+1)` by a bound with this explicit prefactor preserves absolute constants, since the ratio is bounded above and below for `K>=1`.

The new minus and plus color sums follow directly from the same critical relation. Their prefactors are `tau_K^(2c)/(K+1)` and `1/(K+1)^3`, respectively; their values remain `c tau_K^c` and `(K-c) tau_K^(-c-1)/K`. There is no missing factor of `K`, `K+1`, or `rho_K`.

The ranges `K>=1`, `1<=a,b<=K`, `x,y>=0`, the limit `min(x,y)->infinity`, uniformity in `K,a,b`, and the stated fixed-graph degree dependence are retained. The positive split, independent corner choices, assigned endpoint corners and marked-point factors are unchanged.

The four additional cuts also preserve their objects:

- Writing `Q_N=X_1...X_K X_K^T...X_1^T` eliminates `P_N` by the transpose reversal identity; it keeps the same real Gaussian model, scale and product order.
- Removing the name of the tree class retains its periodic colored contour, root corner, plane order, isomorphism convention, grading and trivial-tree term. It does not replace the trees by arbitrary plane trees.
- Replacing the diagonal-entry alias by the scalar product `prod B_{i_(j-1),i_j} prod (F_K(u)F_K(v))^(i_j+1)` assigns exactly one factor to every joining lower turn and none to either exterior corner. The scalar factors commute, so this is the same matrix-entry expansion.
- Referring directly to the `2p` signed labels removes only a set name. The domain of perfect matchings and the relabeling argument are unchanged.

## Independent finite evidence

`notation-audit/check_notation_math.py` and `notation-audit/notation-checks.json` record 1,496 exact endpoint-product substitutions, 304 exact plus/minus color sums, 968 divided-difference coefficients including the `y=0` boundary, and 16 trivalent scalar-prefactor checks. They also verify the 73-versus-74 example and the corrected chain's three upper turns and ten exposed corners. All pass. These finite checks supplement the algebraic identities above; they are not a proof of an unbounded uniform asymptotic.

The prior illustrated-revision checks remain evidence for unchanged figure examples and kernels: 504 contour/root-position cases, 204 exact rational matrix entries, 660 end-chain cases, 540 block-interior cases, the polygon quotient, and the three planar reduced face counts. The older three-block exponent-11 example in that historical receipt is replaced by the exponent-10 example just checked here.
