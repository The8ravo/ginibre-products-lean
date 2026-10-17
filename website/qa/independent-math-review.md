# Independent Section 4 mathematical interface audit

Date: 2026-10-17. Reviewer: independent_chain_audit.

Reviewed candidate: `section4/revised.tex`.

- Whole-file SHA-256: `c9b80707f7607b45204f0e0c86997167be548f76612ec6a89ddc2dd92ce57540`.
- Section 4 UTF-8/LF text SHA-256: `959da4d70c7c0fbeab7799089423ded94696883149f2dd89cef535cf2cc1f914`.
- Baseline: `baseline-plain.tex` in this review directory.
- Integrated final manuscript SHA-256: `2fda48c9ad0a85409071e09146fb014f8037ec65c1c38d034a9554b41f80f47d` (`final-plain.tex`). Its Section 4 is textually identical to the audited candidate's Section 4.

## Result and scope

The revised Section 4 preserves the three matrix-coefficient estimates and the three decorated-edge estimates of the baseline. The matrix estimates have been moved to Proposition 4.1 and expressed in the original lower colors. The complete-edge statements now follow in a lemma. I found no unresolved mathematical defect in this reorganization after the local index typo described below was repaired.

This is a scoped mathematical audit of the reorganized coefficient argument and its immediate Section 3 and Section 5 interfaces, supplemented by the terminology compatibility check below. It is not a full proof audit of the main theorem or a Lean build certification. No LaTeX compilation result is used as mathematical evidence here.

## Dependency and domain check

The dependency order is non-circular:

1. Section 3 defines the block matrix, joining matrix, formal geometric series, edge decorations and the identity `G = L M R` for the block-sequence case.
2. Section 4.1 computes the matrix and proves its coefficientwise positive split.
3. Appendix A supplies the normalized Fuss-series coefficient and tail estimates and the scalar divided-difference coefficient asymptotic.
4. Section 4.2 convolves the finite positive multiplier with that scalar sequence and proves Proposition 4.1.
5. Section 4.3 includes the finite end-chain factors, handles direct chains separately, and proves the complete-edge estimates.
6. The final split and Section 5 use the complete-edge estimates, rather than applying a middle-block estimate to an entire decorated edge.

The bounds retain all nonnegative integer side lengths, including zero. The relative asymptotic retains the necessary condition that both side lengths tend to infinity, uniformly over K and the allowed colors. A direct chain is not assigned an artificial matrix factor: its singular part is zero. Neither the middle block sequence nor the complete edge includes retained-vertex corners; those occur once in the graph product. Terminal lower turns remain assigned to the end chains.

## Recomputed constants

Set `a = K-i`, `b = K-j`, with `0 <= i,j < K`. From `rho_K tau_K^K = 1/(K+1)`:

\[
\rho_K^2ab\tau_K^{a+b}
=\frac{(K-i)(K-j)\tau_K^{-i-j}}{(K+1)^2},
\]

and

\[
\rho_K^2\min(a,b)\tau_K^{a+b-1}
=\frac{\min(K-i,K-j)\tau_K^{-i-j-1}}{(K+1)^2}.
\]

Thus dividing the first mass by `K+1` gives the stated singular upper-bound constant; multiplying it by the scalar asymptotic factor `sqrt(K)/(sqrt(2 pi)(K+1)^(3/2))` gives the stated leading constant. The regular estimate retains its additional `tau_K^(-1)` and product denominator. No factor of rho, tau or K has been lost in the reindexing.

The critical normalization in the complete-edge lemma divides only by the positive finite values of L and R. The regular estimate uses the finite critical value of the regular part. The text does not divide by the generally divergent full-chain or full-edge critical value.

## Uniform convolution check

The singular finite multiplier is `uv f g Theta_(a-1) Theta_(b-1)`. Its critical mass is exactly `rho_K^2 ab tau_K^(a+b)`. Every normalized summand is a product of critical-normalized powers of F with powers at most `2K`, and a fixed shift. Appendix A therefore gives the required product coefficient bound and uniformly summable tails.

The scalar divided difference has coefficient `b_(K,x+y)` when `x >= 0, y >= 1`, and zero when `y = 0`. Its leading asymptotic depends on the sum of the residual lengths. The proof separately controls the part of the finite-factor convolution below half the total and the complement, with the latter bounded by a relative error tending to zero as the smaller side tends to infinity. The proof does not replace exact singular coefficients by a function only of the total side length.

The two end chains together have shifts at most two and F powers at most `4K` per side. After inclusion in the singular finite multiplier these become shifts at most three and powers at most `6K`. These fixed multiples remain within Appendix A's uniform range. Hence the same normalized convolution proof yields the stated edge bound and asymptotic uniformly over decorations. A direct chain has at most two upper turns and four monotone runs, giving a sufficient `d <= 7K`; its normalized series has the stated product bound. The constant series of a one-edge direct chain satisfies the bound, including the zero-degree coefficient.

## Repaired finding

An early candidate renamed the normalized coefficients from `t_ij` to `t_pq` but left `[u^i v^q]` in their defining numerator. This was a local mathematical indexing error: the written quantities would not sum to one. I reported it to the author agent, who repaired it to `[u^p v^q]`. The final bound hash above contains the corrected expression. No repair to the intended theorem strength was required.

## Supplementary exact checks

`independent_chain_checks.py` constructs the block matrix directly from the Section 3 combinatorial formula, sums `B (D B)^(L-1)` to the truncation limit, and independently constructs the positive singular and regular parts. Exact integer arithmetic verified all 4,459 coefficients in every matrix entry for `K=1,...,6`, with each side degree from zero through six. This also checks the asymmetric scalar kernel support and the K=1 case.

Exact rational arithmetic verified 8,610 constant conversions for `K=1,...,20` and every pair of original lower colors. All Section 4 references resolve, and the candidate has no duplicate labels. The output is recorded in `independent-chain-checks.json` with the candidate hash. These finite calculations supplement the symbolic audit; they do not prove uniform asymptotics.

## Short readability assessment

The revised opening states the full-edge identity before the matrix proposition and explains which factors are fixed and which are summed. The first result uses the original colors instead of asking the reader to remember a reversed index convention. Reversed indices and Theta occur only after the main statement, in the explicit computation. The later complete-edge lemma and the direct-chain case make the downstream use clear. This organization implements the user's proposed distinction without dropping the estimates needed in Section 5.

## Integrated terminology compatibility check

I independently read [LZ25v2, Section 2.1](https://arxiv.org/html/2508.17838v2#S2.SS1), including Definitions 2.1–2.3. Its embedding description supports the revised basic ribbon-graph definition. Its marks are graph vertices, and its reduction preserves marked degree-two vertices. The integrated manuscript explicitly keeps corner visits and marked sides and suppresses all degree-two vertices, so it does not import that different marking convention into the existing reconstruction count. The tree deletion and chain suppression retain the same induced strip attachments, including twists. The change from thickening data to a cellular embedding therefore preserves the colors, face boundaries and local corner data used by the audited Section 4 interface. No contraction or coefficient formula was changed by these terminology paragraphs.
