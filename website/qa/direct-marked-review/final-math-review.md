# Final mathematical review of the direct marked-graph candidate

Reviewed 2026-10-18. Final candidate: `proposed-baseline.tex`, SHA256 `2eb63bb987a48d73883ee6ef2b8e5689da51c52d18d52f9fb6fbf92b923ac7cc`. Read-only review; no production edits. This report is frozen against that candidate.

## Verdict

No critical, major or moderate mathematical issue was found in the changed dependency spine. The candidate now proves the comparison through the actual marked reduced graph Γ throughout, without a second graph or grouped diagram function. The new local coefficient estimate, color sum, fixed-graph limit and direct graph tail are mutually consistent. The main theorem's statement, parameter range K=o(N), normalization and compact uniformity are preserved.

The two minor univariate coefficient notation errors identified in the first candidate have been repaired: the proof of `side-convolution-bound` now correctly uses `[z^n](1-z)^{-c}` in both places. The other three local clarifications explicitly identify distinct marked vertices in the leading case, index sides by preceding corners, and define the edge-side versus marked-corner coefficient degrees. No required repair remains from this review.

This verdict concerns the mathematical manuscript changes. Website mappings, document compilation/rendering and the new direct-route Lean interfaces are separate pending checks. A successful compilation of the previous fully contracted proof does not certify this new analytic proof.

## Target and dependency ledger

| Claim | Inputs checked | Result |
|---|---|---|
| Actual marked reduction | leaf-tree contraction, only unmarked bivalent suppression, marked corners retained | Connected h>0 graphs partition into the stated Γ fibres; h is unchanged |
| Size and leading class | degree sum, b≤s | E≤3h+b≤3h+s; equality E=3h+s means s distinct marked bivalent vertices and all other vertices trivalent |
| Exact reconstruction | existing block/end-chain series and corner table | Differentiate only each prescribed corner factor; no whole-side pointing remains |
| Marked corner coefficients | exact Lagrange formula and uniform Stirling expansion | Correct inverse-square-root coefficient, q=1 atom and d/(K+1) gain |
| Color sum | endpoint factorization, bivalent pointed-corner exponent, trivalent local sum | Both leading vertex types give (K+1)^2/2 after the correct d weight |
| Uniform color bound | cyclic sign count and marked monotone-corner gain | Mixed bivalent excess is paid by 1/(K+1), leaving the same (K+1)^h total factor |
| Face convolution and residual-face integral | binomial coefficient comparison, summable regular sides | Correct c=ℓ_1/4+1/2, dimension, homogeneity and boundary control |
| Fixed Γ limit | weighted bulk asymptotics first, summed-color boundary bound second | Constant and surviving class are correct, uniformly in growing K |
| All graph tail | direct min-degree-two enumeration, E≤3h+s, modified convolution | Existing displayed bound follows from a stronger h estimate |
| Main comparison | finite Γ classes below h cutoff, continuous K-free limits, common tail and unchanged exceptions | Gives the same cumulant and mixed-moment comparison |

## 1. Exact reconstruction with face variables

The one-variable-per-face formula is valid. Before identifying the two local variables of an edge with their face variables, each local series has its usual two-side coefficient expansion. Substitution is an ordinary nonnegative Cauchy product. If both sides lie on the same face, the two local degrees are summed; the independent local choices remain distinct.

Every derivative is enclosed around a single displayed retained-corner factor. Thus it chooses one original color-K corner in that corner's restoration, and never points another factor that happens to use the same face variable. This is exactly the original mark's preimage under tree contraction.

Distinct face marks cannot coincide as corners. They can share a supporting vertex, but then differentiate separate local factors. The inverse construction recovers every full chain, every tree restoration and every mark. An oriented marked corner fixes a boundary flag; connectivity and the flag identifications make the automorphism trivial. No new factorial, symmetry divisor, side-length factor or edge-label factor is missing.

The use of local m variables later in the estimates is compatible with this concise face coefficient. Those variables are the Cauchy product indices; they do not introduce another reduced graph or change the marked object.

## 2. Uniform marked-corner lemma

For C(z)=z^tF_K(z)^d, the candidate uses the exact relation

    τ_K^(-d)ρ_K^ℓ [z^ℓ]F_K(z)^d
      = d/((K+1)ℓ+d) · P(Bin((K+1)ℓ+d,1/(K+1))=ℓ).

This identity follows directly by multiplying the Lagrange binomial coefficient by the Bernoulli mass factors. Its powers of K and K+1 match exactly.

The mean differs from ℓ by d/(K+1)≤1, both factorial arguments are at least ℓ, and the variance is comparable to ℓ uniformly in K≥1. Stirling expansion therefore gives

    P(X=ℓ)=sqrt((K+1)/(2πKℓ))(1+O(ℓ^(-1)))

uniformly for 1≤d≤K. Multiplying by m at ℓ=m−t gives the stated derivative asymptotic and its uniform error.

The q=1 atom when t=1 is retained separately. This matters: extracting d/(K+1) from the entire pointed factor would fail for t=d=1 and K→∞. The candidate does not make that error. At monotone corners t=0,d=1, it obtains the extra 1/(K+1) uniformly, including small coefficients.

## 3. Local constants and degree-two color repair

At a marked bivalent vertex the ordinary weights for --, ++ and each mixed pair are respectively

    c²/K², (K−c)²/K², (K+1)c(K−c)/K².

The marked-corner exponents are K−c+1, c+1 and 1. Their weighted sum for fixed c is exactly 1+3c(K−c)/K, and its color sum is (K+1)^2/2. This agrees with the unmarked trivalent vertex sum. K=1 is included: the two extreme colors each contribute one.

The general color argument correctly identifies the sole failure of the former degree-at-least-three sign inequality: a mixed-sign bivalent vertex has one minus run instead of zero. Both corners are monotone and one is marked, so its 1/(K+1) gain cancels exactly that excess. Two marks at the same vertex differentiate different corners; one pays the excess and the other has a bounded remaining factor. Equal-sign bivalent vertices already satisfy the sign inequality.

The upper-turn atom cannot interfere with that payment because the mixed-sign corners have t=0. At all higher-degree vertices the old sign inequality remains valid. Hence no hidden positive power of K is lost in the uniform bound.

## 4. Riemann sum and graph integral

The s marked-corner degrees are fixed by the face constraints after the 2E side degrees are chosen. The continuous residual face masses are x_r minus the sum of side lengths on face r. Thus the measure in the graph integral has 2E dimensions, with no additional Jacobian.

The scale is

    a_N^(2E−3E/2−s/2)=a_N^((E−s)/2).

The integrand's 1/(4π)^s factor is consistent with the fixed-graph theorem's unchanged prefactor (8π^(3/2))^(−h).

The boundary estimates can be checked explicitly. If a side variable on a face is restricted to ≤ηa_N, its partial sum is O((ηa_N+1)^(1/4)); the remaining face variables include the marked factor and have the complementary binomial convolution power. If the marked-corner variable is restricted instead, its partial sum is O((ηa_N+1)^(1/2)); the remaining edge-side powers have convolution O(a_N^(d/4−1)) when that face has d sides. Face totals bounded away from zero force the remaining total to be of order a_N. After normalization these give O((η+a_N^(-1))^(1/4)) and O((η+a_N^(-1))^(1/2)), respectively. Each face has at least one side, so the latter complementary convolution is nonempty.

These estimates justify the stated boundary control and integral finiteness. Facewise rescaling to fixed simplexes, combined with the side-power majorant and compact positive face totals, justifies continuity. The moving-fiber Riemann sums are therefore adequate for the compact uniformity used later.

## 5. Fixed-graph limit and order of operations

The normalized general term with regular-edge set J is bounded by

    C_{Γ,U} a_N^(-(3h+s−E+|J|)/2).

The degree bound makes this exponent nonnegative. It is zero only when E=3h+s and J is empty. In particular, marks at branch vertices and marks sharing a bivalent vertex imply b<s and vanish; they are not silently treated as ordinary trivalent data.

The candidate correctly restricts all side and marked-corner degrees to the bulk first, applies the uniform coefficient asymptotics there, sums their positive color weights, and only then controls the boundary with the full color-summed bound. This order avoids an invalid assertion of a uniform integrated asymptotic for each fixed decoration: the small q=1 atom can be too large relative to an individual decoration's leading pointed coefficient when K grows.

The two constant identities were recomputed from the definitions:

    [sqrt K/(sqrt(2π)(K+1)^(3/2))]
      ·[(K+1)^(3/2)/sqrt(8πK)] = 1/(4π),

    α_K^(3/2) ·[((K+1)^2/2)^2]
      ·[sqrt K/(sqrt(2π)(K+1)^(3/2))]^3 = 1/(8π^(3/2)).

A surviving graph has s marked bivalent vertices and 2h ordinary trivalent vertices. With E=3h+s, these identities give exactly the displayed limit. The color-summed uniform bound and the positive exact leading weight have comparable K^h size, so the boundary error remains uniformly negligible after the displayed normalization.

## 6. Graph counting, tail and main comparison

The labeled-half-edge enumeration correctly allows vertex permutation cycles of length at least two. The same crude composition bound is sufficient; no minimum-three assumption remains. Requiring every bivalent vertex to carry a mark reduces the counted set, while b≤s supplies E≤3h+s. The marked-corner rigidity justifies dividing by all (2E)! half-edge labels.

The changed face convolution has c_j=1/2 plus one quarter of the singular sides on face j. Thus its product has p^((k−s)/2), precisely compensating for the s additional possible edges. The convexity bound and graph count give

    C^h h^(h+s+1)
      max_{0≤k≤3h+s} a_N^(-(3h+s−k)/2)(k+1)^(-k/2).

Using a_N≥c_Uh and x log(1/x)≤1/e gives C^h h^(−h/2+s/2+1), which is stronger than the existing displayed bound. The unchanged direct-Wick large-defect bound applies to the same partition of actual marked Γ classes, so no extra regrouping is needed.

For fixed h and s there are finitely many classes because E≤3h+s. They are uncolored classes common to both ensembles. The fixed Γ theorem gives K-free limiting functions, continuous uniformly on the compact ranges needed for the floor adjustment. Summing below a fixed h cutoff and then using the common uniform tail gives the cumulant comparison. The existing tree and cycle terms are unchanged, and the moment-cumulant step has the required uniform boundedness. The main proof therefore uses exactly the newly stated direct graph results.

## Fresh stress pass and limitations

Checked separately: K=1; K growing faster than a_N; the upper-turn q=1 atom; shared marked bivalent vertices; marked higher-degree vertices; loops and two sides on one face; nonorientable edge identifications; regular/direct-chain terms; fixed h versus h up to 6p; n_j/a_N in compact positive ranges; finite isomorphism classes and original marks.

No counterexample or unresolved central mathematical obligation was found within this changed proof spine. This report does not certify new Lean declarations, website links, PDF layout, or unrelated unchanged external inputs beyond the scope of the present revision.

## Final hash binding and repair check

The first complete mathematical audit was bound to SHA256 `432642d8c620ead6b9fb7cd9ed3c541e771fbb2d6fb8c9ae53ad79e4c36b3bc7`. Reversing exactly the five stated local substitutions in the final candidate reproduces that SHA256 byte-for-byte after the normal UTF-8 source read. Thus the fresh candidate differs only in those five single-line changes, with no unreviewed formula or proof change. Each replacement was separately read in its final context and checked.

The abstract says “leading local color weights,” and the Section 5 opening now explicitly requires s distinct degree-two marked vertices. The definitions of the side indices and local coefficient degrees agree with the one-face-variable exact reconstruction and the later Cauchy product estimates. The final candidate therefore retains the mathematical verdict above with all previously required minor repairs closed.
