---
title: "Lean Formalization Plan"
subtitle: "High trace moments of real Ginibre products"
author: "Implementation brief and work-mode prompt"
date: "14 October 2026"
lang: en-US
---

# 1. Assignment and scope

**Formalize Theorem 1.1, “Comparison with a real Wishart matrix,” from Dang-Zheng Liu and Guangyi Zou, *High trace moments of real Ginibre products*, August 2026.** The supplied manuscript is the mathematical specification. Prove the full statement for arbitrary integer sequences $K_N\geq1$ with $K_N/N\to0$, all fixed numbers of traces, and uniformity over compact positive ranges of the rescaled powers. [P, lines 43–84]

This document is both a project plan and a prompt for an implementation agent. Start implementing the staged project described below; do not return only another plan. Preserve the theorem’s meaning, build working modules incrementally, and report precisely which results have compiled and which remain open.

**Completion means an unconditional Lean theorem about Gaussian matrix expectations.** A theorem assuming the reconstruction formula, the fixed-graph limit, or the uniform graph tail is a useful intermediate result, not a completed formalization. Likewise, a definition of “moment” as a diagram sum must be proved equal to the actual Gaussian expectation.

The mathematical backbone follows the manuscript. Representation choices and proposed shortcuts below are formalization recommendations, not claims that the manuscript already supplies their Lean proofs. No Lean compiler was run in preparing this plan. The library audit is a documentation-level audit, and the small finite checks in Section 10 are independent computations, not proof certificates.

**Planning estimate:** approximately **80,000 new, nonblank, noncomment Lean source lines**, with a bottom-up range of **58,000–104,000**. Round this to **60,000–105,000** for planning. Budget an additional contingency up to roughly **140,000** if reconstruction, coefficient extraction, or multivariable summation requires substantially more infrastructure than anticipated. These are judgment-based estimates, not measured implementation results.

# 2. Freeze the exact mathematical target

## 2.1 Model and normalizations

For independent standard real Gaussian matrices $G_1,\ldots,G_K\in\mathbb R^{N\times N}$, define

$$
X_a=N^{-1/2}G_a,\qquad P=X_1\cdots X_K,\qquad Q=PP^\top,
$$

$$
\lambda_K=\frac{(K+1)^{K+1}}{K^K},\qquad
\alpha_K=\frac{[2(K+1)]^{1/3}}K,\qquad
a_{N,K}=\alpha_KN^{2/3},
$$

$$
T_{N,K}(n)=\lambda_K^{-n}\operatorname{Tr}(Q^n),\qquad
c_K=\frac{\alpha_1}{\alpha_K},\qquad
\widehat n_j=\lfloor c_Kn_j\rfloor.
$$

The target is

$$
\sup_{\substack{n\in\mathbb Z_{>0}^s\\
 \varepsilon\leq n_j/a_{N,K_N}\leq M\;\forall j}}
\left|\mathbb E\prod_jT_{N,K_N}(n_j)
-\mathbb E\prod_jT_{N,1}(\widehat n_j)\right|\longrightarrow0.
$$

Here $s\geq1$ and $0<\varepsilon<M$ are fixed, but $K_N$ and all powers may vary with $N$. The comparison matrix is real Wishart with the same dimension $N$, not complex Wishart and not an abstract limiting process. [P, labels `normalizations`, `main-theorem`, `same-edge-coordinate`]

## 2.2 Lean representation of the statement

Use `N K s : Nat` and `n : Fin s -> Nat`, with explicit positivity hypotheses. Define the Gaussian model also at zero indices if convenient, but make all identities needing division assume $N,K\geq1$. The eventual theorem ignores $N=0$.

Use a canonical finite product Gaussian probability space with coordinate type

```text
Fin K × Fin N × Fin N
```

and coordinate law `ProbabilityTheory.gaussianReal 0 1`. Define matrix products in index order, for example with a list product. **Do not use a commutative finite-set product for the matrices.** Define `mixedTraceMoment N K n` by integration over this space. No coupling between the product ensemble and Wishart is required.

Use natural powers for matrix and scalar integer powers, `Real.rpow` for fractional powers, and real rather than natural division. Write exponents explicitly, such as `(2 / 3 : Real)`, to avoid integer division. Implement the matched power with natural floor after proving it agrees with the manuscript’s integer floor on positive inputs.

Prefer the following uniform epsilon/eventually formulation before introducing a supremum:

```text
For every eta > 0, eventually in N,
  for every n : Fin s -> Nat satisfying the window constraints,
    abs (mixedTraceMoment N (K N) n
       - mixedTraceMoment N 1 (matchedPowers (K N) n)) < eta.
```

This is a specification sketch, not tested Lean syntax. The threshold in “eventually” must be independent of `n`. For each fixed sequence `K`, it may depend on that sequence, $s,\varepsilon,M,\eta$.

After proving this version, derive the literal supremum formulation. The admissible window is finite for each $N$. Use a finite maximum with an explicit empty-set convention, then prove the window is eventually nonempty since $a_{N,K_N}\to\infty$. Do not let a convention about `sSup` hide an unboundedness or empty-domain issue.

## 2.3 Statement-faithfulness checks

Keep a source-to-definition checklist. It must verify: real entries; all entry and factor independence; unnormalized trace; ordered matrix product; the exact $\lambda_K$ and $\alpha_K$; floor matching; arbitrary $K_N=o(N)$ rather than fixed $K$; arbitrary fixed $s$; and uniformity in the entire window.

Prove integrability of every trace-product polynomial before using expectations. Do not rely on a totalized integral definition to give a value without proving the integrability required by expectation identities.

A probability-space-independent corollary for any family with the specified joint law is desirable, but the canonical product-space theorem already captures the paper’s distributional statement. Record this distinction rather than making a second probability-space development a prerequisite.

# 3. Architecture and library audit

## 3.1 Use three mathematical layers

**Finite algebra and combinatorics:** trace expansion, real Wick matchings, connected components, cumulants, signed ribbon graphs, reduction, reconstruction, and finite color identities.

**Analysis of explicit coefficients:** Fuss–Catalan formulas, critical masses, uniform coefficient estimates, convolution bounds, graph integrals, moving-fiber Riemann sums, and graph tails.

**Final assembly:** fixed-graph limits, exceptional tree/cycle terms, truncation in complexity, floor matching, and the finite moment–cumulant relation.

Do not carry random matrices through every analytic lemma. Once the exact Gaussian-to-diagram identity is proved, the central argument can be deterministic. Conversely, keep that bridge in the final theorem’s dependency tree.

## 3.2 What was actually found in current documentation

| Area | Documentation-level finding | Work still required |
|:--|:--|:--|
| Gaussian probability | `Mathlib.Probability.Distributions.Gaussian.Real` supplies `gaussianReal` and Gaussian transform results. [M1] | Polynomial integrability and the finite independent-coordinate Wick identity needed here must be checked or developed. |
| Finite partitions | `Mathlib.Order.Partition.Finpartition` supplies finite partitions and finite-type infrastructure. [M2] | Joint moment–cumulant inversion and cancellation for connected pairings. |
| Formal series | `PowerSeries.Catalan` supplies the ordinary Catalan series; `PowerSeries.Log` supplies formal logarithm infrastructure. [M3, M4] | General $K$ Fuss–Catalan coefficients, the needed inversion formulas, and multivariate reconstruction identities. |
| Stirling | `Stirling.factorial_isEquivalent_stirling`, `Stirling.le_factorial_stirling`, and logarithmic successive-difference bounds are documented. [M5] | Derive the specific estimates uniform in $K$, rather than importing a fixed-parameter asymptotic and assuming uniformity. |
| General graphs | `Mathlib.Combinatorics.Graph.Basic` provides graph infrastructure beyond simple graphs. [M6] | Ribbon structure, real twists, sides, marks, and the exact reduction/reconstruction correspondence. |
| Multivariable integration | `Mathlib.Analysis.BoxIntegral.Basic` provides box-integral infrastructure. [M7] | Singular simplex bounds and Riemann sums on the moving face constraints. |
| Proof audit | Lean documents transitive axiom auditing with `#print axioms`. [M8] | Automate the audit for the final theorem and inspect its fully elaborated statement. |

The searches did **not establish availability** of a ready-to-use joint Wick theorem, joint cumulant package, the required Lagrange inversion theorem, a suitable uniform Berry–Esseen theorem, or signed-map reconstruction. This is not a claim that none exists anywhere. Search the pinned library and any proposed external dependency before reimplementing them.

Documentation pages can point to different source revisions. Do not treat this audit as a coherent, compiled dependency snapshot. Choose one mathlib commit, use its compatible Lean toolchain, record both versions, and compile an `Audit/Imports.lean` containing the proposed imports and exact `#check` commands. Do not invent declaration names.

## 3.3 Repository organization

```text
GinibreProducts/
  Model/               Gaussian coordinates, traces, scales, window
  Probability/         Integrability and finite Wick formula
  Cumulants/           Finite partitions and inversion
  Pairings/            Matchings, endpoint quotients, defect
  Ribbon/              Flags, isomorphisms, reduction, reconstruction
  Series/              FussCatalan, divided differences, chain matrices
  Estimates/           Stirling, coefficients, convolution, binomial CDF
  Decorations/         Edge split, color bounds, cubic vertex identity
  Limits/              Graph integrals, Riemann sums, fixed-graph limits
  Tails/               Map counts, matching polynomial, uniform tail
  Exceptional/         Trees, one-face cycles, two-face cycles
  Main/                Cumulant comparison and mixed-moment theorem
  Tests/               Small exact cases and normalization checks
Audit/
  Imports.lean
  Axioms.lean
blueprint/
  dependency_map.md
  source_map.md
  risks.md
STATUS.md
```

Use these as logical module boundaries, not a requirement to create all files immediately. Keep `Prototype/` or scratch work outside the final theorem’s imports.

# 4. Core proof interfaces and dependency order

The manuscript’s principal interfaces should survive as named theorems:

| Interface | Required mathematical content | Manuscript anchor |
|:--|:--|:--|
| `traceMoment_eq_pairingSum` | Actual Gaussian moments equal the finite Wick sum | `exact-wick-formula` |
| `cumulant_eq_connectedSum` | Disconnected pairings cancel exactly | `connected-wick-cumulant` |
| `reconstruction_count` | Reduced decorated objects count original gluings bijectively | `exact-reconstruction` |
| `chain_entry_formula` | Explicit chain entry, followed by its positive split | `chain-matrix-inverse`, `positive-kernel-split` |
| `uniform_chain_coefficients` | Uniform upper bounds and leading asymptotic | `chain-coefficient-bounds` |
| `decoration_bound` | Color-summed bound $C_s^E(K+1)^h$ | `decoration-sum-bound` |
| `cubic_color_mass` | Exact mass $((K+1)^2/2)^V$ | `critical-level-sum` |
| `side_sum_limit` | Uniform Riemann limit and continuity of graph integral | `moving-fiber-riemann` |
| `fixed_graph_limit` | Only trivalent, all-singular terms survive | `fixed-diagram-limit` |
| `uniform_graph_tail` | Truncation in $h$ is uniform in the power window | `all-graph-bound` |
| `exceptional_limits` | Tree, one-face cycle, two-face cycle contributions | `one-face`, `two-faces` |
| `wishartComparisonUniform` | Full main result with no paper-specific hypotheses | `main-theorem` |

The generic final comparison lemma can be proved early under explicit hypotheses. Keep it genuinely generic, and later instantiate every hypothesis with a theorem about the actual counts. Do not create a structure whose unconstructed field simply asserts the desired asymptotic result and then call the project finished.

# 5. Work packages and acceptance gates

## WP1 — Model, scales, windows, and floor matching

**Deliver:** model definitions, the exact target, and a small library of scale lemmas.

Prove positivity of $\lambda_K,\rho_K,\tau_K,\alpha_K$ and the identities at $K=1$. Derive $a_{N,K_N}\to\infty$ from $K_N/N\to0$. Prove the manuscript’s comparison

$$
\sqrt2\,a_{N,K}^{-3/2}\leq\frac{K+1}{N}
\leq4a_{N,K}^{-3/2}.
$$

Prove that $p=\sum_jn_j$ is bounded above and below by positive multiples of $a_{N,K}$ on a fixed window. Establish

$$
\left|\frac{\lfloor c_Kn\rfloor}{\alpha_1N^{2/3}}
-\frac{n}{\alpha_KN^{2/3}}\right|
\leq\frac1{\alpha_1N^{2/3}}.
$$

Prove matched powers are positive on the needed range. A lemma $c_K\geq1$ would give this for every positive $n$; eventual positivity is also sufficient. Show the matched window lies in one fixed larger compact positive box.

**Gate:** the formal target has exactly the required quantifier order and all normalization lemmas compile. [P, lines 43–80, 428–438, 1248–1255]

## WP2 — Gaussian polynomial integrability and Wick expansion

Prove a finite-coordinate Wick formula adapted to independent standard real Gaussians. General correlated-Gaussian Isserlis theory is unnecessary unless already available. An economical route is to factor monomial expectations by coordinate, evaluate univariate Gaussian moments, and count matchings within equal-coordinate classes.

Expand traces into finite sums of products of matrix entries. Encode row and column identifications explicitly, including the transpose convention. Prove that compatible index assignments are functions from the endpoint-equivalence classes to `Fin N`. Thus their number is $N^{|V|}$, while the covariance normalization contributes $N^{-Kp}$.

Do not assume distinct quotient vertices receive distinct numerical indices: different classes may take the same index, and the count is a power, not a falling factorial.

**Gate:** the exact finite formula is proved for all positive $N,K$ and all positive power vectors. [P, lines 102–153]

## WP3 — Cumulants and connectedness

Work first with moments indexed by finite subsets, with empty moment equal to one. Define joint cumulants using finite partitions and the coefficient $(-1)^{b-1}(b-1)!$. Prove the inverse moment–cumulant relation and compatibility under reindexing to a partition block.

For a fixed Wick matching, define the partition of faces into connected components and prove

$$
\sum_{\tau\geq\tau_0}(-1)^{|\tau|-1}(|\tau|-1)!
=\mathbf1_{\{|\tau_0|=1\}}.
$$

Verify the direction of the refinement order against the chosen `Finpartition` interface. Derive the connected sum from this identity and the Wick expansion.

Also prove a reusable analytic lemma: finitely many bounded factors with uniformly vanishing pairwise differences have uniformly vanishing product difference. This is the last step of the manuscript and will be reused in the final partition sum.

**Gate:** cumulants of actual traces equal connected counts, and block reindexing preserves the window constraints. [P, lines 128–167, 1267–1269]

## WP4 — Signed ribbon graphs and finite encodings

This is a high-risk representation package. Start with finite labeled Wick data, then build a signed-ribbon or flag-involution model supporting loops, multiple edges, two distinct sides per edge, and twisted strips. **An orientable rotation-system encoding alone is not enough.**

Specify vertices, half-edges, sides, corners, face boundary circuits, face orientations, and face marks. Define every original mark as a corner occurrence, not merely a vertex. Two visits to the same vertex can be different marking choices.

Choose and document the flag permutations/involutions and their invariants before proving substantial results. Test that they distinguish an annulus from a Möbius band and preserve a loop’s two half-edges. If using signed rotations with choices of local orientation, explicitly handle equivalences induced by those choices.

Use $h=E-V$ as an **integer** for full gluings. Only convert to a natural number in the $h>0$ reduced-graph sector. Natural-number subtraction would erase the tree value $h=-1$.

A useful simplification is to avoid classifying topological surfaces. The connected multigraph inequality $E-V\geq-1$, together with a direct analysis of tree and cycle boundary circuits, is enough to organize the exceptional sectors. Recover the paper’s sharper surface terminology only if needed; do not make manifold classification part of the critical path.

Prove that an isomorphism preserving the marked side and face orientation is determined by its action on a starting flag, hence is trivial in the connected marked object. Use this to justify exact counting and any passage between labeled and unlabeled descriptions.

**Gate:** faithful finite encodings, computable small cases, and the exact relation to Wick pairings; no unproved symmetry divisor. [P, lines 114–124, 170–213]

## WP5 — Pruning, suppression, and exact reconstruction

Construct the degree-two core canonically, or prove deletion-order independence. Separate the empty core (tree), the all-degree-two core (cycle), and the remaining reduced graph. Define maximal degree-two chains, including chains whose endpoints coincide. Prove termination and preservation of the necessary boundary data.

Implement the manuscript’s corner-to-side assignment: internal chain corners go to their side; a retained corner goes to the following side; corners in a deleted tree go to its attachment side. Prove this assignment is total and single-valued.

Formalize the three corner factors, lower-turn blocks, first/last lower-turn cuts, end chains, and direct chains. End chains include the exterior lower turn and exclude the retained vertex. Direct chains include no block sequence and have at most one internal lower turn.

Build actual forward and inverse reconstruction maps. Prove compatibility, uniqueness, coefficientwise finiteness, and the marked-point count. The resulting theorem must be

$$
\mathfrak F_{K,S,\zeta}(n)=
\sum_{\delta\in\operatorname{Dec}_K(S)}
\sum_{m\in\Lambda_S(n)}
\left(\prod_rm_{\zeta_r}\right)[\mathbf z^m]H_\delta.
$$

Keep variables distinct for both sides of an edge even when those sides lie on the same face. Enforce the face totals only when forming the coefficient sum.

**Gate:** a genuine bijection or equivalent counting theorem from the original labeled Wick objects, not a definition of $\mathfrak F$ by the right-hand side. [P, lines 173–200, 248–417]

## WP6 — Fuss–Catalan series and coefficient extraction

Choose one coefficient ring consistently. Real coefficients make inequalities and later estimates simpler; count combinatorial objects in naturals and cast via explicit lemmas. Univariate series and multivariate series over the finite side type will both be needed.

Construct $F_K$ coefficientwise and prove uniqueness for

$$F_K=1+zF_K^{K+1},\qquad F_K(0)=1.$$

Prove the required special Lagrange-inversion formulas, especially

$$
[z^m]F_K^\nu=
\frac{\nu}{(K+1)m+\nu}\binom{(K+1)m+\nu}{m}
$$

for positive $\nu$, with $\nu=0$ handled separately. Prove the associated $b_{K,m}$ formula. Ordinary Catalan support is a useful $K=1$ check, not a substitute for this parameterized development.

Formalize finite substitution, multiplication, coefficient extraction, and coefficientwise local finiteness. Prove convergence at $\rho_K$ and the actual mass identity $F_K(\rho_K)=\tau_K$; do not evaluate an arbitrary formal series at a real number without proving convergence. One route is coefficient summability, evaluation of the algebraic identity by absolutely convergent Cauchy products, and uniqueness of its positive critical solution.

**Gate:** exact coefficients, formal identities, positivity, and critical evaluation are available independently of the asymptotic graph argument. [P, lines 253–266, 428–431, 567–598]

## WP7 — Chain matrix, positive split, and cycle logarithm

Define the chain sum by its coefficientwise finite geometric series. Prove its fixed-point equation and uniqueness. This avoids relying first on a fraction field or on inversion of the block matrix, whose constant coefficient vanishes.

Define divided differences **by coefficients**. For a series $A$, the bivariate divided difference has coefficient $[z^{i+j+1}]A$. Prove the corresponding identity after multiplication by $u-v$. Do not divide by $u-v$ as though it were a unit in a power-series ring.

Prove the explicit chain formula by a recurrence or by a verified tridiagonal continuant argument. Then establish the positive split

$$
\widehat M_{ab}=\widehat M^{\mathrm{reg}}_{ab}
+P_{K,ab}\psi_K,
\qquad [u^xv^y]\psi_K=\mathbf1_{\{y\geq1\}}b_{K,x+y},
$$

including all critical masses. The divided difference of $F_K$ has constant coefficient one, so the determinant identity can be expressed using its unit inverse instead of the nonunit quotient $(u-v)/(f-g)$.

For cycles, establish the required formal trace–log determinant identity, coefficientwise or by differentiating an auxiliary formal parameter. Do not assume cyclic block sequences act freely under rotation; the manuscript’s marked-cut argument deliberately handles periodic sequences.

**Gate:** exact chain entries, determinant/cycle identities, the positive split, and the $K=1$ boundary case compile. [P, lines 288–324, 451–561, 1103–1120]

## WP8 — Uniform coefficient estimates and the binomial auxiliary lemma

Create a reusable analytic interface in which all constants’ allowed dependencies are explicit. For $w_m=(m+1)^{-3/2}$ prove the manuscript’s normalized coefficient upper bound and tail bound for $\nu\leq c_0(K+1)$. Treat $m=0$ and $\nu=0$ separately.

Derive uniform Stirling estimates with all factorial arguments controlled by the same large parameter. Prove

$$
\rho_K^m b_{K,m}\leq\frac C{K+1}w_m,
\qquad
\rho_K^m b_{K,m}=b_Km^{-3/2}(1+o(1)),
$$

where the error modulus is independent of $K$. The paper proves $O(m^{-1})$; a proved uniform $o(1)$ suffices for the main theorem if downstream uses are checked and the change is documented.

For chain coefficients, normalize finite multipliers to nonnegative total mass one, prove a product envelope $t_{ij}\leq Cw_iw_j$, and split the convolution into small shifts, large shifts, and cutoff losses. The asymptotic requires $\min(x,y)\to\infty$, not merely $x+y\to\infty$.

The one-face cycle limit requires a uniform central binomial-CDF result for

$$Y_{K,n}\sim\operatorname{Bin}((K+1)n-1,1/(K+1)).$$

First search for an applicable Berry–Esseen theorem. Otherwise prove only the needed statement

$$\sup_{K\geq1}|\mathbb P(Y_{K,n}\leq n-2)-1/2|\to0.$$

A proposed replacement proof is a uniform local Stirling approximation on a fixed standardized window plus a variance-based tail estimate, followed by expansion of that window. This is additional proof work, not an existing lemma supplied by the paper. An ordinary CLT with success probability fixed in advance does not cover growing $K$.

**Gate:** every claimed uniformity is encoded with constants or error moduli independent of $K$ and local color indices. [P, lines 567–641, 1175–1187]

## WP9 — Face convolution and graph-integral limits

Prove the summable $3/2$ convolution bounds and the growing-number-of-factors face estimate. Preserve its dependence on the number of singular sides: a fixed-graph constant is not enough for the later tail theorem. The gamma-function argument may be replaced by a proved coefficient recurrence if that is cheaper; retain the displayed inequality as the contract.

Define the graph integral in **$2E-s$ free coordinates**, omitting one side coordinate per face. The ambient $2E$-dimensional Lebesgue measure on the constrained set would give the wrong object. Fix the omitted side, preferably the marked side, and prove agreement with the manuscript’s measure convention.

Use a fixed product of standard simplices to organize continuity and interior Riemann sums. The coordinate change contributes the appropriate face Jacobians. Prove the singular boundary estimate on both the lattice and the integral side:

$$
\text{normalized boundary contribution}
\leq C_{S,U}(\eta+a^{-1})^{1/4},
$$

with the integral analogue $C_{S,U}\eta^{1/4}$. Handle one-side faces separately. Define the singular integrand safely on boundary null sets; the behavior of `Real.rpow` at zero is not a substitute for an integrability proof.

Establish finiteness, continuity, and uniform moving-fiber Riemann convergence. Confirm the scaling

$$a^{2E-s}a^sa^{-3E/2}=a^{E/2}.$$

**Gate:** the unbounded kernel is controlled at the boundary and convergence is uniform as face totals vary over a compact positive box. [P, lines 770–852]

## WP10 — Decoration sums and trivalent cancellation

Split edges according to the set $J$ on which the singular kernel is absent. Sum color choices before passing to a limit.

Prove the full coefficient bound

$$
\rho_K^p[\mathbf z^m]H_{K,S}^J
\leq C_s^E(K+1)^h
\prod_{e\notin J}w_{m_e^u+m_e^v}
\prod_{e\in J}w_{m_e^u}w_{m_e^v}.
$$

Prove the cyclic-sign inequality used in the color count, the direct-chain cases, and the fact that a side receives only one retained corner. This last fact keeps the per-side tree exponent bounded independently of the vertex degree and permits a constant exponential in $E$ rather than an uncontrolled degree-dependent loss.

For cubic vertices prove the exact local identity

$$
\sum_{c=0}^K\left(1+\frac{3c(K-c)}K\right)
=\frac{(K+1)^2}{2},
$$

including the preceding end-chain and sign sums. Then prove the graph mass and exact cancellation

$$
\sum_\delta W_\delta=\left(\frac{(K+1)^2}{2}\right)^V,
$$

$$
b_K^{3h}\left(\frac{(K+1)^2}{2}\right)^{2h}
\alpha_K^{3h/2}=(8\pi^{3/2})^{-h}.
$$

**Gate:** no error is multiplied by an uncontrolled count of decorations. [P, lines 647–763, 892–897]

## WP11 — Counting maps and controlling all graph complexities

Prove the reduced-graph degree identities $V\leq2h$, $E\leq3h$, and

$$3h-E=\sum_v(\deg v-3).$$

Construct a finite enumeration or an explicit surjective encoding of marked isomorphism classes. Establish the map count $C_s^EE^{h+s}$, with justified labeling multiplicities and twist conventions. Prove finiteness at fixed $h$ and that the relevant trivalent classes do not depend on $K$.

Combine this with the growing-size face convolution bound to obtain

$$
N^{-h}\rho_K^pC_{K,h}(n)
\leq C^h(h+1)^{-h/2+3s/2+2},\qquad 1\leq h\leq6p.
$$

For $h>6p$, prove the independent matching-distance identity and polynomial recurrence

$$
\sum_{a=0}^Kd(\eta_a,\eta_{a+1})=p+h,\qquad
P_p(z)=\prod_{j=1}^{p-1}(1+2jz).
$$

A common pair is an alternating cycle of length two. Do not confuse the number of alternating cycles with the number of cycles of the permutation product without proving the relation.

Derive the factorial majorant $M_h$, control its initial term at $6p+1$, and prove its ratio is eventually uniformly below one. Handle degenerate small $p$ separately rather than dividing by zero in a ratio. Prove summability of the moderate-defect majorant and combine the two ranges.

Package the final tail in the implementation-friendly form: for every $\eta>0$, there is $H$ such that eventually in $N$, for every admissible $n$, the sum over $h\geq H$ is at most $\eta$. Counts have finite support for fixed $N,K,n$; exploit that fact before introducing infinite sums.

**Gate:** fixed-$h$ asymptotics can be summed, uniformly in $n$ and along arbitrary $K_N=o(N)$. [P, lines 202–213, 919–1085]

## WP12 — Exceptional trees and cycles

Prove the exceptional classification directly from the encoded boundary circuits: a tree has one face; a cycle has either one or two. Establish the marked-cut counts $2r$ and $r$ in the appropriate cases and the factor of two in the real two-face cycle formula.

Prove the exact Fuss–Catalan tree count, the one-face cycle coefficient/binomial-CDF identity, and the two-face binomial formula. For the latter, a fully proved mixed-log coefficient recurrence can replace the manuscript’s Laurent-series calculation. Do not silently assume the negative-power Lagrange formula without formalizing it or a replacement.

Prove the finite telescoping binomial identity with all support endpoints explicit, then derive the limits

$$
N\rho_K^nC_{K,-1}(n)\to\frac1{2\sqrt\pi\,x^{3/2}},
\qquad \rho_K^nC_{K,0}(n)\to\frac14,
$$

$$
\rho_K^{n_1+n_2}C_{K,0}(n_1,n_2)
=\frac{\sqrt{n_1n_2}}{\pi(n_1+n_2)}(1+o(1)).
$$

**Gate:** all exceptional sectors, including their real-ensemble multiplicities, are handled with the same conventions as the main pairing count. [P, lines 1094–1240]

## WP13 — Fixed-graph limit and final theorem

Combine WP5–WP10 to bound a contribution with regular-edge set $J$ by

$$C_{S,U}a^{-(3h-E+|J|)/2}.$$

It vanishes unless the graph is trivalent and $J$ is empty. For the leading case, prove an error bound relative to $a^{E/2}b_K^EW_\delta$ with a modulus independent of the decoration. Only then sum the $W_\delta$ values and apply the exact cancellation.

Use WP11 to sum fixed-$h$ limits with a uniform tail, and WP12 for the exceptional terms. Apply the argument to both $K_N$ and $K=1$. Use compact uniform continuity of the limiting graph integrals to handle the floor perturbation. Prove uniform boundedness of all block cumulants before applying WP3’s product lemma and partition sum.

**Gate:** `wishartComparisonUniform` and its supremum corollary compile with no unproved mathematical inputs. The $K=1$ identification must use the actual real Wishart model. [P, lines 857–913, 1243–1269]

## WP14 — Regression tests, build discipline, and auditing

Compile at every completed interface. Keep small tests fast and deterministic. Do not treat numerical agreement as proof. Put expensive exploratory enumeration outside the trusted theorem dependency chain.

The final build must include the top-level theorem, not merely the definitions or individual helper files. Audit its transitive axioms and its elaborated type. Keep the permitted logical axioms to the standard Lean set: `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`, project axioms, or native-evaluation trust extensions in the final proof. [M8]

Check definitions as well as the theorem’s printed surface syntax. A mathematically false or vacuous interpretation of “window,” “moment,” or “Gaussian” can survive an axiom audit.

# 6. Implementation sequence

**Milestone A — Statement and feasibility probes.** Pin the environment; compile the exact definitions and uniform target; prove scale/floor lemmas; test finite matchings and the signed-map conventions. Inspect the exact theorem signatures available for Stirling, formal series, Gaussian moments, and integration. Update the estimate based on actual library reuse.

**Milestone B — Small honest end-to-end examples.** Connect actual Gaussian moments to pairings for general finite parameters, then certify low-order examples. Prove the $K=1$ normalization and model identification. These validate the semantics, not the growing-$K$ asymptotic theorem.

**Milestone C — Two independent workstreams.** Develop reconstruction and signed-map counting on one track; develop formal series, coefficients, and convolution on another. Freeze shared interfaces before parallel work. Neither track may replace a missing result with a global axiom.

**Milestone D — First asymptotic sector.** Complete the tree contribution and the two-face cycle formula/limit. Complete the special binomial-CDF lemma for the one-face cycle. These are meaningful independently verified partial results.

**Milestone E — The central result.** Prove the color-summed fixed-graph theorem, including a nontrivalent vanishing case and the all-singular trivalent limit. Then prove the graph tail. Do not present a fixed-complexity truncation as the full result.

**Milestone F — Final connection and audit.** Instantiate the generic comparison argument, recover mixed moments, derive the exact supremum statement, rebuild in a clean environment, and audit the final dependency tree.

The critical path is the exact reconstruction together with the uniform analytic estimates and the graph tail. Formalizing the manuscript in textual order is not required and is likely to delay discovery of incompatible interfaces.

# 7. Explicit risk register

| Risk | Failure to prevent | Required response |
|:--|:--|:--|
| Real ribbon structure | Accidentally proving the orientable/complex version | Certify twisted strips and one-/two-face cycle examples early. |
| Reconstruction multiplicity | Defining an RHS count without proving it matches Wick objects | Construct inverse maps and audit marks, loops, endpoint ownership, and symmetries. |
| Critical evaluation | Treating formal substitution at $\rho_K$ as automatically valid | Prove coefficient summability and evaluation identities. |
| Growing $K$ | Fixed-$K$ bounds hidden behind asymptotic notation | Expose uniform constants/moduli in every local estimate. |
| Growing decoration count | Summing unweighted errors over a growing finite set | Use errors relative to $W_\delta$ and the exact total mass. |
| Moving fiber and singularities | Applying a bounded-function Riemann theorem directly | Separate interior approximation from uniform boundary control. |
| Graph tail | Proving each fixed graph and interchanging an unjustified infinite sum | Keep the two-range tail theorem as a mandatory milestone. |
| Special binomial limit | Using a fixed-parameter CLT for $1/(K+1)\to0$ | Prove the needed uniform triangular-family result. |
| Conditional completion | Assuming the hardest paper lemmas in the final declaration | Report such outputs only as conditional prototypes. |
| Statement drift | Correct Lean proof of altered normalizations or a weaker window | Audit the elaborated statement and foundational definitions. |

The manuscript contains concise arguments at several of these interfaces. Treat them as proof obligations to expand, not as established Lean infrastructure. If a mathematical gap or incorrect identity is found, record its exact source location and a counterexample or missing argument. Continue independent modules, but do not repair the statement silently or claim full completion.

# 8. Line-count estimate and what it measures

The table estimates newly written `.lean` code for a self-contained theorem relative to pinned mathlib. It includes necessary helper lemmas and reusable infrastructure, but excludes mathlib itself, prose, blank lines, comments, generated documentation, abandoned attempts, and external enumeration scripts. Boundaries are chosen to avoid double-counting; WP8 owns the special binomial analytic lemma, while WP12 owns its application to cycle counts.

| Work package | New Lean lines |
|:--|--:|
| WP1: model, target, scales, windows | 1,000–2,000 |
| WP2: Gaussian integrability and Wick bridge | 4,000–7,000 |
| WP3: cumulants, partitions, finite-product comparison | 2,000–3,000 |
| WP4: signed maps, flags, equivalences | 7,000–12,000 |
| WP5: reduction and exact reconstruction | 8,000–14,000 |
| WP6: Fuss–Catalan and coefficient extraction | 5,000–9,000 |
| WP7: chain algebra and formal logarithms | 3,000–6,000 |
| WP8: uniform coefficients and special binomial limit | 6,000–11,000 |
| WP9: convolution, graph integrals, Riemann limits | 6,000–11,000 |
| WP10: decoration bounds and exact color sums | 3,000–6,000 |
| WP11: graph counting and both tail regimes | 5,000–9,000 |
| WP12: exceptional tree and cycle sectors | 4,000–7,000 |
| WP13: fixed-graph and final comparison assembly | 3,000–5,000 |
| WP14: Lean regression tests and audit files | 1,000–2,000 |
| **Total** | **58,000–104,000** |

**Use approximately 80,000 as the central estimate.** A compact conditional comparison layer could be roughly **2,000–5,000 lines**, assuming the substantive expansion, continuity, boundedness, and tail interfaces are already proved or explicitly supplied as hypotheses. That is not a 2,000–5,000-line proof of the paper.

The highest uncertainty is in WP4–WP5 and WP8–WP9. Successful reuse of compatible external libraries could reduce the total; a requirement to build general surface theory, a general quantitative CLT, or a large coefficient-extraction framework could increase it substantially. The leaner strategy here deliberately avoids those general developments unless they are necessary.

Line counts are a budgeting device, not a mathematical complexity invariant or a time prediction. Re-estimate after Milestone A and after the first proved reconstruction interface.

# 9. Work-mode operating instructions

Copy this document and attach the manuscript to the implementation session. Use the following launch instruction:

> Implement this Lean 4 formalization plan for Theorem 1.1 of the attached paper. Start with Milestone A and proceed through the dependency graph. The target is the actual real-Gaussian mixed-trace comparison for arbitrary $K_N=o(N)$, uniformly over the stated positive power window. Pin Lean and mathlib; inspect existing declarations; compile each completed interface. Preserve the exact theorem and do not introduce new mathematical axioms or conceal missing results in definitions or structures. Conditional lemmas are allowed only as explicitly labeled intermediate results, with every hypothesis later proved. Keep the verified build free of admissions. Record proof-route changes, source gaps, build commands, verified declarations, and remaining obligations in `STATUS.md`. When an implementation segment ends, provide the current files and an honest dependency-level progress report, not a claim that a scaffold is a proof. Do not stop at rewriting this plan.

At each checkpoint, update `STATUS.md` with the pinned versions, successful build command, completed named theorems, outstanding interfaces, and the next independently completable lemma. Keep admitted experiments out of the verified import tree. If the environment cannot compile Lean, report the limitation and do not label generated code “verified.”

The first implementation segment should produce a working project, a compiled model/target, the scale and floor lemmas, and a small matching test module. It should also resolve the most consequential library questions. It should not spend the entire segment generating dozens of empty files with placeholders.

# 10. Preparation checks and regression fixtures

For this plan, a small Python enumerator independently generated real perfect matchings, imposed the manuscript’s boundary matchings, counted vertex classes by alternating components, and selected connected face gluings. It agreed with the tree and cycle formulas in ten small configurations. These computations check conventions and arithmetic only; they do not verify reconstruction or any asymptotic theorem.

Useful fixtures are:

| $K$ | Powers | Nonzero connected counts $h\mapsto C_{K,h}$ |
|--:|:--|:--|
| 1 | $(1)$ | $-1\mapsto1$ |
| 1 | $(2)$ | $-1\mapsto2,\;0\mapsto1$ |
| 1 | $(3)$ | $-1\mapsto5,\;0\mapsto6,\;1\mapsto4$ |
| 2 | $(2)$ | $-1\mapsto3,\;0\mapsto3,\;1\mapsto3$ |
| 1 | $(1,1)$ | $0\mapsto2$ |
| 2 | $(1,1)$ | $0\mapsto6,\;1\mapsto2$ |
| 1 | $(1,1,1)$ | $1\mapsto8$ |

The cubic local mass identity was also checked with exact rational arithmetic for $1\leq K\leq10$. Convert representative finite checks into kernel-checked Lean examples after implementing the underlying objects. Add tests for the two-side same-face case, a twisted cycle, $K=1$ chain entries, monomial shifts, zero coefficients, and the end-chain lower-turn ownership convention.

# 11. Final deliverables and acceptance checklist

Deliver the full Lean source, pinned toolchain and dependency manifest, build instructions, source-to-lemma map, dependency graph, and a final status report. Include the actual final theorem name and its expanded mathematical meaning.

Completion requires all of the following: the clean build includes the main theorem; its transitive axiom audit contains no forbidden dependencies; the underlying model is a genuine Gaussian product model with proved integrability; reconstruction and both graph-tail regimes are proved; all three exceptional contributions are included; the growing-$K$ and window-uniform quantifiers are unchanged; and the literal supremum corollary is supplied.

A report of partial progress is acceptable when labeled accurately. An unconditional-looking theorem that depends on an admitted reconstruction, a supplied graph-tail hypothesis, or a redefined expectation is not.

# 12. Sources and audit notes

**[P] Manuscript supplied by the user.** Dang-Zheng Liu and Guangyi Zou, *High trace moments of real Ginibre products*, August 2026. Attachment: `Pasted text(20261015-000658).txt`. Source anchors in this plan refer to the attachment’s 1,281-line representation and its LaTeX labels. The manuscript, not outside random-matrix literature, supplies the target theorem and proof route.

**[M1] Gaussian distributions.** Official mathlib documentation, module `Mathlib.Probability.Distributions.Gaussian.Real`.

`https://leanprover-community.github.io/mathlib4_docs/Mathlib/Probability/Distributions/Gaussian/Real.html`

**[M2] Finite partitions.** Official mathlib documentation, module `Mathlib.Order.Partition.Finpartition`.

`https://leanprover-community.github.io/mathlib4_docs/Mathlib/Order/Partition/Finpartition.html`

**[M3] Ordinary Catalan series.** Official mathlib documentation, module `Mathlib.RingTheory.PowerSeries.Catalan`.

`https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/PowerSeries/Catalan.html`

**[M4] Formal logarithms.** Official mathlib documentation, module `Mathlib.RingTheory.PowerSeries.Log`.

`https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/PowerSeries/Log.html`

**[M5] Stirling’s formula and bounds.** Official mathlib documentation, module `Mathlib.Analysis.SpecialFunctions.Stirling`. The source link inspected for this page pointed to revision `b5d0cc06b31c729ed3eb5c7fc55d7b767f8be9c7`. This is an inspected source revision, not a tested project pin.

`https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Stirling.html`

**[M6] Graph infrastructure.** Official mathlib documentation, module `Mathlib.Combinatorics.Graph.Basic`.

`https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/Graph/Basic.html`

**[M7] Box integrals.** Official mathlib documentation, module `Mathlib.Analysis.BoxIntegral.Basic`.

`https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/BoxIntegral/Basic.html`

**[M8] Proof validation.** Official Lean reference manual, “Validating a Lean Proof.” It explains the transitive axiom audit and distinguishes ordinary logical axioms, admissions, and native-evaluation trust.

`https://lean-lang.org/doc/reference/latest/ValidatingProofs/`

Documentation checked during preparation on 14 October 2026. Existing library support is described only to the extent verified in those pages. The complete implementation must perform its own compiled audit against one pinned revision.

# Appendix: auxiliary formulas used by the interfaces

The coefficient-analysis notation is fixed by the manuscript as follows:

$$
\rho_K=\lambda_K^{-1},\qquad \tau_K=\frac{K+1}{K},\qquad
b_K=\frac{\sqrt K}{\sqrt{2\pi}(K+1)^{3/2}},\qquad
\ell_{K,a}=\rho_Ka\tau_K^a\quad(1\leq a\leq K).
$$

Here $b_{K,m}=[z^{m-1}]F_K(z)^K$ for $m\geq1$, $b_{K,0}=0$, and $w_m=(m+1)^{-3/2}$. The graph integral in WP9 is

$$
I_{S,\zeta}(x)=
\int_{\substack{y_\sigma\geq0\\
\sum_{\sigma\text{ on face }r}y_\sigma=x_r\;\forall r}}
\left(\prod_r y_{\zeta_r}\right)
\prod_{e\in E(S)}(y_e^u+y_e^v)^{-3/2}\,dy,
$$

with the free-coordinate measure specified in WP9. The exact WP13 fixed-graph target is

$$
N^{-h}\rho_K^p\mathfrak F_{K,S,\zeta}(n)
=\mathbf1_{\{S\text{ trivalent}\}}\,
\frac{I_{S,\zeta}(n/a_{N,K})}{(8\pi^{3/2})^h}+o(1),
$$

locally uniformly in the positive face totals, for each fixed marked reduced graph. These are source formulas, not additional assumptions for the final theorem. [P, lines 428–431, 508–550, 567–585, 798–865]
