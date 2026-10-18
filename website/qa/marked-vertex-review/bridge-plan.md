# Retaining marked degree-two vertices: exact bridge to the existing analysis

Review scope: the canonical `sites/ginibre-products/scripts/manuscript-baseline.tex`, especially the reduction, reconstruction, fixed-graph estimates, uniform graph bound, and final comparison; the corresponding actual-class and analytic Lean interfaces. This is an independent proof-interface review. No live manuscript or Lean source was edited.

## Conclusion

The requested reduced graph can contain actual marked degree-two vertices counted in both its vertex and edge sets. The main theorem still follows from the existing analysis after an exact finite regrouping. Keep the new graph as `Gamma`, use `S` for the graph obtained by subsequently suppressing all remaining degree-two vertices, and distinguish the new diagram function from its grouped auxiliary function.

The old fixed-graph limit is a theorem for `S` and the grouped auxiliary function. It does not, without an additional argument, give a limit for each new `Gamma`. A grouped fixed-contraction theorem is sufficient for the main comparison. This is the smallest supported change to the proof interface.

## 1. Precise new object and elementary identities

First collapse every attached tree to its root corner, carrying original marks to those corners. Then suppress only degree-two vertices which carry no mark. A mark records its corner and its boundary visit, not only the supporting vertex. Preserve face labels and directions, cyclic incidence, and edge bands including twists.

For the nonexceptional reduced class require:

- the graph is finite, nonempty, and connected;
- every vertex has degree at least two;
- every degree-two vertex carries at least one of the `s` corner marks;
- there is at least one vertex of degree at least three.

The last condition is necessary: an all-marked cycle otherwise satisfies the first three conditions and has `h=0`. Trees and single-cycle graphs must remain the exceptional cases already handled separately.

Let `b` be the number of degree-two vertices, `m=|V|-b` the number of other vertices, and `h=|E|-|V|`. Then

\[
0\le b\le s,\qquad
\sum_{\deg v\ge3}(\deg v-2)=2h,
\]
\[
1\le m\le2h,\qquad
b+1\le |V|\le2h+b,
\qquad
h+b+1\le |E|\le3h+b\le3h+s.
\]

In particular `h>0`. The exact degree-deficit identity is

\[
3h+b-|E|
=\sum_{\deg v\ge3}(\deg v-3)\ge0.
\]

Equality holds exactly when every vertex of degree at least three has degree three. It does not require `b=s`. The old identity `3h-|E|>=0` fails for the new object whenever enough bivalent vertices are retained.

Each retained degree-two vertex is an actual subdivision vertex. Suppressing all `b` such vertices gives

\[
|E(S)|=|E(\Gamma)|-b,\qquad
|V(S)|=|V(\Gamma)|-b,
\qquad h(S)=h(\Gamma).
\]

Thus the analytic size is `q=|E(S)|=|E(Gamma)|-b`, which satisfies `h+1<=q<=3h`.

Proof checks: loops count twice in the degree sum; a bivalent loop vertex with no other incident edge is an entire connected cycle and is excluded; a chain returning to a high-degree vertex becomes a loop after suppression. Different visits to one vertex, and the two sides of a bridge or a loop on the same face, remain distinct.

## 2. Full contraction and exact finite regrouping

Define

\[
C(\Gamma,\zeta)=(S,\eta)
\]

by suppressing every remaining degree-two vertex. A mark at a suppressed vertex goes to the side of the resulting edge containing that marked corner. A mark at a surviving vertex goes to the side immediately following its corner in that face's direction. Thus `S` has minimum degree at least three and `eta` is a tuple of side marks, exactly of the old analytic type.

This operation is well defined on isomorphism classes. Subdivision and suppression of an edge band preserve its composed twist. Because `b<=s` and `|E(Gamma)|<=3h+s`, each fixed `h,s` has only finitely many new classes, independent of `K,n,N`. Hence each fixed `(S,eta)` has finitely many new classes over it.

Let the new diagram function count original connected Wick graphs whose mark-preserving reduction is `(Gamma,zeta)`. Define the auxiliary function by

\[
\widehat{\mathfrak F}_{K,S,\eta}(n)
:=\sum_{\substack{[(\Gamma,\zeta)]\\
                   C(\Gamma,\zeta)\simeq(S,\eta)}}
      \mathfrak F_{K,\Gamma,\zeta}(n).
\tag{B1}
\]

The essential statement is that this is exactly the old diagram function:

\[
\widehat{\mathfrak F}_{K,S,\eta}(n)
=\#\{\Upsilon\in\mathscr R_K^{\mathrm{conn}}(n):
       \Upsilon\text{ has full contraction }(S,\eta)\}.
\tag{B2}
\]

Proof: after removing trees, the original graph's maximal degree-two chains have the same high-degree endpoints under either procedure. The new reduction suppresses the unmarked vertices of each chain; `C` suppresses the remaining marked vertices. Their composition replaces exactly the full original chain by the same edge band. Original marks first move to the same root corners under tree collapse. The side of a mark in a chain, or the following side of a high-degree corner, is then the same in both procedures. Therefore full contraction equals `C` composed with the new reduction, including all labeled marks, boundary directions, and twists. The original Wick graphs with one full contraction are partitioned by their unique new reduced classes. Taking cardinalities proves (B1)--(B2).

There is no multiplicity, automorphism factor, or analytic weight in this identity: both sides count the same original marked Wick graphs, once each.

Consequently, at every positive `h`,

\[
\sum_{\substack{[(\Gamma,\zeta)]\\h(\Gamma)=h}}
  \mathfrak F_{K,\Gamma,\zeta}(n)
=\sum_{\substack{[(S,\eta)]\\h(S)=h}}
  \widehat{\mathfrak F}_{K,S,\eta}(n).
\tag{B3}
\]

All powers `N^{-h}` commute with the regrouping because `C` preserves `h`.

## 3. Ready-to-integrate auxiliary definition and proof (TeX)

The following can be placed at the beginning of Section 3, after Section 2 has defined the new reduction and proved its degree bounds. Preserve the manuscript's stable labels when integrating.

```tex
We first group the reduced graphs by suppressing their remaining
degree-two vertices. This gives the graph on which the chain series are
computed.

\begin{definition}[Full contraction]
For a marked reduced graph \((\Gamma,\zeta)\), let
\(C(\Gamma,\zeta)=(S,\eta)\) be obtained by suppressing every degree-two
vertex. A mark at a suppressed vertex is assigned to the side of the new
edge containing its corner. A mark at a surviving vertex is assigned to
the side immediately following its corner in the face direction.
For a fully contracted graph \((S,\eta)\), define
\[
 \widehat{\mathfrak F}_{K,S,\eta}(n)
 :=\sum_{\substack{[(\Gamma,\zeta)]\\
                   C(\Gamma,\zeta)\simeq(S,\eta)}}
       \mathfrak F_{K,\Gamma,\zeta}(n).
\]
\end{definition}

The graph \(S\) has minimum degree at least three. If \(b\) is the number
of degree-two vertices of \(\Gamma\), then
\[
 |E(S)|=|E(\Gamma)|-b,\qquad
 |V(S)|=|V(\Gamma)|-b.
\]
In particular, full contraction preserves \(h\).
The sum in the definition is finite: every graph above \((S,\eta)\)
has \(h(\Gamma)=h(S)\) and at most \(3h(S)+s\) edges.

\begin{proposition}[Grouping by full contraction]
For every fully contracted graph \((S,\eta)\),
\[
 \widehat{\mathfrak F}_{K,S,\eta}(n)
 =\#\{\Upsilon\in\mathscr R_K^{\mathrm{conn}}(n):
          \Upsilon\text{ has full contraction }(S,\eta)\}.
\]
\end{proposition}

\begin{proof}
After the attached trees have been collapsed, the marked reduction
suppresses the unmarked degree-two vertices of each chain. Full
contraction then suppresses its remaining marked degree-two vertices.
Together these operations replace the original chain by one edge,
with the same sides and twist. The original marks first move to the
same root corners. A mark in a chain then has the same side assignment
under either procedure, and a mark at a surviving vertex has the same
following side. Thus full contraction is the composition of the marked
reduction with \(C\). The original ribbon graphs with full contraction
\((S,\eta)\) are therefore partitioned by their marked reductions.
Taking cardinalities proves the identity.
\end{proof}

We now fix \(K\ge1\) and \((S,\eta)\). The local reconstruction below
computes \(\widehat{\mathfrak F}_{K,S,\eta}\).
```

If desired, use `\cong` or an equality of isomorphism classes instead of `\simeq`, following the manuscript's convention. No new analytic lemma is needed by this block.

## 4. How the old reconstruction and estimates transfer

Every old Section 3 reconstruction formula is correct for `S,eta` and the auxiliary function. In particular,

\[
\widehat{\mathfrak F}_{K,S,\eta}(n)
=\sum_{\delta\in\operatorname{Dec}_K(S)}
 \sum_{m\in\Lambda_S(n)}
 \left(\prod_r m_{\eta_r}\right)[\mathbf z^m]H_\delta(\mathbf z).
\tag{B4}
\]

The side factor `prod m_eta` selects all original marks over a fully contracted side. For an individual new `Gamma`, selecting marks can change which subdivision vertices survive and the order or coincidence of marks along a chain. Thus (B4) must not be asserted for each new `Gamma`.

A formal exact individual formula would insert, inside the restoration sum, the number of original mark choices which induce precisely that new `Gamma`. Summing these restricted mark-choice counts over `C^{-1}(S,eta)` gives `prod m_eta`. This observation explains (B4) but is not needed in the manuscript's main proof.

The color-sum lemma, the singular/regular edge splitting, the integral, the Riemann sum, and the fixed-pattern bound all retain their old hypotheses after replacing the old `Gamma,zeta,F` by `S,eta,widehat F`. In particular their edge count is `|E(S)|`, and trivalence is a property of `S`.

Do not substitute a new marked bivalent vertex into the old local color proof. Its cyclic-sign inequality was used for degree `r>=3`; for `r=2` and signs `(+,-)`, the minus-run count is one whereas `r-2=0`. The old minimum-degree hypothesis has real analytic content.

## 5. Correct fixed-graph theorem and main comparison

Keep the stable fixed-diagram theorem label, but give it a title such as “Limit for a fixed fully contracted graph.” Its statement is

\[
N^{-h}\lambda_K^{-p}
\widehat{\mathfrak F}_{K,S,\eta}(n)
=\mathbf1_{\{S\text{ is trivalent}\}}
\frac{I_{S,\eta}(n/a_N)}{(8\pi^{3/2})^h}+o(1),
\tag{B5}
\]

uniformly on the same compact windows and with all original constants and scales unchanged. Equivalently, its left side is the finite sum over all new `Gamma` above this fixed full contraction.

The uniform graph theorem can keep the new functions and new `Gamma` on its left side. Its proof first uses (B3), and then sums the existing estimates over `S` with edge range `h+1<=|E(S)|<=3h`. Both the moderate range and the large-defect tail have exactly the original bounds: this is equality of total counts, not a bound with an extra preimage multiplicity. The direct Wick-pairing tail is also unchanged.

For the final comparison, fix a cutoff `H` and sum (B5) over the finitely many `(S,eta)` with `0<h(S)<H`. These classes do not depend on `K`; continuity of the old integral handles the matched powers. Identity (B3) identifies this sum with the desired new-diagram expansion. The tree/cycle contributions and the tail argument are unchanged. This proves the original main theorem using the newly defined diagram function, without an individual new-diagram limit.

A valid but unnecessary corollary is

\[
0\le N^{-h}\lambda_K^{-p}\mathfrak F_{K,\Gamma,\zeta}(n)
\le C_{\Gamma,U}a_N^{-(3h+b-|E(\Gamma)|)/2}.
\]

It follows by bounding a new fiber by its auxiliary fiber and using the old bound with `|E(S)|=|E(Gamma)|-b`. Therefore a new diagram vanishes if it has a vertex of degree at least four. In the equality case this argument proves boundedness, not individual convergence.

Convergence of a finite nonnegative sum alone does not prove convergence of each summand. For example `(1+sin N)/2` and `(1-sin N)/2` have constant sum. Accordingly, no finer limit claim should be added unless it has a separate proof.

## 6. Section-by-section transfer ledger

| Existing module | Correct revised object | Status and action |
|---|---|---|
| Section 2 reduction and diagram function | New `Gamma` with marked bivalent vertices and corner marks | Change definitions, figure, degree bounds, and exact cumulant expansion |
| Topological index and matrix-size weight | New `Gamma` or `S` | Unchanged because every suppression removes one vertex and one edge |
| Section 3 reconstruction | Auxiliary `S,eta,widehat F` | Insert full-contraction definition and exact finite partition; then preserve reconstruction mathematics |
| Side pointing formula | `widehat F`, not new individual `F_Gamma` | State this distinction once; retain old formula for auxiliary count |
| Section 4 local analysis | Chains and retained vertices of `S` | No analytic change |
| Section 5 color and fixed-graph results | `S` of minimum degree three | Rename relevant object and theorem title; preserve label and constants |
| Section 5 uniform graph bound | Sum of new `F_Gamma` | First regroup exactly over `S`, then use old estimates and old `S` counting range |
| Section 6 finite-cutoff comparison | Finite sum over `S` | State that grouped limits suffice; use exact regrouping to identify desired expansion |
| Abstract and proof outline | Trivalent fully contracted graphs | Avoid saying all contributing new reduced graphs are trivalent |

## 7. Lean interface and minimal additional obligations

The existing formal types are genuinely minimum-degree-three objects. In particular:

- `Ribbon/ActualMapClass.lean`: `ActualMapClass.MarkedMap.minDegree` is `3 <= degree`.
- `Ribbon/TraceReducedCore.lean`: `TraceReducedCore.min_degree`, `edge_bound`, and `markedSide` implement the old fully contracted auxiliary graph.
- `Ribbon/TracePositiveClassFibre.lean`: the original matching is partitioned by the auxiliary classes in edge range `[h+1,3h]`.
- `Ribbon/TraceReducedMarks.lean`: `exists_markedComparison` and `standardCharts_class_eq` prove the fully contracted marked class is independent of reduction choices.
- `Limits/ActualClassCountSum.lean`: the exact auxiliary class sum is assembled from original matching fibers.
- `Main/ActualPositiveCounts.lean`: `positiveDefectCounts` supplies those exact finite counts from the packet equivalence and cardinality theorem; it is not an unfilled hypothesis in the final assembly.
- `Limits/LiteralFixedGraphLimit.lean`, `Limits/ActualFixedGraphComparison.lean`, and `Limits/ReducedGraphDegrees.lean`: the existing analytic limits and degree bounds belong to `S`.

Do not weaken `ActualMapClass.MarkedMap.minDegree` to two, extend its edge range to `3h+s`, or call its old analytic theorems theorems about the new `Gamma`. That would change the established proof contracts.

The existing Lean target for the original trace observable can remain untouched and valid, since it already passes through exactly the auxiliary `S` counts. To formalize the new representation as well, add finite combinatorial objects and bridges, not new asymptotic limits:

1. A new marked-corner map type with all degrees at least two, every bivalent vertex marked, at least one high-degree vertex, and edge count at most `3h+s`.
2. The actual mark-preserving reduction of each positive-defect original matching to this type.
3. A full-contraction map from new classes to the existing `TracePositiveClassFibre.ClassIndex s h`.
4. The commuting identity: the old `classIndex` of a matching equals full contraction of its new class. Existing marked-comparison naturality supplies the comparison with the chosen old extraction, once the new history is composed with complete bivalent suppression.
5. A generic finite fiber-cardinality identity, giving (B1)--(B3).

For finite types `A` of original matchings, `R` of new classes, and `Q` of auxiliary classes, with maps `newClass : A -> R`, `C : R -> Q`, and `oldClass = C o newClass`, the exact needed lemma is

\[
\#\{a:\mathrm{oldClass}(a)=q\}
=\sum_{r:C(r)=q}\#\{a:\mathrm{newClass}(a)=r\}.
\]

It is the cardinality of a sigma decomposition of a fiber, of the same kind already used by `Equiv.sigmaFiberEquiv` in `TracePositiveClassFibre`. All analytic theorems then apply to the right grouped count through the existing auxiliary types.

Status: the new finite bridges above are mathematically derived here but were not implemented or compiled in Lean in this review. A successful existing formal build certifies the original trace theorem through the auxiliary convention; it does not alone certify the newly introduced graph type or its finite reduction map.

## 8. Final audit points

- Keep marked corner incidences through tree collapse and suppression; a vertex-only mark loses the relevant face visit.
- Keep an explicit high-degree vertex condition so the new graph class does not swallow cycle exceptions.
- Use `b`, not automatically `s`, in the exact size identities.
- Use `|E(S)|=|E(Gamma)|-b` inside local estimates, integrals, color cancellation, and singular/regular decompositions.
- Count `S` in the old range `[h+1,3h]` when applying the old enumeration bound.
- Use exact regrouping before the all-graph bound; do not multiply a uniform tail majorant by an uncontrolled refinement count.
- Describe surviving leading terms as having a trivalent full contraction.
- Keep the old fixed-graph limit as a grouped theorem; do not state an individual new-graph limit without new analysis.

Fresh verification: degree identities recomputed directly from the degree sum; exceptional all-bivalent cycles checked; loops, returning chains, repeated vertex visits, twists, and same-face edge sides checked against the definitions; regrouping checked in both directions; main theorem dependencies checked after regrouping; existing Lean type hypotheses and exact-count assembly inspected. This is a local mathematical proof-interface review, not a new whole-manuscript proof audit or a formal build.
