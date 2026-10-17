# Source statement correspondence evidence

36 statements, baseline sha256 55efb77a1562327078c2fad2a3ccd5e3cd84ac0da55973138e6cc72c0bae37ee. Signatures read from actual current source; notes are mapping metadata and are not treated as proof.

## 1.1 Comparison with a real Wishart matrix [main-theorem] baseline line 79

\label{main-theorem}
Let \(K=K_N=o(N)\). For every fixed \(s\geq1\) and \(0<\varepsilon<M<\infty\),
\begin{equation}
\label{main-limit}
\sup_{\substack{n\in\mathbb Z_{>0}^s\\
\varepsilon\leq n_j/a_N\leq M\ (1\leq j\leq s)}}
\left|\mathbb E\prod_{j=1}^sT_{N,K}(n_j)
-\mathbb E\prod_{j=1}^sT_{N,1}(\lfloor c_Kn_j\rfloor)\right|
\longrightarrow0.
\end{equation}

### GinibreProducts.mainTheorem (proof) GinibreProducts/Main/Theorem.lean:18

The first two declarations are unconditional proofs of the comparison and finite-supremum statements. The proposition definition is a secondary specification.

```lean
theorem mainTheorem : MainTheoremStatement :=
```

### GinibreProducts.mainSupremum (proof) GinibreProducts/Main/Theorem.lean:23

Unconditional finite-supremum form.

```lean
theorem mainSupremum : MainSupremumStatement :=
```

### GinibreProducts.MainTheoremStatement (specification) GinibreProducts/Model/Definitions.lean:84

Definition of the target proposition, not a proof declaration.

```lean
def MainTheoremStatement : Prop :=
```

## 2.1 Colored ribbon graphs [colored-ribbon-graph-definition] baseline line 139

\label{colored-ribbon-graph-definition}
A \emph{ribbon graph} is a finite graph embedded in a compact surface whose complementary components are open discs, called \emph{faces}; see Definition~2.1 of \cite{liu2025edge} and Figure~\ref{fig:polygon-gluing}. Its \emph{carrying surface} is closed here, and may be disconnected or nonorientable. For a ribbon graph obtained from trace polygons, each face retains its polygon's label and boundary direction.

A \emph{colored ribbon graph} has vertex colors in \(\{0,\ldots,K\}\). Every color-\(a\) edge joins colors \(a-1\) and \(a\), and its matrix arrow points from \(a-1\) to \(a\). For a graph \(\Upsilon\), write \(V(\Upsilon)\) and \(E(\Upsilon)\) for its vertex and edge sets.

### GinibreProducts.Ribbon.FlagMap (definition) GinibreProducts/Ribbon/Flags.lean:23

The manuscript uses the graph embedded in a surface definition in LZ25, Definition 2.1. FlagMap is the three-involution combinatorial representation of vertex, edge and face incidence and edge gluing data, including twists. traceFiniteOrientedRibbon records the original face boundary directions, and traceVertexLevel gives the vertex colors in Fin (K + 1). These are definition-level combinatorial counterparts; the listed declarations do not classify arbitrary surface embeddings or prove a topological equivalence. The surface may be disconnected or nonorientable. Distinct face sides and corner visits remain distinct even when they lie on the same face or vertex.

```lean
structure FlagMap (Flag : Type*) where
```

### GinibreProducts.Ribbon.traceFiniteOrientedRibbon (definition) GinibreProducts/Ribbon/TracePruning.lean:22

The manuscript uses the graph embedded in a surface definition in LZ25, Definition 2.1. FlagMap is the three-involution combinatorial representation of vertex, edge and face incidence and edge gluing data, including twists. traceFiniteOrientedRibbon records the original face boundary directions, and traceVertexLevel gives the vertex colors in Fin (K + 1). These are definition-level combinatorial counterparts; the listed declarations do not classify arbitrary surface embeddings or prove a topological equivalence. The surface may be disconnected or nonorientable. Distinct face sides and corner visits remain distinct even when they lie on the same face or vertex.

```lean
def traceFiniteOrientedRibbon {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) : FiniteOrientedRibbon :=
```

### GinibreProducts.Ribbon.traceVertexLevel (definition) GinibreProducts/Ribbon/TraceLevels.lean:110

The manuscript uses the graph embedded in a surface definition in LZ25, Definition 2.1. FlagMap is the three-involution combinatorial representation of vertex, edge and face incidence and edge gluing data, including twists. traceFiniteOrientedRibbon records the original face boundary directions, and traceVertexLevel gives the vertex colors in Fin (K + 1). These are definition-level combinatorial counterparts; the listed declarations do not classify arbitrary surface embeddings or prove a topological equivalence. The surface may be disconnected or nonorientable. Distinct face sides and corner visits remain distinct even when they lie on the same face or vertex.

```lean
def traceVertexLevel {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M) :
    (traceFlagMap K n M).Vertex → Fin (K + 1) :=
```

## 2.2 Sides, corners, and marked points [ribbon-boundary-data-definition] baseline line 153

\label{ribbon-boundary-data-definition}
A \emph{half-edge} is an incidence of an edge with one of its endpoints. A vertex's \emph{degree} counts its half-edges, including two for each loop.

A \emph{side} is one of an edge's two occurrences in the face boundaries; these remain distinct on the same face. A \emph{boundary circuit} is the closed walk around a face, read in its orientation. A \emph{corner} lies between consecutive half-edges in the cyclic order at a vertex, or between consecutive sides along a face boundary. Boundary circuits alternate sides and corners, with a separate corner at each visit to a vertex.

A \emph{color-\(K\) corner} is a corner at a color-\(K\) vertex, with adjacent colors \(K-1,K,K-1\) in a trace polygon. Count these corners with their boundary-circuit multiplicity. Face \(r\) has a \emph{marked point} between the \(+\) and \(-\) color-\(K\) edges of its first \(Q_N\)-word.

### GinibreProducts.Ribbon.tracePeakMark (definition) GinibreProducts/Ribbon/TracePeakMark.lean:55

The four quotient relations distinguish half-edges, edge sides, boundary faces, and corner occurrences. cornerEquiv identifies literal cyclic-word corner occurrences, so repeated visits to one vertex remain separate. tracePeakMark is the upper-turn mark of the first Gram block, rather than the level-zero traceFaceMark. tracePeakFaceFiberEquiv identifies eligible peak-corner occurrences on one original trace face with its factor occurrences; it supplies the multiplicity interpretation. These definitions and equivalences cover the named data without equating corners with graph vertices.

```lean
def tracePeakMark {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (j : Fin s) (hK : 0 < K) (hn : 0 < n j) :
    MixedTraceSlots K n × Bool :=
```

### GinibreProducts.Ribbon.FlagMap.halfedgeSetoid (definition) GinibreProducts/Ribbon/Flags.lean:65

The four quotient relations distinguish half-edges, edge sides, boundary faces, and corner occurrences. cornerEquiv identifies literal cyclic-word corner occurrences, so repeated visits to one vertex remain separate. tracePeakMark is the upper-turn mark of the first Gram block, rather than the level-zero traceFaceMark. tracePeakFaceFiberEquiv identifies eligible peak-corner occurrences on one original trace face with its factor occurrences; it supplies the multiplicity interpretation. These definitions and equivalences cover the named data without equating corners with graph vertices.

```lean
def halfedgeSetoid : Setoid α := involutionSetoid M.r2 M.involutive2
```

### GinibreProducts.Ribbon.FlagMap.sideSetoid (definition) GinibreProducts/Ribbon/Flags.lean:64

The four quotient relations distinguish half-edges, edge sides, boundary faces, and corner occurrences. cornerEquiv identifies literal cyclic-word corner occurrences, so repeated visits to one vertex remain separate. tracePeakMark is the upper-turn mark of the first Gram block, rather than the level-zero traceFaceMark. tracePeakFaceFiberEquiv identifies eligible peak-corner occurrences on one original trace face with its factor occurrences; it supplies the multiplicity interpretation. These definitions and equivalences cover the named data without equating corners with graph vertices.

```lean
def sideSetoid : Setoid α := involutionSetoid M.r0 M.involutive0
```

### GinibreProducts.Ribbon.FlagMap.faceSetoid (definition) GinibreProducts/Ribbon/Flags.lean:63

The four quotient relations distinguish half-edges, edge sides, boundary faces, and corner occurrences. cornerEquiv identifies literal cyclic-word corner occurrences, so repeated visits to one vertex remain separate. tracePeakMark is the upper-turn mark of the first Gram block, rather than the level-zero traceFaceMark. tracePeakFaceFiberEquiv identifies eligible peak-corner occurrences on one original trace face with its factor occurrences; it supplies the multiplicity interpretation. These definitions and equivalences cover the named data without equating corners with graph vertices.

```lean
def faceSetoid : Setoid α := twoMoveSetoid M.r0 M.r1
```

### GinibreProducts.Ribbon.FlagMap.cornerSetoid (definition) GinibreProducts/Ribbon/Flags.lean:66

The four quotient relations distinguish half-edges, edge sides, boundary faces, and corner occurrences. cornerEquiv identifies literal cyclic-word corner occurrences, so repeated visits to one vertex remain separate. tracePeakMark is the upper-turn mark of the first Gram block, rather than the level-zero traceFaceMark. tracePeakFaceFiberEquiv identifies eligible peak-corner occurrences on one original trace face with its factor occurrences; it supplies the multiplicity interpretation. These definitions and equivalences cover the named data without equating corners with graph vertices.

```lean
def cornerSetoid : Setoid α := involutionSetoid M.r1 M.involutive1
```

### GinibreProducts.Ribbon.SignedPairing.cornerEquiv (definition) GinibreProducts/Ribbon/FlagCorners.lean:28

The four quotient relations distinguish half-edges, edge sides, boundary faces, and corner occurrences. cornerEquiv identifies literal cyclic-word corner occurrences, so repeated visits to one vertex remain separate. tracePeakMark is the upper-turn mark of the first Gram block, rather than the level-zero traceFaceMark. tracePeakFaceFiberEquiv identifies eligible peak-corner occurrences on one original trace face with its factor occurrences; it supplies the multiplicity interpretation. These definitions and equivalences cover the named data without equating corners with graph vertices.

```lean
def cornerEquiv : (P.flagMap next).Corner ≃ α where
```

### GinibreProducts.Ribbon.RibbonPruningTransport.tracePeakFaceFiberEquiv (definition) GinibreProducts/Ribbon/TracePruning.lean:87

The four quotient relations distinguish half-edges, edge sides, boundary faces, and corner occurrences. cornerEquiv identifies literal cyclic-word corner occurrences, so repeated visits to one vertex remain separate. tracePeakMark is the upper-turn mark of the first Gram block, rather than the level-zero traceFaceMark. tracePeakFaceFiberEquiv identifies eligible peak-corner occurrences on one original trace face with its factor occurrences; it supplies the multiplicity interpretation. These definitions and equivalences cover the named data without equating corners with graph vertices.

```lean
def tracePeakFaceFiberEquiv (h : WickQuotient.traceColorCompatible K n M)
    (j : Fin s) :
    {c : t.TracePeakCorners h //
      traceFlagFaceLabel K n M ((traceFlagMap K n M).cornerFace c.val) = j} ≃
      TraceLevelKCorner K n M h j where
```

## 2.3 Wick expansion [exact-wick-formula] baseline line 180

\label{exact-wick-formula}
\label{connected-wick-cumulant}
One has
\begin{align}
 \mathbb E\prod_{r=1}^s\operatorname{Tr}Q_N^{n_r}
 &=\sum_{\Upsilon\in\mathscr R_K(n)}
 N^{|V(\Upsilon)|-Kp},
 \label{factorization-moment}\\
 \kappa\bigl(\operatorname{Tr}Q_N^{n_1},\ldots,
              \operatorname{Tr}Q_N^{n_s}\bigr)
 &=\sum_{\Upsilon\in\mathscr R_K^{\mathrm{conn}}(n)}
 N^{|V(\Upsilon)|-Kp}.
 \label{connected-cumulant-expansion}
\end{align}

### GinibreProducts.TraceExpansion.mixedTraceMoment_eq_sum_matchings (component) GinibreProducts/Probability/TraceWick.lean:159

The formal model uses spectrally normalized traces. The Wick and quotient identities retain that explicit normalization; the graph-weight identity supplies the Euler exponent. These are separate components of the displayed moment and connected-cumulant formulas.

```lean
theorem mixedTraceMoment_eq_sum_matchings
    {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) :
    mixedTraceMoment N K n =
      (∏ j, ((lambda K)⁻¹ ^ n j *
        (Real.sqrt (N : ℝ))⁻¹ ^ (2 * K * n j))) *
        ∑ labels : MixedTraceLabels N K n,
          mixedTraceClosingDelta N K n labels *
            ∑ M : Probability.PerfectMatching (MixedTraceSlots K n),
              Probability.realCoordinateMatchingWeight
                (mixedTraceCoordinates N K n labels) M := by
```

### GinibreProducts.WickQuotient.mixedTraceMoment_eq_compatible_quotient_sum (component) GinibreProducts/Probability/WickQuotient.lean:310

Compatible matching sum with the exact endpoint-quotient vertex factor.

```lean
theorem mixedTraceMoment_eq_compatible_quotient_sum {s : ℕ}
    (N K : ℕ) (n : Fin s → ℕ) :
    mixedTraceMoment N K n =
      ((lambda K)⁻¹ ^ (∑ j, n j) * (N : ℝ)⁻¹ ^ (K * ∑ j, n j)) *
        ∑ M : {M : Probability.PerfectMatching (MixedTraceSlots K n) //
            traceColorCompatible K n M}, (N : ℝ) ^ traceVertexCount K n M.val := by
```

### GinibreProducts.Ribbon.jointCumulant_eq_connected_graph_defect_sum (component) GinibreProducts/Ribbon/TraceWeight.lean:110

Connected graph formula with explicit spectral normalization and integer defect.

```lean
theorem jointCumulant_eq_connected_graph_defect_sum
    {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (hs : 0 < s) (hN : 0 < N) (hK : 0 < K)
    (hn : ∀ j : Fin s, 0 < n j) :
    Cumulants.jointCumulant
        (Cumulants.traceSubsetMoment N K n) Finset.univ =
      (lambda K)⁻¹ ^ (∑ j : Fin s, n j) *
        ∑ M : Cumulants.CompatibleTraceConnectedMatching K n,
          (N : ℝ) ^ (-(traceGraph K n M.1.1).defect) := by
```

### GinibreProducts.Ribbon.traceGraph_dimensionWeight_eq_zpow (component) GinibreProducts/Ribbon/TraceWeight.lean:28

Converts the original dimension weight into the integer-defect power.

```lean
theorem traceGraph_dimensionWeight_eq_zpow
    {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (hN : 0 < N) (hK : 0 < K) (hn : ∀ j : Fin s, 0 < n j) :
    (N : ℝ)⁻¹ ^ (K * ∑ j : Fin s, n j) *
        (N : ℝ) ^ WickQuotient.traceVertexCount K n M =
      (N : ℝ) ^ (-(traceGraph K n M).defect) := by
```

## 2.4 Okounkov contraction [pruning-suppression-definition] baseline line 221

\label{pruning-suppression-definition}
First collapse the attached trees by repeatedly contracting an edge incident to a degree-one vertex. If the graph is a tree, this leaves a single vertex. If it has exactly one cycle, this leaves that cycle. Set these two cases aside.

In every other case, replace each maximal chain of degree-two vertices by one edge. Its endpoints have degree at least three and may coincide, so loops and multiple edges are allowed. Keep the surface embedding, including its cyclic orders and twists, and the labels and directions of the faces, but forget the colors and internal chain data.

### GinibreProducts.Ribbon.TraceCorePruning (definition) GinibreProducts/Ribbon/TraceCorePruning.lean:20

TraceCorePruning and extract record a sequence of degree-one removals, the remaining graph and the resulting face and corner assignments, under the explicit assumption that the remaining graph is nonempty. LocalSuppressionData and suppress contract a degree-two vertex in the full flag map. RibbonSuppressionTransport and assignedReducedSide carry the side assignment through tree removal and degree-two contraction. These are construction and transport counterparts. The definition declarations alone do not prove independence of every removal order or handle discarding the last isolated vertex of an exceptional tree.

```lean
structure TraceCorePruning {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) where
```

### GinibreProducts.Ribbon.TraceCorePruning.extract (definition) GinibreProducts/Ribbon/TraceCorePruning.lean:59

TraceCorePruning and extract record a sequence of degree-one removals, the remaining graph and the resulting face and corner assignments, under the explicit assumption that the remaining graph is nonempty. LocalSuppressionData and suppress contract a degree-two vertex in the full flag map. RibbonSuppressionTransport and assignedReducedSide carry the side assignment through tree removal and degree-two contraction. These are construction and transport counterparts. The definition declarations alone do not prove independence of every removal order or handle discarding the last isolated vertex of an exceptional tree.

```lean
def extract {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (hconn : (traceGraph K n M).Connected)
    (hcore : (traceGraph K n M).twoCoreVertices.Nonempty)
    (h : WickQuotient.traceColorCompatible K n M) : TraceCorePruning K n M :=
```

### GinibreProducts.Ribbon.FlagMap.LocalSuppressionData (definition) GinibreProducts/Ribbon/FlagSuppression.lean:18

TraceCorePruning and extract record a sequence of degree-one removals, the remaining graph and the resulting face and corner assignments, under the explicit assumption that the remaining graph is nonempty. LocalSuppressionData and suppress contract a degree-two vertex in the full flag map. RibbonSuppressionTransport and assignedReducedSide carry the side assignment through tree removal and degree-two contraction. These are construction and transport counterparts. The definition declarations alone do not prove independence of every removal order or handle discarding the last isolated vertex of an exceptional tree.

```lean
structure LocalSuppressionData where
```

### GinibreProducts.Ribbon.FiniteOrientedRibbon.suppress (definition) GinibreProducts/Ribbon/FlagSuppressionReduction.lean:85

TraceCorePruning and extract record a sequence of degree-one removals, the remaining graph and the resulting face and corner assignments, under the explicit assumption that the remaining graph is nonempty. LocalSuppressionData and suppress contract a degree-two vertex in the full flag map. RibbonSuppressionTransport and assignedReducedSide carry the side assignment through tree removal and degree-two contraction. These are construction and transport counterparts. The definition declarations alone do not prove independence of every removal order or handle discarding the last isolated vertex of an exceptional tree.

```lean
noncomputable def suppress (D : B.map.LocalSuppressionData) : FiniteOrientedRibbon where
```

### GinibreProducts.Ribbon.RibbonSuppressionTransport (definition) GinibreProducts/Ribbon/SuppressionTransport.lean:68

TraceCorePruning and extract record a sequence of degree-one removals, the remaining graph and the resulting face and corner assignments, under the explicit assumption that the remaining graph is nonempty. LocalSuppressionData and suppress contract a degree-two vertex in the full flag map. RibbonSuppressionTransport and assignedReducedSide carry the side assignment through tree removal and degree-two contraction. These are construction and transport counterparts. The definition declarations alone do not prove independence of every removal order or handle discarding the last isolated vertex of an exceptional tree.

```lean
structure RibbonSuppressionTransport (F H : FiniteOrientedRibbon) where
```

### GinibreProducts.Ribbon.RibbonPruningTransport.assignedReducedSide (definition) GinibreProducts/Ribbon/SuppressionTransport.lean:165

TraceCorePruning and extract record a sequence of degree-one removals, the remaining graph and the resulting face and corner assignments, under the explicit assumption that the remaining graph is nonempty. LocalSuppressionData and suppress contract a degree-two vertex in the full flag map. RibbonSuppressionTransport and assignedReducedSide carry the side assignment through tree removal and degree-two contraction. These are construction and transport counterparts. The definition declarations alone do not prove independence of every removal order or handle discarding the last isolated vertex of an exceptional tree.

```lean
def assignedReducedSide (c : F.map.Corner) : J.map.Side :=
```

## 2.5 Reduced and marked reduced ribbon graphs [reduced-diagram-definition] baseline line 245

\label{reduced-diagram-definition}
A \emph{reduced ribbon graph} is a nonempty connected ribbon graph \(\Gamma\) of minimum degree at least three, with vertex set \(V\) and edge set \(E\). It is \emph{trivalent} if every vertex has degree three.

A \emph{marked reduced ribbon graph} is a pair \((\Gamma,\zeta)\), where \(\zeta_r\) marks a point inside one side of face \(r\), up to movement within that side. We also write \(\zeta_r\) for the side. The marked reduction uses the sides assigned by the preceding rule.

### GinibreProducts.Ribbon.ActualMapClass.MarkedMap (definition) GinibreProducts/Ribbon/ActualMapClass.lean:28

This definition concerns the reduced graph and its marked isomorphism class. MarkedMap records vertex and edge counts (the manuscript cardinalities |V| and |E|), connectedness, minimum degree three, and one indexed oriented mark on each face; Classes is its flag-isomorphism quotient. TraceReducedCore records tree removal, degree-two contraction and preservation of the defect. markedSide carries the original marked corner to its assigned side, and exists_standardMarkedClass supplies a corresponding marked representative. The latter is a construction component, rather than a definition of the graph function. The graph function is defined separately at marked-reduction-fibre-definition.

```lean
structure MarkedMap (E s V : ℕ) where
```

### GinibreProducts.Ribbon.ActualMapClass.Classes (definition) GinibreProducts/Ribbon/ActualMapClass.lean:122

This definition concerns the reduced graph and its marked isomorphism class. MarkedMap records vertex and edge counts (the manuscript cardinalities |V| and |E|), connectedness, minimum degree three, and one indexed oriented mark on each face; Classes is its flag-isomorphism quotient. TraceReducedCore records tree removal, degree-two contraction and preservation of the defect. markedSide carries the original marked corner to its assigned side, and exists_standardMarkedClass supplies a corresponding marked representative. The latter is a construction component, rather than a definition of the graph function. The graph function is defined separately at marked-reduction-fibre-definition.

```lean
abbrev Classes (E s V : ℕ) := Quotient (isomorphismSetoid E s V)
```

### GinibreProducts.Ribbon.TraceReducedCore (definition) GinibreProducts/Ribbon/TraceReducedCore.lean:22

This definition concerns the reduced graph and its marked isomorphism class. MarkedMap records vertex and edge counts (the manuscript cardinalities |V| and |E|), connectedness, minimum degree three, and one indexed oriented mark on each face; Classes is its flag-isomorphism quotient. TraceReducedCore records tree removal, degree-two contraction and preservation of the defect. markedSide carries the original marked corner to its assigned side, and exists_standardMarkedClass supplies a corresponding marked representative. The latter is a construction component, rather than a definition of the graph function. The graph function is defined separately at marked-reduction-fibre-definition.

```lean
structure TraceReducedCore {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) where
```

### GinibreProducts.Ribbon.TraceReducedCore.markedSide (definition) GinibreProducts/Ribbon/TraceReducedCore.lean:95

This definition concerns the reduced graph and its marked isomorphism class. MarkedMap records vertex and edge counts (the manuscript cardinalities |V| and |E|), connectedness, minimum degree three, and one indexed oriented mark on each face; Classes is its flag-isomorphism quotient. TraceReducedCore records tree removal, degree-two contraction and preservation of the defect. markedSide carries the original marked corner to its assigned side, and exists_standardMarkedClass supplies a corresponding marked representative. The latter is a construction component, rather than a definition of the graph function. The graph function is defined separately at marked-reduction-fibre-definition.

```lean
def markedSide (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin s) : D.reduced.map.Side :=
```

### GinibreProducts.Ribbon.TraceReducedCore.exists_standardMarkedClass (component) GinibreProducts/Ribbon/TraceReducedCore.lean:152

This definition concerns the reduced graph and its marked isomorphism class. MarkedMap records vertex and edge counts (the manuscript cardinalities |V| and |E|), connectedness, minimum degree three, and one indexed oriented mark on each face; Classes is its flag-isomorphism quotient. TraceReducedCore records tree removal, degree-two contraction and preservation of the defect. markedSide carries the original marked corner to its assigned side, and exists_standardMarkedClass supplies a corresponding marked representative. The latter is a construction component, rather than a definition of the graph function. The graph function is defined separately at marked-reduction-fibre-definition.

```lean
theorem exists_standardMarkedClass (hK : 0 < K) (hn : ∀ j, 0 < n j) (h : ℕ)
    (hdef : (traceGraph K n M).defect = (h : ℤ)) :
    ∃ A : ActualMapClass.MarkedMap D.edgeCount s (D.edgeCount - h),
      ∃ e : FlagIso D.reduced.map A.map,
        ∀ j, e.equiv (D.mark hK hn j) = A.marks j := by
```

## 2.6 Size of a reduced graph [reduced-graph-lemma] baseline line 274

\label{reduced-graph-lemma}
For a reduced graph \(\Gamma\), its integer \(h=|E|-|V|\) is positive, and
\[
 1\leq |V|\leq2h,\qquad h+1\leq |E|\leq3h,\qquad
 3h-|E|=\sum_{v\in V(\Gamma)}(\deg_\Gamma(v)-3).
\]

Thus \(|E|=3h\) exactly for trivalent reduced graphs.

### GinibreProducts.Ribbon.ReducedDegreeData.vertex_le_two_defect (component) GinibreProducts/Ribbon/DegreeBounds.lean:45

The degree inequalities, defect identity, and equality criterion are separate consequences of handshaking. Nonempty-vertex hypotheses appear explicitly in the lower edge bound.

```lean
theorem vertex_le_two_defect : (Fintype.card Vertex : ℤ) ≤ 2 * D.defect := by
```

### GinibreProducts.Ribbon.ReducedDegreeData.edge_le_three_defect (component) GinibreProducts/Ribbon/DegreeBounds.lean:55

Upper edge bound.

```lean
theorem edge_le_three_defect : (D.edgeCount : ℤ) ≤ 3 * D.defect := by
```

### GinibreProducts.Ribbon.ReducedDegreeData.three_defect_sub_edge_eq_sum (component) GinibreProducts/Ribbon/DegreeBounds.lean:61

Exact sum of degree excesses.

```lean
theorem three_defect_sub_edge_eq_sum :
    3 * D.defect - (D.edgeCount : ℤ) = ∑ v, ((D.degree v : ℤ) - 3) := by
```

### GinibreProducts.Ribbon.ReducedDegreeData.defect_add_one_le_edge (component) GinibreProducts/Ribbon/DegreeBounds.lean:81

Lower edge bound for a nonempty reduced graph.

```lean
theorem defect_add_one_le_edge [Nonempty Vertex] : D.defect + 1 ≤ (D.edgeCount : ℤ) := by
```

### GinibreProducts.Ribbon.ReducedDegreeData.edge_eq_three_defect_iff (component) GinibreProducts/Ribbon/DegreeBounds.lean:88

Equality is equivalent to every vertex having degree three.

```lean
theorem edge_eq_three_defect_iff :
    (D.edgeCount : ℤ) = 3 * D.defect ↔ ∀ v, D.degree v = 3 := by
```

## 2.7 Ribbon graph counts [marked-reduction-fibre-definition] baseline line 295

\label{marked-reduction-fibre-definition}
For an integer \(h\geq-1\), let \(\mathfrak F_{K,h}(n)\) count the ribbon graphs in \(\mathscr R_K^{\mathrm{conn}}(n)\) with \(h(\Upsilon)=h\).

For a marked reduced graph \((\Gamma,\zeta)\), let \(\mathfrak F_{K,\Gamma,\zeta}(n)\) count the ribbon graphs in \(\mathscr R_K^{\mathrm{conn}}(n)\) with marked reduction isomorphic to \((\Gamma,\zeta)\), including all compatible colors, chains, trees and original marks. The mark on face \(r\) must be assigned to \(\zeta_r\). The count is zero when no such ribbon graph exists.

### GinibreProducts.Ribbon.TracePositiveClassFibre.Fibre (definition) GinibreProducts/Ribbon/TracePositiveClassFibre.lean:86

connectedGraphDefectCount defines the author's mathfrak F_{K,h}(n) for integer h as the finite number of original compatible connected Wick matchings of that defect. For the marked count mathfrak F_{K,S,zeta}(n), Fibre is the subtype at a fixed positive defect whose actual marked reduced class is the specified ClassIndex; its Nat.card is the count. ClassIndex retains edge count and marked isomorphism class; classIndex transports the original marked corners. The positive-defect construction requires positive s,K,n_j,h and is a counting definition, not an asymptotic claim.

```lean
abbrev Fibre (q : ClassIndex s h) :=
```

### GinibreProducts.Ribbon.connectedGraphDefectCount (definition) GinibreProducts/Ribbon/TraceWeight.lean:136

connectedGraphDefectCount defines the author's mathfrak F_{K,h}(n) for integer h as the finite number of original compatible connected Wick matchings of that defect. For the marked count mathfrak F_{K,S,zeta}(n), Fibre is the subtype at a fixed positive defect whose actual marked reduced class is the specified ClassIndex; its Nat.card is the count. ClassIndex retains edge count and marked isomorphism class; classIndex transports the original marked corners. The positive-defect construction requires positive s,K,n_j,h and is a counting definition, not an asymptotic claim.

```lean
noncomputable def connectedGraphDefectCount {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (h : ℤ) : ℕ :=
```

### GinibreProducts.Ribbon.TracePositiveClassFibre.Matching (definition) GinibreProducts/Ribbon/TracePositiveClassFibre.lean:25

connectedGraphDefectCount defines the author's mathfrak F_{K,h}(n) for integer h as the finite number of original compatible connected Wick matchings of that defect. For the marked count mathfrak F_{K,S,zeta}(n), Fibre is the subtype at a fixed positive defect whose actual marked reduced class is the specified ClassIndex; its Nat.card is the count. ClassIndex retains edge count and marked isomorphism class; classIndex transports the original marked corners. The positive-defect construction requires positive s,K,n_j,h and is a counting definition, not an asymptotic claim.

```lean
abbrev Matching {s : ℕ} (K : ℕ) (n : Fin s → ℕ) (h : ℕ) :=
```

### GinibreProducts.Ribbon.TracePositiveClassFibre.ClassIndex (definition) GinibreProducts/Ribbon/TracePositiveClassFibre.lean:36

connectedGraphDefectCount defines the author's mathfrak F_{K,h}(n) for integer h as the finite number of original compatible connected Wick matchings of that defect. For the marked count mathfrak F_{K,S,zeta}(n), Fibre is the subtype at a fixed positive defect whose actual marked reduced class is the specified ClassIndex; its Nat.card is the count. ClassIndex retains edge count and marked isomorphism class; classIndex transports the original marked corners. The positive-defect construction requires positive s,K,n_j,h and is a counting definition, not an asymptotic claim.

```lean
abbrev ClassIndex (s h : ℕ) := Tails.ModerateActualMapClasses s h
```

### GinibreProducts.Ribbon.TracePositiveClassFibre.classIndex (definition) GinibreProducts/Ribbon/TracePositiveClassFibre.lean:81

connectedGraphDefectCount defines the author's mathfrak F_{K,h}(n) for integer h as the finite number of original compatible connected Wick matchings of that defect. For the marked count mathfrak F_{K,S,zeta}(n), Fibre is the subtype at a fixed positive defect whose actual marked reduced class is the specified ClassIndex; its Nat.card is the count. ClassIndex retains edge count and marked isomorphism class; classIndex transports the original marked corners. The positive-defect construction requires positive s,K,n_j,h and is a counting definition, not an asymptotic claim.

```lean
def classIndex (A : Matching K n h) : ClassIndex s h :=
```

## 2.8 Connected expansion by topological index [marked-reduced-cumulant-expansion] baseline line 302

\label{marked-reduced-cumulant-expansion}
One has
\begin{equation}
 \kappa\bigl(T_{N,K}(n_1),\ldots,T_{N,K}(n_s)\bigr)
 =\lambda_K^{-p}\sum_{h\geq-1}N^{-h}
 \mathfrak F_{K,h}(n).
 \label{normalized-surface-cumulant-expansion}
\end{equation}
The terms \(h=-1\) and \(h=0\) count trees and ribbon graphs with exactly one cycle, respectively. Trees have one face; the single-cycle case has one face when a neighborhood of the cycle is a M\"obius band, and two when it is an annulus. For \(h>0\), group \(\mathfrak F_{K,h}(n)\) by marked reduced graphs \((\Gamma,\zeta)\) with \(|E(\Gamma)|-|V(\Gamma)|=h\); each isomorphism class contributes \(\mathfrak F_{K,\Gamma,\zeta}(n)\). All sums have finite support.

### GinibreProducts.Ribbon.jointCumulant_eq_grouped_graph_defect_sum (component) GinibreProducts/Ribbon/TraceWeight.lean:215

The exact displayed cumulant identity is jointCumulant_eq_grouped_graph_defect_sum, with connectedGraphDefectCount denoted by mathfrak F_{K,h}(n). Its finite integer-defect image is equivalent to h>=-1 because connected defects are bounded below and counts outside the image vanish. The tree/cycle split, graph-weight identities and face theorems provide the exceptional h=-1 and h=0 interpretation. connectedGraphDefectCount_eq_sum_classFibres gives the positive-defect grouping by marked reduced classes. These declarations are separate components of the displayed identity and following geometric classification.

```lean
theorem jointCumulant_eq_grouped_graph_defect_sum
    {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (hs : 0 < s) (hN : 0 < N) (hK : 0 < K)
    (hn : ∀ j : Fin s, 0 < n j) :
    Cumulants.jointCumulant
        (Cumulants.traceSubsetMoment N K n) Finset.univ =
      (lambda K)⁻¹ ^ (∑ j : Fin s, n j) *
        ∑ h ∈ connectedGraphDefectImage K n,
          (connectedGraphDefectCount K n h : ℝ) * (N : ℝ) ^ (-h) := by
```

### GinibreProducts.Ribbon.jointCumulant_eq_tree_cycle_positive_defects (component) GinibreProducts/Ribbon/TraceWeightConnected.lean:67

The exact displayed cumulant identity is jointCumulant_eq_grouped_graph_defect_sum, with connectedGraphDefectCount denoted by mathfrak F_{K,h}(n). Its finite integer-defect image is equivalent to h>=-1 because connected defects are bounded below and counts outside the image vanish. The tree/cycle split, graph-weight identities and face theorems provide the exceptional h=-1 and h=0 interpretation. connectedGraphDefectCount_eq_sum_classFibres gives the positive-defect grouping by marked reduced classes. These declarations are separate components of the displayed identity and following geometric classification.

```lean
theorem jointCumulant_eq_tree_cycle_positive_defects
    {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (hs : 0 < s) (hN : 0 < N) (hK : 0 < K)
    (hn : ∀ j : Fin s, 0 < n j) :
    GinibreProducts.Cumulants.jointCumulant
        (GinibreProducts.Cumulants.traceSubsetMoment N K n) Finset.univ =
      (lambda K)⁻¹ ^ (∑ j : Fin s, n j) *
        ((connectedGraphDefectCount K n (-1) : ℝ) * (N : ℝ) +
          (connectedGraphDefectCount K n 0 : ℝ) +
          ∑ h ∈ (connectedGraphDefectImage K n).filter (fun h => 0 < h),
            (connectedGraphDefectCount K n h : ℝ) * (N : ℝ) ^ (-h)) := by
```

### GinibreProducts.Ribbon.TracePositiveClassFibre.connectedGraphDefectCount_eq_sum_classFibres (component) GinibreProducts/Ribbon/TracePositiveClassFibre.lean:94

The exact displayed cumulant identity is jointCumulant_eq_grouped_graph_defect_sum, with connectedGraphDefectCount denoted by mathfrak F_{K,h}(n). Its finite integer-defect image is equivalent to h>=-1 because connected defects are bounded below and counts outside the image vanish. The tree/cycle split, graph-weight identities and face theorems provide the exceptional h=-1 and h=0 interpretation. connectedGraphDefectCount_eq_sum_classFibres gives the positive-defect grouping by marked reduced classes. These declarations are separate components of the displayed identity and following geometric classification.

```lean
theorem connectedGraphDefectCount_eq_sum_classFibres :
    connectedGraphDefectCount K n (h : ℤ) =
      ∑ q : ClassIndex s h, Nat.card (Fibre hs hK hn hh q) := by
```

### GinibreProducts.Ribbon.traceGraph_dimensionWeight_tree (component) GinibreProducts/Ribbon/TraceWeight.lean:59

The exact displayed cumulant identity is jointCumulant_eq_grouped_graph_defect_sum, with connectedGraphDefectCount denoted by mathfrak F_{K,h}(n). Its finite integer-defect image is equivalent to h>=-1 because connected defects are bounded below and counts outside the image vanish. The tree/cycle split, graph-weight identities and face theorems provide the exceptional h=-1 and h=0 interpretation. connectedGraphDefectCount_eq_sum_classFibres gives the positive-defect grouping by marked reduced classes. These declarations are separate components of the displayed identity and following geometric classification.

```lean
theorem traceGraph_dimensionWeight_tree
    {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (hN : 0 < N) (hK : 0 < K) (hn : ∀ j : Fin s, 0 < n j)
    (htree : (traceGraph K n M).defect = -1) :
    (N : ℝ)⁻¹ ^ (K * ∑ j : Fin s, n j) *
        (N : ℝ) ^ WickQuotient.traceVertexCount K n M = (N : ℝ) := by
```

### GinibreProducts.Ribbon.traceGraph_dimensionWeight_cycle (component) GinibreProducts/Ribbon/TraceWeight.lean:70

The exact displayed cumulant identity is jointCumulant_eq_grouped_graph_defect_sum, with connectedGraphDefectCount denoted by mathfrak F_{K,h}(n). Its finite integer-defect image is equivalent to h>=-1 because connected defects are bounded below and counts outside the image vanish. The tree/cycle split, graph-weight identities and face theorems provide the exceptional h=-1 and h=0 interpretation. connectedGraphDefectCount_eq_sum_classFibres gives the positive-defect grouping by marked reduced classes. These declarations are separate components of the displayed identity and following geometric classification.

```lean
theorem traceGraph_dimensionWeight_cycle
    {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (hN : 0 < N) (hK : 0 < K) (hn : ∀ j : Fin s, 0 < n j)
    (hcycle : (traceGraph K n M).defect = 0) :
    (N : ℝ)⁻¹ ^ (K * ∑ j : Fin s, n j) *
        (N : ℝ) ^ WickQuotient.traceVertexCount K n M = 1 := by
```

### GinibreProducts.Ribbon.traceMatching_defect_neg_one_faces_eq_one (component) GinibreProducts/Ribbon/WickTreeFaceBound.lean:20

The exact displayed cumulant identity is jointCumulant_eq_grouped_graph_defect_sum, with connectedGraphDefectCount denoted by mathfrak F_{K,h}(n). Its finite integer-defect image is equivalent to h>=-1 because connected defects are bounded below and counts outside the image vanish. The tree/cycle split, graph-weight identities and face theorems provide the exceptional h=-1 and h=0 interpretation. connectedGraphDefectCount_eq_sum_classFibres gives the positive-defect grouping by marked reduced classes. These declarations are separate components of the displayed identity and following geometric classification.

```lean
theorem traceMatching_defect_neg_one_faces_eq_one {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (hs : 0 < s) (hK : 0 < K) (hn : ∀ j : Fin s, 0 < n j)
    (hconn : TraceMatchingConnected K n M)
    (hdefect : ((K * ∑ j : Fin s, n j : ℕ) : ℤ) -
      (WickQuotient.traceVertexCount K n M : ℤ) = -1) :
    s = 1 := by
```

### GinibreProducts.Ribbon.FlagMap.degreeTwoCycleFace_card (component) GinibreProducts/Ribbon/CycleFlagModel.lean:526

The exact displayed cumulant identity is jointCumulant_eq_grouped_graph_defect_sum, with connectedGraphDefectCount denoted by mathfrak F_{K,h}(n). Its finite integer-defect image is equivalent to h>=-1 because connected defects are bounded below and counts outside the image vanish. The tree/cycle split, graph-weight identities and face theorems provide the exceptional h=-1 and h=0 interpretation. connectedGraphDefectCount_eq_sum_classFibres gives the positive-defect grouping by marked reduced classes. These declarations are separate components of the displayed identity and following geometric classification.

```lean
theorem degreeTwoCycleFace_card
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : α) :
    Nat.card M.Face = if M.degreeTwoCycleHolonomy root then 1 else 2 := by
```

### GinibreProducts.Ribbon.TraceCorePruning.cycleTraceFace_card (component) GinibreProducts/Ribbon/TraceZeroCore.lean:84

The exact displayed cumulant identity is jointCumulant_eq_grouped_graph_defect_sum, with connectedGraphDefectCount denoted by mathfrak F_{K,h}(n). Its finite integer-defect image is equivalent to h>=-1 because connected defects are bounded below and counts outside the image vanish. The tree/cycle split, graph-weight identities and face theorems provide the exceptional h=-1 and h=0 interpretation. connectedGraphDefectCount_eq_sum_classFibres gives the positive-defect grouping by marked reduced classes. These declarations are separate components of the displayed identity and following geometric classification.

```lean
theorem cycleTraceFace_card (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    Nat.card D.core.map.Face = s := by
```

## 3.1 The tree series [fuss-catalan-tree-series] baseline line 344

\label{fuss-catalan-tree-series}
The same series counts these trees from every starting position in the periodic color word. It is the unique formal power series satisfying
\begin{equation}
 F_K(z)=1+zF_K(z)^{K+1},\qquad F_K(0)=1.
 \label{fuss-catalan-tree-equation}
\end{equation}

For a series \(A(z)\), let \([z^m]A(z)\) denote its coefficient of degree \(m\), with value zero for \(m<0\). Then
\begin{equation}
 [z^m]F_K(z)=\frac{1}{Km+1}\binom{(K+1)m}{m},\qquad m\geq0.
 \label{Fuss-Catalan-coefficients}
\end{equation}

### GinibreProducts.Series.TreeContour.contourSeries_equation (component) GinibreProducts/Series/ContourCounting.lean:43

The grouped manuscript lemma combines phase independence, a literal root cut/glue equation, formal uniqueness, and closed coefficients. The listed sources support these parts separately.

```lean
theorem contourSeries_equation :
    contourSeries K = 1 + X * contourSeries K ^ (K + 1) := by
```

### GinibreProducts.Series.TreeContour.ginibreContour_card_phase_independent (component) GinibreProducts/Series/TreeContour.lean:240

The grouped manuscript lemma combines phase independence, a literal root cut/glue equation, formal uniqueness, and closed coefficients. The listed sources support these parts separately.

```lean
theorem ginibreContour_card_phase_independent (K : ℕ) [NeZero K]
    (phase phase' : ZMod (2 * K)) (m : ℕ) :
    Nat.card (GinibreContour K phase m) = Nat.card (GinibreContour K phase' m) :=
```

### GinibreProducts.Series.TreeContour.contourRootEquiv (component) GinibreProducts/Series/ContourCounting.lean:24

The grouped manuscript lemma combines phase independence, a literal root cut/glue equation, formal uniqueness, and closed coefficients. The listed sources support these parts separately.

```lean
def contourRootEquiv (n : ℕ) :
    GinibreContour K 0 (n + 1) ≃ RawContourForest K n where
```

### GinibreProducts.Series.TreeContour.contourCount_closed (component) GinibreProducts/Series/ContourCounting.lean:67

The grouped manuscript lemma combines phase independence, a literal root cut/glue equation, formal uniqueness, and closed coefficients. The listed sources support these parts separately.

```lean
theorem contourCount_closed (phase : ZMod (2 * K)) (n : ℕ) :
    contourCount K phase n = Nat.choose ((K + 1) * n) n / (K * n + 1) := by
```

### GinibreProducts.fussCatalanSeries_equation_unique (component) GinibreProducts/Series/FussCatalan.lean:83

The grouped manuscript lemma combines phase independence, a literal root cut/glue equation, formal uniqueness, and closed coefficients. The listed sources support these parts separately.

```lean
theorem fussCatalanSeries_equation_unique {R : Type*} [Semiring R]
    (K : ℕ) {f g : PowerSeries R}
    (hf : f = 1 + X * f ^ (K + 1))
    (hg : g = 1 + X * g ^ (K + 1)) : f = g := by
```

## 3.2 Corner passages [corner-passage-definition] baseline line 366

\label{corner-passage-definition}
Read the two steps adjacent to a corner at color \(i\) in its face orientation. The passage is \emph{monotone} if its color triple is \((i-1,i,i+1)\) or \((i+1,i,i-1)\). It is a \emph{lower turn} if the triple is \((i+1,i,i+1)\), and an \emph{upper turn} if it is \((i-1,i,i-1)\).

### GinibreProducts.Ribbon.CornerFactors.Admissible (definition) GinibreProducts/Ribbon/CornerFactors.lean:31

The formal enum is combined with literal vertex-level tests to represent the manuscript's explicit triples. The enum alone does not certify the geometric classification.

```lean
def Admissible (K : ℕ) (c : Corner) : Prop :=
```

### GinibreProducts.Ribbon.CornerFactors.Passage (definition) GinibreProducts/Ribbon/CornerFactors.lean:19

The formal enum is combined with literal vertex-level tests to represent the manuscript's explicit triples. The enum alone does not certify the geometric classification.

```lean
inductive Passage where
```

### GinibreProducts.Ribbon.RibbonColoredContours.LevelData.passage_lower_iff (component) GinibreProducts/Ribbon/RibbonColoredContours.lean:170

The formal enum is combined with literal vertex-level tests to represent the manuscript's explicit triples. The enum alone does not certify the geometric classification.

```lean
theorem passage_lower_iff (a : F.orientation.StartFlag) : D.passage a = .lower ↔
    D.down (D.previous a) = true ∧ D.down a = false := by
```

### GinibreProducts.Ribbon.RibbonColoredContours.LevelData.passage_upper_iff (component) GinibreProducts/Ribbon/RibbonColoredContours.lean:175

The formal enum is combined with literal vertex-level tests to represent the manuscript's explicit triples. The enum alone does not certify the geometric classification.

```lean
theorem passage_upper_iff (a : F.orientation.StartFlag) : D.passage a = .upper ↔
    D.down (D.previous a) = false ∧ D.down a = true := by
```

## 3.3 Corner factors [corner-factor-lemma] baseline line 373

\label{corner-factor-lemma}
The generating function for restoring the trees at a corner is given by
\begin{equation}
\begin{array}{c|c|c}
 \text{passage at color }i&\text{exposed corners}&\text{corner factor}\\
 \hline
 \text{monotone }(1\leq i<K)&1&F_K(z)\\[1mm]
 \text{lower turn }(0\leq i<K)&i+1&F_K(z)^{i+1}\\[1mm]
 \text{upper turn }(1\leq i\leq K)&K-i+1&zF_K(z)^{K-i+1}.
\end{array}
\label{corner-tree-table}
\end{equation}

Here \(z\) counts all color-\(K\) corners in the restored passage, including the original corner when it is already at color \(K\).

### GinibreProducts.Ribbon.CornerFactors.sideFactor_monotone (component) GinibreProducts/Ribbon/CornerFactors.lean:204

The actual partial-contour counting theorem establishes the coefficients of the three cases. The polynomial specializations supply the displayed table, including the upper forced mark. The figure is not part of formal coverage.

```lean
@[simp] theorem sideFactor_monotone (K i : ℕ) (z f : R) :
    sideFactor K z f ⟨i, .monotone⟩ = f := by
```

### GinibreProducts.Ribbon.CornerFactors.sideFactor_lower (component) GinibreProducts/Ribbon/CornerFactors.lean:208

The actual partial-contour counting theorem establishes the coefficients of the three cases. The polynomial specializations supply the displayed table, including the upper forced mark. The figure is not part of formal coverage.

```lean
@[simp] theorem sideFactor_lower (K i : ℕ) (z f : R) :
    sideFactor K z f ⟨i, .lower⟩ = f ^ (i + 1) := by
```

### GinibreProducts.Ribbon.CornerFactors.sideFactor_upper (component) GinibreProducts/Ribbon/CornerFactors.lean:212

The actual partial-contour counting theorem establishes the coefficients of the three cases. The polynomial specializations supply the displayed table, including the upper forced mark. The figure is not part of formal coverage.

```lean
@[simp] theorem sideFactor_upper (K i : ℕ) (z f : R) :
    sideFactor K z f ⟨i, .upper⟩ = z * f ^ (K - i + 1) := by
```

### GinibreProducts.Ribbon.natCard_cornerContourAtPeaks (component) GinibreProducts/Ribbon/BoundaryCornerSeries.lean:48

The actual partial-contour counting theorem establishes the coefficients of the three cases. The polynomial specializations supply the displayed table, including the upper forced mark. The figure is not part of formal coverage.

```lean
theorem natCard_cornerContourAtPeaks (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (c : CornerFactors.Corner) (n : ℕ)
    (hc : CornerFactors.Admissible K c) :
    Nat.card (CornerContourAtPeaks K phase c n) =
      coeff n (CornerFactors.sideFactor K X (fussCatalanSeries K) c) := by
```

## 3.4 Weight of a fixed chain piece [fixed-chain-piece-weight] baseline line 401

\label{fixed-chain-piece-weight}
Fix a chain piece and specify which degree-two vertices it includes. At an included endpoint, use the adjacent step outside the piece to read the full-chain passage. If the included vertices give \(t\) upper turns and \(d\) exposed corners per side, their corner restorations have generating function
\begin{equation}
 (uv)^t\bigl(F_K(u)F_K(v)\bigr)^d.
 \label{tree-generating-function-over-a-piece}
\end{equation}

### GinibreProducts.Ribbon.CornerFactors.pieceFactor_eq_counts (component) GinibreProducts/Ribbon/CornerFactors.lean:238

The displayed product identity is exact for an assigned list of corner occurrences. Its interpretation as actual independent corner restorations uses a separate finite-forest theorem; endpoints must be included or excluded by the list exactly as in the manuscript.

```lean
theorem pieceFactor_eq_counts (K : ℕ) (u v f g : R) (cs : List Corner) :
    pieceFactor K u v f g cs =
      (u * v) ^ upperCount cs * (f * g) ^ exposedCount K cs := by
```

### GinibreProducts.Ribbon.CornerFactors.pieceFactor_eq_sidePieceFactors (component) GinibreProducts/Ribbon/CornerFactors.lean:251

The displayed product identity is exact for an assigned list of corner occurrences. Its interpretation as actual independent corner restorations uses a separate finite-forest theorem; endpoints must be included or excluded by the list exactly as in the manuscript.

```lean
theorem pieceFactor_eq_sidePieceFactors (K : ℕ) (u v f g : R)
    (cs : List Corner) :
    pieceFactor K u v f g cs =
      sidePieceFactor K u f cs * sidePieceFactor K v g cs := by
```

### GinibreProducts.Decorations.LiteralOpenChainCounting.cast_natCard_actualCornerForests_list (component) GinibreProducts/Decorations/LiteralOpenChainCounting.lean:131

The displayed product identity is exact for an assigned list of corner occurrences. Its interpretation as actual independent corner restorations uses a separate finite-forest theorem; endpoints must be included or excluded by the list exactly as in the manuscript.

```lean
theorem cast_natCard_actualCornerForests_list (cs : List Corner)
    (phase : Fin cs.length → Bool → ZMod (2 * K))
    (hc : ∀ c ∈ cs, Admissible K c) (N M : ℕ) :
    (Nat.card (ActualCornerForests K phase (fun a : Fin cs.length => cs[a.val]) N M) : ℝ) =
      bivariateCoeff N M (pieceFactor K bivariateU bivariateV
        (bivariateFussLeft K) (bivariateFussRight K) cs) := by
```

## 3.5 Blocks and their series [chain-block-definition] baseline line 420

\label{chain-block-definition}
Read the colors along a degree-two chain. A \emph{block} is the subchain between two consecutive internal lower turns. If its endpoint colors are \(i,k\in\{0,\ldots,K-1\}\), its color sequence has the form
\[
 i,i+1,\ldots,j-1,j,j-1,\ldots,k+1,k,
 \qquad \max\{i,k\}<j\leq K.
\]
Define \(B_{ik}(u,v)\) to be the generating function for these blocks and their corner restorations, excluding the corners at both lower endpoints. Put \(\mathsf B_K=(B_{ik})_{0\leq i,k<K}\).

### GinibreProducts.Decorations.literalBlockKernel (definition) GinibreProducts/Decorations/TerminalColorIndex.lean:91

The manuscript gives the explicit valley-free color sequence with both endpoint corners omitted. Lean separates the allowed upper-color subtype, literal interior corner list and summed polynomial.

```lean
def literalBlockKernel {K : ℕ} (i k : Fin K) (u v f g : R) : R :=
```

### GinibreProducts.Decorations.LiteralBlockUpper (definition) GinibreProducts/Decorations/TerminalColorIndex.lean:45

The manuscript gives the explicit valley-free color sequence with both endpoint corners omitted. Lean separates the allowed upper-color subtype, literal interior corner list and summed polynomial.

```lean
abbrev LiteralBlockUpper (K : ℕ) (i k : Fin K) :=
```

### GinibreProducts.Ribbon.CornerFactors.blockCorners (definition) GinibreProducts/Ribbon/CornerFactors.lean:102

The manuscript gives the explicit valley-free color sequence with both endpoint corners omitted. Lean separates the allowed upper-color subtype, literal interior corner list and summed polynomial.

```lean
def blockCorners (i j k : ℕ) : List Corner :=
```

## 3.6 The block series [chain-block-series] baseline line 432

\label{chain-block-series}
For \(0\leq i,k<K\),
\begin{equation}
 B_{ik}(u,v)=\sum_{j=\max\{i,k\}+1}^K
       uv\bigl(F_K(u)F_K(v)\bigr)^{K+j-i-k-1}.
 \label{block-preimage-series}
\end{equation}

### GinibreProducts.Decorations.literalBlockKernel_eq_chainBlockMatrix (component) GinibreProducts/Decorations/TerminalColorIndex.lean:97

The interior exponent and upper-color sum are supported separately. The matrix bridge uses reversed Fin K indices, while the manuscript keeps actual lower colors here.

```lean
theorem literalBlockKernel_eq_chainBlockMatrix {K : ℕ} (i k : Fin K)
    (u v f g : R) :
    literalBlockKernel i k u v f g =
      chainBlockMatrix K (u * v) (f * g)
        (lowerColorChainEquiv K i) (lowerColorChainEquiv K k) := by
```

### GinibreProducts.Ribbon.CornerFactors.block_factor (component) GinibreProducts/Ribbon/CornerFactors.lean:260

The interior exponent and upper-color sum are supported separately. The matrix bridge uses reversed Fin K indices, while the manuscript keeps actual lower colors here.

```lean
theorem block_factor {K i j k : ℕ} (hi : i < j) (hk : k < j) (hj : j ≤ K)
    (u v f g : R) :
    pieceFactor K u v f g (blockCorners i j k) =
      u * v * (f * g) ^ (K + j - i - k - 1) := by
```

## 3.7 Joining lower turns and the chain matrix [chain-matrix-definition] baseline line 451

\label{chain-matrix-definition}
The matrix for a lower turn joining two block interiors is
\begin{equation}
 \mathsf D_K(u,v)=\operatorname{diag}
       \bigl((F_K(u)F_K(v))^{i+1}:0\leq i<K\bigr).
 \label{lower-turning-generating-matrix}
\end{equation}

Let \((\mathsf M_K)_{ik}\) be the generating sum over all nonempty block sequences with exterior lower colors \(i,k\), including the joining lower turns but excluding the two exterior lower-turn corners.

### GinibreProducts.Decorations.literalLowerTurn_eq_chainTurningMatrix (component) GinibreProducts/Decorations/TerminalColorIndex.lean:132

The manuscript uses actual lower-color indices. Lean's chainTurningMatrix and chainBlockMatrix use reversed zero-based index K-i-1. The formal chain excludes both exterior turning corners.

```lean
theorem literalLowerTurn_eq_chainTurningMatrix {K : ℕ} (i : Fin K)
    (u v f g : R) :
    pairFactor K u v f g ⟨i.val, .lower⟩ =
      chainTurningMatrix K (f * g)
        (lowerColorChainEquiv K i) (lowerColorChainEquiv K i) := by
```

### GinibreProducts.matrixFormalBlockChain (definition) GinibreProducts/Series/ChainMatrix.lean:124

The manuscript uses actual lower-color indices. Lean's chainTurningMatrix and chainBlockMatrix use reversed zero-based index K-i-1. The formal chain excludes both exterior turning corners.

```lean
def matrixFormalBlockChain (B D : Matrix ι ι (PowerSeries A)) :
    Matrix ι ι (PowerSeries A) :=
```

### GinibreProducts.Decorations.LiteralMiddleChain (definition) GinibreProducts/Decorations/LiteralOpenChainCoding.lean:43

The manuscript uses actual lower-color indices. Lean's chainTurningMatrix and chainBlockMatrix use reversed zero-based index K-i-1. The formal chain excludes both exterior turning corners.

```lean
structure LiteralMiddleChain (K : ℕ) (i j : Fin K) where
```

## 3.8 The chain-matrix identity [chain-matrix-geometric-identity] baseline line 463

\label{chain-matrix-geometric-identity}
The generating sum in Definition~\ref{chain-matrix-definition} is coefficientwise finite and satisfies
\begin{equation}
 \mathsf M_K(u,v)
 =\sum_{L\geq1}\mathsf B_K(\mathsf D_K\mathsf B_K)^{L-1}
 =\mathsf B_K(I-\mathsf D_K\mathsf B_K)^{-1},
 \label{chain-matrix-geometric-series}
\end{equation}

where \(I\) is the \(K\times K\) identity matrix and the inverse is taken in formal power series. The arguments \((u,v)\) on the right are suppressed.

### GinibreProducts.matrixFormalBlockChain_eq_mul_inverse (component) GinibreProducts/Series/ChainMatrix.lean:725

The formal inverse and finite coefficient cutoff are proved algebraically. The enumerative path sum is a separate literal-middle theorem. The manuscript combines them and states the stronger bidegree observation that L blocks require u-degree and v-degree at least L.

```lean
theorem matrixFormalBlockChain_eq_mul_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B D : Matrix ι ι (PowerSeries A))
    (hB : ∀ i j, PowerSeries.constantCoeff (B i j) = 0) :
    matrixFormalBlockChain B D = B * (1 - D * B)⁻¹ := by
```

### GinibreProducts.Decorations.LiteralMiddleChainSeries.sum_middleChoices_pieceFactor (component) GinibreProducts/Decorations/LiteralMiddleChainSeries.lean:190

The formal inverse and finite coefficient cutoff are proved algebraically. The enumerative path sum is a separate literal-middle theorem. The manuscript combines them and states the stronger bidegree observation that L blocks require u-degree and v-degree at least L.

```lean
theorem sum_middleChoices_pieceFactor {K : ℕ} (u v f g : R) (n : ℕ) (i j : Fin K) :
    (∑ q : MiddleChoices K i j n, pieceFactor K u v f g (middleOfChoice q).corners) =
      (chainBlockMatrix K (u * v) (f * g) *
        (chainTurningMatrix K (f * g) * chainBlockMatrix K (u * v) (f * g)) ^ n)
          (lowerColorChainEquiv K i) (lowerColorChainEquiv K j) := by
```

### GinibreProducts.Decorations.LiteralMiddleChainSeries.bivariateCoeff_prefix_fussChain (component) GinibreProducts/Decorations/LiteralMiddleChainSeries.lean:280

The formal inverse and finite coefficient cutoff are proved algebraically. The enumerative path sum is a separate literal-middle theorem. The manuscript combines them and states the stronger bidegree observation that L blocks require u-degree and v-degree at least L.

```lean
theorem bivariateCoeff_prefix_fussChain {R : Type*} [CommRing R]
    (K N M : ℕ) (i j : Fin K) (P : BivariateSeries R) :
    bivariateCoeff N M (P * bivariateFussChain K
      (lowerColorChainEquiv K i) (lowerColorChainEquiv K j)) =
      ∑ n : Fin (N + 1), bivariateCoeff N M
        (P * ∑ q : MiddleChoices K i j n.val,
          pieceFactor K bivariateU bivariateV (bivariateFussLeft K) (bivariateFussRight K)
            (middleOfChoice q).corners) := by
```

### GinibreProducts.coeff_matrixGeometricSeries_eq_sum_range_of_le (component) GinibreProducts/Series/MatrixGeometric.lean:83

The formal inverse and finite coefficient cutoff are proved algebraically. The enumerative path sum is a separate literal-middle theorem. The manuscript combines them and states the stronger bidegree observation that L blocks require u-degree and v-degree at least L.

```lean
theorem coeff_matrixGeometricSeries_eq_sum_range_of_le
    (A : Matrix ι ι (PowerSeries R))
    (hA : ∀ i j, PowerSeries.constantCoeff (A i j) = 0)
    (q n : ℕ) (hqn : q ≤ n) (i j : ι) :
    PowerSeries.coeff q (matrixGeometricSeries A i j) =
      PowerSeries.coeff q ((∑ k ∈ Finset.range (n + 1), A ^ k) i j) := by
```

## 3.9 Edge decorations [edge-decoration-definition] baseline line 495

\label{edge-decoration-definition}
An \emph{edge decoration} \(\delta_e\) records the following chain data; see Figure~\ref{fig:chain-decoration}.
\begin{itemize}
\item If the chain has at least two internal lower turns, record the end chains \(\delta_x,\delta_y\) from \(x,y\) to the first internal lower turn seen from each end. Write \(i_x,i_y\in\{0,\ldots,K-1\}\) for their terminal colors. The middle is a nonempty block sequence between these colors.
\item Otherwise, record the whole nonempty chain, called a \emph{direct chain}.
\end{itemize}
In both cases, record the colors and edge identifications, without attached trees. Let \(G_{\delta_e}(u,v)\) count the full chains and internal corner restorations with these data, excluding the two retained-vertex corners.

### GinibreProducts.Decorations.MixedEdgeData (definition) GinibreProducts/Decorations/MixedEdgeWeights.lean:32

The data specify either a nonempty direct chain or two nonempty end chains with a reserved nonempty middle. Edge gluing data, face boundaries and the two distinct sides belong to the fixed embedded graph, rather than an extra scalar edge datum in the listed Lean code.

```lean
abbrev MixedEdgeData (K : ℕ) (x y : Fin (K + 1)) (a b direct : Bool) :=
```

### GinibreProducts.Decorations.LiteralOpenChainCoding.endpointWordsDataEquiv (definition) GinibreProducts/Decorations/LiteralOpenChainCoding.lean:779

The data specify either a nonempty direct chain or two nonempty end chains with a reserved nonempty middle. Edge gluing data, face boundaries and the two distinct sides belong to the fixed embedded graph, rather than an extra scalar edge datum in the listed Lean code.

```lean
def endpointWordsDataEquiv (x y : Fin (K + 1)) (a b : Bool) :
    PositiveEndpointUnitWords K x y a b ≃
      DirectChainData K x y a b ⊕ ExteriorChainData K x y a b :=
```

### GinibreProducts.Decorations.LiteralEndColors (definition) GinibreProducts/Decorations/LiteralOpenChainCoding.lean:24

The data specify either a nonempty direct chain or two nonempty end chains with a reserved nonempty middle. Edge gluing data, face boundaries and the two distinct sides belong to the fixed embedded graph, rather than an extra scalar edge datum in the listed Lean code.

```lean
structure LiteralEndColors (K : ℕ) (c : Fin (K + 1)) where
```

## 3.10 The decorated-edge series [decorated-edge-series-lemma] baseline line 527

\label{decorated-edge-series-lemma}
For an edge decoration \(\delta_e\),
\begin{equation}
 G_{\delta_e}(u,v)=
 \begin{cases}
 L_{\delta_x}(u,v)(\mathsf M_K(u,v))_{i_xi_y}
                    R_{\delta_y}(u,v),&\text{with a block sequence},\\[1mm]
 (uv)^t(fg)^d,&\text{for a direct chain},
 \end{cases}
 \label{decorated-edge-preimage-series}
\end{equation}

where \(t\) and \(d\) count the internal upper turns and exposed corners per side of the recorded direct chain. A single-edge direct chain has weight one.

### GinibreProducts.Ribbon.CornerFactors.decreasingEnd_factor (component) GinibreProducts/Ribbon/CornerFactors.lean:267

The generic actual-open-chain theorem counts the middle after arbitrary finite before/after corner lists, so it can be specialized to the manuscript's end-only prefixes. Specialized literal edge theorems often include retained corner factors; those must be removed or regrouped when linking to G_delta, which excludes them.

```lean
theorem decreasingEnd_factor {K c i : ℕ} (hi : i < c) (u v f g : R) :
    pieceFactor K u v f g (decreasingEndCorners c i) = (f * g) ^ c := by
```

### GinibreProducts.Ribbon.CornerFactors.increasingEnd_factor (component) GinibreProducts/Ribbon/CornerFactors.lean:273

The generic actual-open-chain theorem counts the middle after arbitrary finite before/after corner lists, so it can be specialized to the manuscript's end-only prefixes. Specialized literal edge theorems often include retained corner factors; those must be removed or regrouped when linking to G_delta, which excludes them.

```lean
theorem increasingEnd_factor {K c j i : ℕ}
    (hc : c < j) (hi : i < j) (hj : j ≤ K) (u v f g : R) :
    pieceFactor K u v f g (increasingEndCorners c j i) =
      u * v * (f * g) ^ (K + j - c) := by
```

### GinibreProducts.Decorations.LiteralOpenChainCounting.cast_natCard_actualCornerForests_list (component) GinibreProducts/Decorations/LiteralOpenChainCounting.lean:131

The generic actual-open-chain theorem counts the middle after arbitrary finite before/after corner lists, so it can be specialized to the manuscript's end-only prefixes. Specialized literal edge theorems often include retained corner factors; those must be removed or regrouped when linking to G_delta, which excludes them.

```lean
theorem cast_natCard_actualCornerForests_list (cs : List Corner)
    (phase : Fin cs.length → Bool → ZMod (2 * K))
    (hc : ∀ c ∈ cs, Admissible K c) (N M : ℕ) :
    (Nat.card (ActualCornerForests K phase (fun a : Fin cs.length => cs[a.val]) N M) : ℝ) =
      bivariateCoeff N M (pieceFactor K bivariateU bivariateV
        (bivariateFussLeft K) (bivariateFussRight K) cs) := by
```

### GinibreProducts.Decorations.LiteralOpenChainCounting.cast_natCard_middleForestFamily (component) GinibreProducts/Decorations/LiteralOpenChainCounting.lean:630

The generic actual-open-chain theorem counts the middle after arbitrary finite before/after corner lists, so it can be specialized to the manuscript's end-only prefixes. Specialized literal edge theorems often include retained corner factors; those must be removed or regrouped when linking to G_delta, which excludes them.

```lean
theorem cast_natCard_middleForestFamily {i j : Fin K} (before after : Bool → List Corner)
    (phase : OpenChainPhases K i j before after)
    (hb : ∀ s c, c ∈ before s → Admissible K c)
    (ha : ∀ s c, c ∈ after s → Admissible K c) (N M : ℕ) :
    (Nat.card (Σ d : LiteralMiddleChain K i j,
      ActualFixedMiddleForests K before after phase d N M) : ℝ) =
      bivariateCoeff N M (openChainPrefix K before after *
        bivariateFussChain K (lowerColorChainEquiv K i) (lowerColorChainEquiv K j)) := by
```

## 3.11 Compatible decorations [compatible-decoration-definition] baseline line 556

\label{compatible-decoration-definition}
An \emph{\(\Gamma\)-decoration} is a choice \(\delta=(\delta_e:e\in E(\Gamma))\) of edge decorations such that:
\begin{itemize}
\item all half-edges at a retained vertex specify the same vertex color;
\item their first steps, in the cyclic order of \(\Gamma\), specify the corner passages;
\item the edge identifications agree with those of \(\Gamma\), including its labeled oriented boundary circuits.
\end{itemize}
Treat the two half-edges of a loop separately. Write \(\operatorname{Dec}_K(\Gamma)\) for the compatible decorations. They contain neither corner restorations nor original face marks.

### GinibreProducts.Decorations.MixedGraphDecoration (definition) GinibreProducts/Decorations/MixedGraphWeights.lean:50

The formal graph decoration records common vertex colors, outward signs and compatible data on each edge. The fixed embedded graph retains the cyclic orders, edge gluing data including twists, and the incidence of each side with its face. The two sides remain distinct even when they have the same face.

```lean
abbrev MixedGraphDecoration (K : ℕ) (mode : P.Pair → Bool) :=
```

### GinibreProducts.Decorations.FaceCompatibleCornerOwnership (definition) GinibreProducts/Decorations/GraphFaceCoefficientEnvelope.lean:32

Corner-to-side ownership with the required face compatibility.

```lean
structure FaceCompatibleCornerOwnership (d : Face → ℕ)
    (S : Estimates.SideIncidence (Edge := P.Pair) d)
```

### GinibreProducts.Decorations.MixedGraphEdgeData (definition) GinibreProducts/Decorations/MixedGraphWeights.lean:43

The formal graph decoration records common vertex colors, outward signs and compatible data on each edge. The fixed embedded graph retains the cyclic orders, edge gluing data including twists, and the incidence of each side with its face. The two sides remain distinct even when they have the same face.

```lean
abbrev MixedGraphEdgeData (K : ℕ) (mode : P.Pair → Bool)
    (colors : P.RotationOrbit → Fin (K + 1)) (sign : Dart → Bool) :=
```

## 3.12 The decorated-graph series [decorated-graph-series-lemma] baseline line 569

\label{decorated-graph-series-lemma}
Assign to each side \(\sigma\) the retained-vertex corner immediately preceding it in the face orientation. Let \(d_\sigma\) be its number of exposed corners in \eqref{corner-tree-table}, and put \(t_\sigma=1\) for an upper turn and zero otherwise. Then
\begin{equation}
 H_\delta(\mathbf z)
 =\prod_\sigma z_\sigma^{t_\sigma}F_K(z_\sigma)^{d_\sigma}
  \prod_{e\in E(\Gamma)}G_{\delta_e}(z_e^u,z_e^v).
 \label{unmarked-reconstruction-product}
\end{equation}

### GinibreProducts.Decorations.graphLiteralFullEdgeSeries (definition) GinibreProducts/Limits/LiteralFullSeries.lean:46

The manuscript places every retained corner in a separate side product. The source folds each such corner into its uniquely owned edge-side prefix. The fixed-decoration per-edge count and finite product assembly support the same regrouped coefficient identity; no single declaration literally states the manuscript's multivariable H_delta formula.

```lean
def graphLiteralFullEdgeSeries {K : ℕ}
    (colors : P.RotationOrbit → Fin (K + 1)) (sign : Dart → Bool) (e : P.Pair) :
    (direct : Bool) → MixedEdgeData K (mixedGraphEndpointColor P colors e false)
      (mixedGraphEndpointColor P colors e true)
      (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)) direct →
        BivariateSeries ℝ
  | false, q => (graphLiteralBlock P cornerOwner colors sign e q).fullSeries
  | true, q => (graphLiteralDirect P cornerOwner colors sign e q).series

omit [Fintype Dart] [Fintype P.RotationOrbit] [Fintype P.Pair] [DecidableEq P.Pair] [Fintype P.flagMap.Corner] in
/-- The local exact split treats a direct word only as a regular edge. -/
theorem graphLiteralFullEdgeSeries_weightedTerm {K : ℕ}
    (colors : P.RotationOrbit → Fin (K + 1)) (sign : Dart → Bool)
    (e : P.Pair) (direct : Bool)
    (q : MixedEdgeData K (mixedGraphEndpointColor P colors e false)
      (mixedGraphEndpointColor P colors e true)
      (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)) direct)
    (p : ℕ × ℕ) :
    bivariateWeightedTerm (rho K)
      (graphLiteralFullEdgeSeries P cornerOwner colors sign e direct q) p =
      bivariateWeightedTerm (rho K)
        (graphLiteralEdgeSeries P cornerOwner colors sign e true direct q) p +
      if direct then 0 else bivariateWeightedTerm (rho K)
        (graphLiteralEdgeSeries P cornerOwner colors sign e false direct q) p := by
```

### GinibreProducts.Ribbon.PositiveTracePacket.cast_natCard_codedEdgeForests (component) GinibreProducts/Ribbon/PositiveTraceCodedPacketForests.lean:175

The manuscript places every retained corner in a separate side product. The source folds each such corner into its uniquely owned edge-side prefix. The fixed-decoration per-edge count and finite product assembly support the same regrouped coefficient identity; no single declaration literally states the manuscript's multivariable H_delta formula.

```lean
theorem cast_natCard_codedEdgeForests (hs : 0 < s)
    (m : LiteralSideCounts (markedSideData q).d n) (mode : (P).Pair → Bool)
    (δ : MixedGraphDecoration P K mode) (e : (P).Pair) :
    (Nat.card (codedEdgeForests m mode δ e) : ℝ) =
      bivariateCoeff (m.val ((S).sides (e, false))) (m.val ((S).sides (e, true)))
        (graphLiteralFullEdgeSeries P C δ.1 δ.2.1 e (mode e) (δ.2.2 e)) := by
```

### GinibreProducts.Ribbon.PositiveTracePacket.cast_natCard_assembledForests (component) GinibreProducts/Ribbon/PositiveTracePacketCounting.lean:55

The manuscript places every retained corner in a separate side product. The source folds each such corner into its uniquely owned edge-side prefix. The fixed-decoration per-edge count and finite product assembly support the same regrouped coefficient identity; no single declaration literally states the manuscript's multivariable H_delta formula.

```lean
theorem cast_natCard_assembledForests (hs : 0 < s)
    (m : LiteralSideCounts (markedSideData q).d n) :
    (Nat.card (assembledForests (q := q) (n := n) (K := K) m) : ℝ) =
```

## 3.13 The reconstruction formula [exact-reconstruction] baseline line 595

\label{exact-reconstruction}
\label{marked-side-pointing-identity}
For every marked reduced graph \((\Gamma,\zeta)\) and \(n\in\mathbb Z_{>0}^s\), the graph function from Definition~\ref{marked-reduction-fibre-definition} is
\begin{equation}
 \mathfrak F_{K,\Gamma,\zeta}(n)
 =\sum_{\delta\in\operatorname{Dec}_K(\Gamma)}
    \sum_{m\in\Lambda_\Gamma(n)}
      \left(\prod_{r=1}^s m_{\zeta_r}\right)
      [\mathbf z^m]H_\delta(\mathbf z).
 \label{exact-marked-coefficients}
\end{equation}

### GinibreProducts.Limits.literalUnsplitGraphCount (definition) GinibreProducts/Limits/LiteralFullSeries.lean:216

The existing proposition is retained and made explicitly raw. Full correspondence combines the original fibre-to-presentation equivalence, packet equivalence, and exact unweighted packet count. Use literalUnsplitGraphCount, not a normalized graph-sector identity, as the count endpoint.

```lean
def literalUnsplitGraphCount (K : ℕ) (d n : Face → ℕ)
    (S : SideIncidence (Edge := P.Pair) d) : ℝ :=
```

### GinibreProducts.Ribbon.TracePositiveClassFibre.presentedMatchingEquiv (component) GinibreProducts/Ribbon/TraceClassFibrePresentation.lean:115

Actual original class fibre is equivalent to its presented matching carrier, preserving the original matching. The unique representative chart adds no automorphism multiplicity.

```lean
def presentedMatchingEquiv (q : ClassIndex s h) :
    Fibre hs hK hn hh q ≃ PresentedMatching hs hK hn hh q where
```

### GinibreProducts.Ribbon.TracePositiveClassFibre.presentedMatchingEquivPacketAt (component) GinibreProducts/Ribbon/TracePositivePacketEquiv.lean:160

The reconstruction is composed of the actual original-matching/packet equivalence and the packet coefficient-cardinality theorem. The literal unsplit count supplies the side lattice and marking factors; its normalization is a separate proved identity.

```lean
def presentedMatchingEquivPacketAt :
    PresentedMatching hs hK hn hh q ≃ PositiveTracePacket.PacketAt hs q.2 K n where
```

### GinibreProducts.Ribbon.PositiveTracePacket.natCard_packetAt_eq_literalUnsplitGraphCount (component) GinibreProducts/Ribbon/PositiveTracePacketCounting.lean:124

The existing proposition is retained and made explicitly raw. Full correspondence combines the original fibre-to-presentation equivalence, packet equivalence, and exact unweighted packet count. Use literalUnsplitGraphCount, not a normalized graph-sector identity, as the count endpoint.

```lean
theorem natCard_packetAt_eq_literalUnsplitGraphCount {s h K : ℕ} [NeZero K] {n : Fin s → ℕ}
    (hs : 0 < s) (hK : 0 < K) (_hn : ∀ j, 0 < n j)
    (q : TracePositiveClassFibre.ClassIndex s h) :
    letI : Fintype (Limits.ActualModerateGraphSum.presentation q.2).RotationOrbit :=
```

### GinibreProducts.ActualPositiveCounts.positiveDefectCounts (component) GinibreProducts/Main/ActualPositiveCounts.lean:21

Unconditional supplier of that exact original positive-defect count identity.

```lean
def positiveDefectCounts (s : ℕ) (hs : 0 < s) :
    ExactCountReduction.PositiveDefectCounts s :=
```

### GinibreProducts.Ribbon.TracePositiveClassFibre.card_fibre_eq_card_presented (component) GinibreProducts/Ribbon/TraceClassFibrePresentation.lean:126

The existing proposition is retained and made explicitly raw. Full correspondence combines the original fibre-to-presentation equivalence, packet equivalence, and exact unweighted packet count. Use literalUnsplitGraphCount, not a normalized graph-sector identity, as the count endpoint.

```lean
theorem card_fibre_eq_card_presented (q : ClassIndex s h) :
    Nat.card (Fibre hs hK hn hh q) =
      Nat.card (PresentedMatching hs hK hn hh q) :=
```

### GinibreProducts.Ribbon.TracePositiveClassFibre.natCard_presentedMatching_eq_packetAt (component) GinibreProducts/Ribbon/TracePositivePacketEquiv.lean:167

The existing proposition is retained and made explicitly raw. Full correspondence combines the original fibre-to-presentation equivalence, packet equivalence, and exact unweighted packet count. Use literalUnsplitGraphCount, not a normalized graph-sector identity, as the count endpoint.

```lean
theorem natCard_presentedMatching_eq_packetAt :
    Nat.card (PresentedMatching hs hK hn hh q) =
      Nat.card (PositiveTracePacket.PacketAt hs q.2 K n) :=
```

## 4.1 Coefficients of the chain matrix [chain-coefficient-bounds] baseline line 633

\label{chain-coefficient-bounds}
The chain matrix has a split
\[
 \mathsf M_K=\mathsf M_K^{\mathrm{sing}}+\mathsf M_K^{\mathrm{reg}}
\]
into matrices of series with nonnegative coefficients. Uniformly for \(K\geq1\), \(0\leq i,j<K\), and integers \(m_u,m_v\geq0\),
\begin{align}
\rho_K^{m_u+m_v}[u^{m_u}v^{m_v}](\mathsf M_K^{\mathrm{sing}})_{ij}(u,v)
&\leq\frac{C(K-i)(K-j)\tau_K^{-i-j}}
{(K+1)^3(m_u+m_v+1)^{3/2}},
\label{singular-entry-bound}\\
\rho_K^{m_u+m_v}[u^{m_u}v^{m_v}](\mathsf M_K^{\mathrm{reg}})_{ij}(u,v)
&\leq\frac{C\min\{K-i,K-j\}\tau_K^{-i-j-1}}
{(K+1)^2(m_u+1)^{3/2}(m_v+1)^{3/2}}.
\label{regular-entry-bound}
\end{align}

As \(\min\{m_u,m_v\}\to\infty\),
\begin{equation}
\begin{split}
&\rho_K^{m_u+m_v}[u^{m_u}v^{m_v}](\mathsf M_K^{\mathrm{sing}})_{ij}(u,v)\\
&\quad=\frac{(K-i)(K-j)\tau_K^{-i-j}}{(K+1)^2}
\frac{\sqrt K}{\sqrt{2\pi}\,(K+1)^{3/2}(m_u+m_v)^{3/2}}(1+o(1)),
\end{split}
\label{singular-entry-asymptotic}
\end{equation}

uniformly in \(i,j,K\). The split is specified in Section~\ref{chain-kernel-analysis}.

### GinibreProducts.bivariateFussRegular_coefficient_bound_all (component) GinibreProducts/Estimates/ChainCoefficientBounds.lean:299

COMPOSED correspondence for the bare chain matrix: no single exported declaration states this entire proposition. The positive split and exact-mass regular bound are proved separately; the singular bound and uniform asymptotic compose the finite multiplier coefficient/mass estimates with the generic singular convolution bound and error theorem. The manuscript uses lower colors 0<=i,j<K; set a=K-i,b=K-j for the one-based distance indices in the formulas, corresponding to Lean Fin K values a-1,b-1. In particular rho_K^2*tau_K^(2K)=1/(K+1)^2 converts the mass factors to the displayed original-color factors. Source coefficient degrees x,y are the manuscript m_u,m_v. The literal-edge theorems with mandatory end and retained-corner prefixes are not literal wrappers for this bare matrix statement.

```lean
theorem bivariateFussRegular_coefficient_bound_all {K : ℕ} (hK : 0 < K)
    (a b : Fin K) (p : ℕ × ℕ) :
    bivariateWeightedTerm (rho K) (bivariateFussRegular K a b) p ≤
      chainCoefficientEnvelopeConstant * regularMassMatrix K a b *
        (sideWeight p.1 * sideWeight p.2) := by
```

### GinibreProducts.bivariateWeightedMass_bivariateFussMultiplier (component) GinibreProducts/Series/ChainCriticalMass.lean:280

COMPOSED correspondence for the bare chain matrix: no single exported declaration states this entire proposition. The positive split and exact-mass regular bound are proved separately; the singular bound and uniform asymptotic compose the finite multiplier coefficient/mass estimates with the generic singular convolution bound and error theorem. The manuscript uses lower colors 0<=i,j<K; set a=K-i,b=K-j for the one-based distance indices in the formulas, corresponding to Lean Fin K values a-1,b-1. In particular rho_K^2*tau_K^(2K)=1/(K+1)^2 converts the mass factors to the displayed original-color factors. Source coefficient degrees x,y are the manuscript m_u,m_v. The literal-edge theorems with mandatory end and retained-corner prefixes are not literal wrappers for this bare matrix statement.

```lean
theorem bivariateWeightedMass_bivariateFussMultiplier {K : ℕ}
    (hK : 0 < K) (a b : Fin K) :
    bivariateWeightedMass (rho K) (bivariateFussMultiplier K a b) =
      chainEndpointMass (rho K) (tau K) (a.val + 1) *
        chainEndpointMass (rho K) (tau K) (b.val + 1) := by
```

### GinibreProducts.Decorations.bivariateWeightedTerm_mul_fussPsi_bound (component) GinibreProducts/Decorations/BivariateCoefficientConvolution.lean:174

COMPOSED correspondence for the bare chain matrix: no single exported declaration states this entire proposition. The positive split and exact-mass regular bound are proved separately; the singular bound and uniform asymptotic compose the finite multiplier coefficient/mass estimates with the generic singular convolution bound and error theorem. The manuscript uses lower colors 0<=i,j<K; set a=K-i,b=K-j for the one-based distance indices in the formulas, corresponding to Lean Fin K values a-1,b-1. In particular rho_K^2*tau_K^(2K)=1/(K+1)^2 converts the mass factors to the displayed original-color factors. Source coefficient degrees x,y are the manuscript m_u,m_v. The literal-edge theorems with mandatory end and retained-corner prefixes are not literal wrappers for this bare matrix statement.

```lean
theorem bivariateWeightedTerm_mul_fussPsi_bound {K : ℕ} (hK : 0 < K)
    (A : BivariateSeries ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hA : ∀ x y, bivariateWeightedTerm (rho K) A (x, y) ≤
      a * sideWeight x * sideWeight y) (x y : ℕ) :
    bivariateWeightedTerm (rho K) (A * bivariateFussPsi K) (x, y) ≤
      (12 * (24 : ℝ) ^ 2) * a / ((K : ℝ) + 1) * sideWeight (x + y) := by
```

### GinibreProducts.bivariateFussMultiplier_coefficient_bound_all (component) GinibreProducts/Estimates/ChainCoefficientBounds.lean:317

COMPOSED correspondence for the bare chain matrix: no single exported declaration states this entire proposition. The positive split and exact-mass regular bound are proved separately; the singular bound and uniform asymptotic compose the finite multiplier coefficient/mass estimates with the generic singular convolution bound and error theorem. The manuscript uses lower colors 0<=i,j<K; set a=K-i,b=K-j for the one-based distance indices in the formulas, corresponding to Lean Fin K values a-1,b-1. In particular rho_K^2*tau_K^(2K)=1/(K+1)^2 converts the mass factors to the displayed original-color factors. Source coefficient degrees x,y are the manuscript m_u,m_v. The literal-edge theorems with mandatory end and retained-corner prefixes are not literal wrappers for this bare matrix statement.

```lean
theorem bivariateFussMultiplier_coefficient_bound_all {K : ℕ} (hK : 0 < K)
    (a b : Fin K) (p : ℕ × ℕ) :
    bivariateWeightedTerm (rho K) (bivariateFussMultiplier K a b) p ≤
      chainCoefficientEnvelopeConstant * multiplierMassMatrix K a b *
        (sideWeight p.1 * sideWeight p.2) := by
```

### GinibreProducts.Limits.psiCoefficientConvolution_error (component) GinibreProducts/Limits/SingularEdgeConvolution.lean:109

COMPOSED correspondence for the bare chain matrix: no single exported declaration states this entire proposition. The positive split and exact-mass regular bound are proved separately; the singular bound and uniform asymptotic compose the finite multiplier coefficient/mass estimates with the generic singular convolution bound and error theorem. The manuscript uses lower colors 0<=i,j<K; set a=K-i,b=K-j for the one-based distance indices in the formulas, corresponding to Lean Fin K values a-1,b-1. In particular rho_K^2*tau_K^(2K)=1/(K+1)^2 converts the mass factors to the displayed original-color factors. Source coefficient degrees x,y are the manuscript m_u,m_v. The literal-edge theorems with mandatory end and retained-corner prefixes are not literal wrappers for this bare matrix statement.

```lean
theorem psiCoefficientConvolution_error {K L M x y : ℕ}
    (hK : 0 < K) (hL : 0 < L) (hML : 2 * M ≤ L)
    (hx : L + M ≤ x) (hy : L + M ≤ y)
    (q : ℕ × ℕ → ℝ) (W C : ℝ) (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hq : ∀ p, 0 ≤ q p) (hMass : (∑' p, q p) = W)
    (hBound : ∀ p, q p ≤ (C * W) * (sideWeight p.1 * sideWeight p.2)) :
    |psiCoefficientConvolution K q x y - W * bCoefficientPrefactor K * sideWeight (x + y)| ≤
      (W * (bCoefficientPrefactor K * sideWeight (x + y))) *
        (((44 + 6 * (M : ℝ)) / (L : ℝ)) +
          25932 * C * ((M : ℝ) + 1) ^ (-1 / 2 : ℝ)) := by
```

### GinibreProducts.Decorations.bivariateWeightedTerm_mul_range (component) GinibreProducts/Decorations/BivariateCoefficientConvolution.lean:40

COMPOSED correspondence for the bare chain matrix: no single exported declaration states this entire proposition. The positive split and exact-mass regular bound are proved separately; the singular bound and uniform asymptotic compose the finite multiplier coefficient/mass estimates with the generic singular convolution bound and error theorem. The manuscript uses lower colors 0<=i,j<K; set a=K-i,b=K-j for the one-based distance indices in the formulas, corresponding to Lean Fin K values a-1,b-1. In particular rho_K^2*tau_K^(2K)=1/(K+1)^2 converts the mass factors to the displayed original-color factors. Source coefficient degrees x,y are the manuscript m_u,m_v. The literal-edge theorems with mandatory end and retained-corner prefixes are not literal wrappers for this bare matrix statement.

```lean
theorem bivariateWeightedTerm_mul_range (r : ℝ)
    (A B : BivariateSeries ℝ) (x y : ℕ) :
    bivariateWeightedTerm r (A * B) (x, y) =
      ∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
        bivariateWeightedTerm r A (i, j) *
          bivariateWeightedTerm r B (x - i, y - j) := by
```

### GinibreProducts.Limits.raw_singularWeight_error (component) GinibreProducts/Limits/SingularProductAsymptotic.lean:42

COMPOSED correspondence for the bare chain matrix: no single exported declaration states this entire proposition. The positive split and exact-mass regular bound are proved separately; the singular bound and uniform asymptotic compose the finite multiplier coefficient/mass estimates with the generic singular convolution bound and error theorem. The manuscript uses lower colors 0<=i,j<K; set a=K-i,b=K-j for the one-based distance indices in the formulas, corresponding to Lean Fin K values a-1,b-1. In particular rho_K^2*tau_K^(2K)=1/(K+1)^2 converts the mass factors to the displayed original-color factors. Source coefficient degrees x,y are the manuscript m_u,m_v. The literal-edge theorems with mandatory end and retained-corner prefixes are not literal wrappers for this bare matrix statement.

```lean
theorem raw_singularWeight_error {m : ℕ} (hm : 0 < m) :
    |(m : ℝ) ^ (-3 / 2 : ℝ) - sideWeight m| ≤
      (3 / (m : ℝ)) * sideWeight m := by
```

## 4.2 The chain matrix [chain-matrix-inverse] baseline line 682

\label{chain-matrix-inverse}
For \(1\leq a,b\leq K\),
\begin{equation}
\widehat M_{ab}(u,v)=uv\Theta_{m-1}(f,g)\frac{uf^r-vg^r}{u-v}.
\label{chain-matrix-entry}
\end{equation}

Moreover,
\begin{equation}
\det(I-\mathsf D_K(u,v)\mathsf B_K(u,v))
=f^{K+1}g^{K+1}\frac{u-v}{f-g}.
\label{matrix-determinant}
\end{equation}

The quotients at \(u=v\) are understood by continuity.

### GinibreProducts.bivariateFussChain_entry (component) GinibreProducts/Series/BivariateChain.lean:291

The entry formula is a coefficientwise divided difference, so its diagonal value is defined formally. Fin K indices are zero based: the paper indices a,b correspond to a.val+1,b.val+1. The determinant is proved as a cross-multiplied identity under the displayed tree-equation/nonzero hypotheses, not by dividing by f-g on the diagonal.

```lean
theorem bivariateFussChain_entry [CommRing R] [IsDomain R] (K : ℕ) (a b : Fin K) :
    bivariateFussChain (R := R) K a b =
```

### GinibreProducts.chainResolvent_det_difference (component) GinibreProducts/Series/ChainMatrix.lean:708

Cross-multiplied determinant identity with explicit tree equations and nonzero hypotheses.

```lean
theorem chainResolvent_det_difference [IsDomain R] (K : ℕ) (f g u v : R)
    (hf : u * f ^ (K + 1) = f - 1)
    (hg : v * g ^ (K + 1) = g - 1)
    (huv : u * v ≠ 0) (hfg : f * g ≠ 0) :
    (f - g) *
      (1 - chainTurningMatrix K (f * g) * chainBlockMatrix K (u * v) (f * g)).det =
      f ^ (K + 1) * g ^ (K + 1) * (u - v) := by
```

### GinibreProducts.matrixFormalBlockChain_eq_mul_inverse (component) GinibreProducts/Series/ChainMatrix.lean:725

The coefficientwise geometric block chain equals its matrix-resolvent expression.

```lean
theorem matrixFormalBlockChain_eq_mul_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B D : Matrix ι ι (PowerSeries A))
    (hB : ∀ i j, PowerSeries.constantCoeff (B i j) = 0) :
    matrixFormalBlockChain B D = B * (1 - D * B)⁻¹ := by
```

## 4.3 Nonnegative split [positive-kernel-split] baseline line 753

\label{positive-kernel-split}
For \(1\leq a,b\leq K\), these nonnegative series satisfy
\begin{equation}
 \widehat M_{ab}=\widehat M^{\mathrm{reg}}_{ab}
                         +\widehat M^{\mathrm{sing}}_{ab}.
 \label{positive-kernel-decomposition}
\end{equation}

The multiplier \(uvfg\Theta_{a-1}(f,g)\Theta_{b-1}(f,g)\) and the regular part have critical values
\begin{align}
\left.uvfg\Theta_{a-1}(f,g)\Theta_{b-1}(f,g)\right|_{u=v=\rho_K}
&=\rho_K^2ab\tau_K^{a+b},
\label{singular-endpoint-mass}\\
\widehat M^{\mathrm{reg}}_{ab}(\rho_K,\rho_K)
&=\rho_K^2m\tau_K^{a+b-1}.
\label{regular-entry-mass}
\end{align}

In particular,
\[
0\leq\rho_Ka\tau_K^a\leq \frac{a}{K+1}\leq1,\qquad
0\leq\widehat M^{\mathrm{reg}}_{ab}(\rho_K,\rho_K)\leq\frac{1}{K+1}.
\]

### GinibreProducts.bivariateFussChain_split (component) GinibreProducts/Series/BivariateChain.lean:411

The exact split, nonnegativity of each piece, critical substitutions, actual weighted series masses, and row/column/total mass bounds are separate components. Lean uses zero-based Fin K indices; the paper indices are a.val+1 and b.val+1.

```lean
theorem bivariateFussChain_split (K : ℕ) (a b : Fin K) :
    bivariateFussChain (R := R) K a b =
```

### GinibreProducts.bivariateFussChain_nonnegative (component) GinibreProducts/Series/BivariateChain.lean:679

Coefficient nonnegativity of the actual chain series.

```lean
theorem bivariateFussChain_nonnegative (K : ℕ) (a b : Fin K) :
    BivariateCoeffNonnegative (bivariateFussChain (R := R) K a b) := by
```

### GinibreProducts.chainMultiplier_critical (component) GinibreProducts/Series/BivariateChain.lean:438

Critical finite multiplier equals the product of endpoint masses.

```lean
theorem chainMultiplier_critical (ρ τ : R) (a b : ℕ) :
    ρ ^ 2 * τ ^ 2 * thetaLower (min a b + 1) τ τ * thetaLower (max a b + 1) τ τ =
      chainEndpointMass ρ τ (a + 1) * chainEndpointMass ρ τ (b + 1) := by
```

### GinibreProducts.chainRegular_critical (component) GinibreProducts/Series/BivariateChain.lean:450

Critical regular-entry formula.

```lean
theorem chainRegular_critical (ρ τ : R) (a b : ℕ) :
    ρ ^ 2 * τ ^ (max a b + 1) * thetaLower (min a b + 1) τ τ =
      ρ ^ 2 * ((min a b + 1 : ℕ) : R) * τ ^ (a + b + 1) := by
```

### GinibreProducts.chainEndpointMass_bounds (component) GinibreProducts/Series/BivariateChain.lean:465

Endpoint mass bounds with the explicit critical-scale relation.

```lean
theorem chainEndpointMass_bounds (ρ τ : ℝ) (K a : ℕ)
    (hρ : 0 ≤ ρ) (hτ : 1 ≤ τ) (ha : a ≤ K)
    (hscale : ρ * τ ^ K = 1 / ((K : ℝ) + 1)) :
    0 ≤ chainEndpointMass ρ τ a ∧
      chainEndpointMass ρ τ a ≤ (a : ℝ) / ((K : ℝ) + 1) ∧
        chainEndpointMass ρ τ a ≤ 1 := by
```

### GinibreProducts.chainRegularCriticalValue_bounds (component) GinibreProducts/Series/BivariateChain.lean:490

Critical regular-entry bound.

```lean
theorem chainRegularCriticalValue_bounds (ρ τ : ℝ) (K a b : ℕ)
    (hτ : 1 ≤ τ) (ha : a < K) (hb : b < K)
    (hscale : ρ * τ ^ K = 1 / ((K : ℝ) + 1)) :
    0 ≤ chainRegularCriticalValue ρ τ a b ∧
      chainRegularCriticalValue ρ τ a b ≤ 1 / ((K : ℝ) + 1) := by
```

### GinibreProducts.chainRegularCriticalValue_row_bound (component) GinibreProducts/Series/BivariateChain.lean:513

Uniform row sum bound.

```lean
theorem chainRegularCriticalValue_row_bound (ρ τ : ℝ) (K : ℕ) (a : Fin K)
    (hτ : 1 ≤ τ) (hscale : ρ * τ ^ K = 1 / ((K : ℝ) + 1)) :
    (∑ b : Fin K, chainRegularCriticalValue ρ τ a.val b.val) ≤ 1 := by
```

### GinibreProducts.chainRegularCriticalValue_column_bound (component) GinibreProducts/Series/BivariateChain.lean:524

Uniform column sum bound.

```lean
theorem chainRegularCriticalValue_column_bound (ρ τ : ℝ) (K : ℕ) (b : Fin K)
    (hτ : 1 ≤ τ) (hscale : ρ * τ ^ K = 1 / ((K : ℝ) + 1)) :
    (∑ a : Fin K, chainRegularCriticalValue ρ τ a.val b.val) ≤ 1 := by
```

### GinibreProducts.chainRegularCriticalValue_total_bound (component) GinibreProducts/Series/BivariateChain.lean:535

Uniform total sum bound.

```lean
theorem chainRegularCriticalValue_total_bound (ρ τ : ℝ) (K : ℕ)
    (hτ : 1 ≤ τ) (hscale : ρ * τ ^ K = 1 / ((K : ℝ) + 1)) :
    (∑ a : Fin K, ∑ b : Fin K, chainRegularCriticalValue ρ τ a.val b.val) ≤ K := by
```

### GinibreProducts.bivariateFussRegular_nonnegative (component) GinibreProducts/Series/BivariateChain.lean:654

Coefficientwise nonnegativity of the regular split piece.

```lean
theorem bivariateFussRegular_nonnegative (K : ℕ) (a b : Fin K) :
    BivariateCoeffNonnegative (bivariateFussRegular (R := R) K a b) := by
```

### GinibreProducts.bivariateFussSingular_nonnegative (component) GinibreProducts/Series/BivariateChain.lean:674

Coefficientwise nonnegativity of the singular split piece.

```lean
theorem bivariateFussSingular_nonnegative (K : ℕ) (a b : Fin K) :
    BivariateCoeffNonnegative
      (bivariateFussMultiplier (R := R) K a b * bivariateFussPsi K) :=
```

### GinibreProducts.bivariateWeightedMass_bivariateFussRegular (component) GinibreProducts/Series/ChainCriticalMass.lean:258

The actual weighted critical series mass equals the regular mass rho_K^2*min(a,b)*tau_K^(a+b-1) in the paper one-based indices.

```lean
theorem bivariateWeightedMass_bivariateFussRegular {K : ℕ}
    (hK : 0 < K) (a b : Fin K) :
    bivariateWeightedMass (rho K) (bivariateFussRegular K a b) =
      chainRegularCriticalValue (rho K) (tau K) a.val b.val := by
```

### GinibreProducts.bivariateWeightedMass_bivariateFussMultiplier (component) GinibreProducts/Series/ChainCriticalMass.lean:280

The actual weighted critical coefficient mass equals rho_K^2*a*b*tau_K^(a+b), with one-based a,b equal to the Lean Fin values plus one. The manuscript uses this mass explicitly, without introducing a scalar alias.

```lean
theorem bivariateWeightedMass_bivariateFussMultiplier {K : ℕ}
    (hK : 0 < K) (a b : Fin K) :
    bivariateWeightedMass (rho K) (bivariateFussMultiplier K a b) =
      chainEndpointMass (rho K) (tau K) (a.val + 1) *
        chainEndpointMass (rho K) (tau K) (b.val + 1) := by
```

## 4.4 Coefficients of a decorated edge [decorated-edge-coefficient-estimates] baseline line 856

\label{decorated-edge-coefficient-estimates}
For every edge decoration \(\delta_e\), there is a decomposition
\[
 G_{\delta_e}=G_{\delta_e}^{\mathrm{sing}}
                  +G_{\delta_e}^{\mathrm{reg}}
\]
into series with nonnegative coefficients. For an edge with a block sequence and integers \(m_u,m_v\geq0\),
\begin{equation}
 \frac{\rho_K^{m_u+m_v}[u^{m_u}v^{m_v}]G_{\delta_e}^{\mathrm{sing}}(u,v)}
 {L_{\delta_x}(\rho_K,\rho_K)R_{\delta_y}(\rho_K,\rho_K)}
 \leq
 \frac{C(K-i_x)(K-i_y)\tau_K^{-i_x-i_y}}
 {(K+1)^3(m_u+m_v+1)^{3/2}}.
 \label{decorated-edge-leading-bound}
\end{equation}

As \(\min\{m_u,m_v\}\to\infty\),
\begin{equation}
 \frac{\rho_K^{m_u+m_v}[u^{m_u}v^{m_v}]G_{\delta_e}^{\mathrm{sing}}(u,v)}
 {L_{\delta_x}(\rho_K,\rho_K)R_{\delta_y}(\rho_K,\rho_K)}
 =\frac{(K-i_x)(K-i_y)\tau_K^{-i_x-i_y}}{(K+1)^2}
   \frac{\sqrt K}{\sqrt{2\pi}(K+1)^{3/2}(m_u+m_v)^{3/2}}
   (1+o(1)).
 \label{decorated-edge-leading-asymptotic}
\end{equation}

For every decoration, the remainder has a finite critical value and satisfies
\begin{equation}
 \rho_K^{m_u+m_v}[u^{m_u}v^{m_v}]G_{\delta_e}^{\mathrm{reg}}(u,v)
 \leq
 \frac{C G_{\delta_e}^{\mathrm{reg}}(\rho_K,\rho_K)}
 {(m_u+1)^{3/2}(m_v+1)^{3/2}}.
 \label{decorated-edge-remainder-bound}
\end{equation}

For a direct chain, set \(G_{\delta_e}^{\mathrm{sing}}=0\) and \(G_{\delta_e}^{\mathrm{reg}}=G_{\delta_e}\). The constant and error are uniform in \(K\geq1\) and all edge decorations.

### GinibreProducts.uniform_fuss_power_estimates (component) GinibreProducts/Estimates/FussBounds.lean:253

COMPOSED correspondence: no single exported declaration states this entire lemma for the manuscript G_delta, which excludes both retained-vertex corners. The arbitrary-prefix open-chain count specializes to the two end-only corner lists; the bare regular-chain bound, finite Fuss-power coefficient/tail estimates, and generic singular convolution bound/error then supply the two coefficient estimates and singular asymptotic. Terminal lower colors i_x,i_y use reversed one-based matrix indices a=K-i_x,b=K-i_y, corresponding to Lean Fin K values a-1,b-1. Only the end factors and finite singular multiplier have finite critical masses; this does not assert a finite critical value for full block-chain G_delta or a uniform relative approximation of full G_delta by its singular part. The direct chain uses its finite monomial-times-Fuss product and its own exact critical mass. Specialized LiteralBlockEdgeData theorems include a retained corner on each side and are not exact G_delta wrappers.

```lean
theorem uniform_fuss_power_estimates (c0 : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K ν m M : ℕ), 0 < K →
      (ν : ℝ) ≤ c0 * ((K : ℝ) + 1) →
      normalizedFussPowerCoefficient K ν m ≤ C * sideWeight m ∧
      (∑' j : ℕ, if M < j then normalizedFussPowerCoefficient K ν j else 0) ≤
        C * ((M : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
```

### GinibreProducts.bivariateFussChain_split (component) GinibreProducts/Series/BivariateChain.lean:411

COMPOSED correspondence: no single exported declaration states this entire lemma for the manuscript G_delta, which excludes both retained-vertex corners. The arbitrary-prefix open-chain count specializes to the two end-only corner lists; the bare regular-chain bound, finite Fuss-power coefficient/tail estimates, and generic singular convolution bound/error then supply the two coefficient estimates and singular asymptotic. Terminal lower colors i_x,i_y use reversed one-based matrix indices a=K-i_x,b=K-i_y, corresponding to Lean Fin K values a-1,b-1. Only the end factors and finite singular multiplier have finite critical masses; this does not assert a finite critical value for full block-chain G_delta or a uniform relative approximation of full G_delta by its singular part. The direct chain uses its finite monomial-times-Fuss product and its own exact critical mass. Specialized LiteralBlockEdgeData theorems include a retained corner on each side and are not exact G_delta wrappers.

```lean
theorem bivariateFussChain_split (K : ℕ) (a b : Fin K) :
    bivariateFussChain (R := R) K a b =
```

### GinibreProducts.bivariateFussRegular_coefficient_bound_all (component) GinibreProducts/Estimates/ChainCoefficientBounds.lean:299

COMPOSED correspondence: no single exported declaration states this entire lemma for the manuscript G_delta, which excludes both retained-vertex corners. The arbitrary-prefix open-chain count specializes to the two end-only corner lists; the bare regular-chain bound, finite Fuss-power coefficient/tail estimates, and generic singular convolution bound/error then supply the two coefficient estimates and singular asymptotic. Terminal lower colors i_x,i_y use reversed one-based matrix indices a=K-i_x,b=K-i_y, corresponding to Lean Fin K values a-1,b-1. Only the end factors and finite singular multiplier have finite critical masses; this does not assert a finite critical value for full block-chain G_delta or a uniform relative approximation of full G_delta by its singular part. The direct chain uses its finite monomial-times-Fuss product and its own exact critical mass. Specialized LiteralBlockEdgeData theorems include a retained corner on each side and are not exact G_delta wrappers.

```lean
theorem bivariateFussRegular_coefficient_bound_all {K : ℕ} (hK : 0 < K)
    (a b : Fin K) (p : ℕ × ℕ) :
    bivariateWeightedTerm (rho K) (bivariateFussRegular K a b) p ≤
      chainCoefficientEnvelopeConstant * regularMassMatrix K a b *
        (sideWeight p.1 * sideWeight p.2) := by
```

### GinibreProducts.Decorations.bivariateWeightedTerm_mul_fussPsi_bound (component) GinibreProducts/Decorations/BivariateCoefficientConvolution.lean:174

COMPOSED correspondence: no single exported declaration states this entire lemma for the manuscript G_delta, which excludes both retained-vertex corners. The arbitrary-prefix open-chain count specializes to the two end-only corner lists; the bare regular-chain bound, finite Fuss-power coefficient/tail estimates, and generic singular convolution bound/error then supply the two coefficient estimates and singular asymptotic. Terminal lower colors i_x,i_y use reversed one-based matrix indices a=K-i_x,b=K-i_y, corresponding to Lean Fin K values a-1,b-1. Only the end factors and finite singular multiplier have finite critical masses; this does not assert a finite critical value for full block-chain G_delta or a uniform relative approximation of full G_delta by its singular part. The direct chain uses its finite monomial-times-Fuss product and its own exact critical mass. Specialized LiteralBlockEdgeData theorems include a retained corner on each side and are not exact G_delta wrappers.

```lean
theorem bivariateWeightedTerm_mul_fussPsi_bound {K : ℕ} (hK : 0 < K)
    (A : BivariateSeries ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hA : ∀ x y, bivariateWeightedTerm (rho K) A (x, y) ≤
      a * sideWeight x * sideWeight y) (x y : ℕ) :
    bivariateWeightedTerm (rho K) (A * bivariateFussPsi K) (x, y) ≤
      (12 * (24 : ℝ) ^ 2) * a / ((K : ℝ) + 1) * sideWeight (x + y) := by
```

### GinibreProducts.Limits.psiCoefficientConvolution_error (component) GinibreProducts/Limits/SingularEdgeConvolution.lean:109

COMPOSED correspondence: no single exported declaration states this entire lemma for the manuscript G_delta, which excludes both retained-vertex corners. The arbitrary-prefix open-chain count specializes to the two end-only corner lists; the bare regular-chain bound, finite Fuss-power coefficient/tail estimates, and generic singular convolution bound/error then supply the two coefficient estimates and singular asymptotic. Terminal lower colors i_x,i_y use reversed one-based matrix indices a=K-i_x,b=K-i_y, corresponding to Lean Fin K values a-1,b-1. Only the end factors and finite singular multiplier have finite critical masses; this does not assert a finite critical value for full block-chain G_delta or a uniform relative approximation of full G_delta by its singular part. The direct chain uses its finite monomial-times-Fuss product and its own exact critical mass. Specialized LiteralBlockEdgeData theorems include a retained corner on each side and are not exact G_delta wrappers.

```lean
theorem psiCoefficientConvolution_error {K L M x y : ℕ}
    (hK : 0 < K) (hL : 0 < L) (hML : 2 * M ≤ L)
    (hx : L + M ≤ x) (hy : L + M ≤ y)
    (q : ℕ × ℕ → ℝ) (W C : ℝ) (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hq : ∀ p, 0 ≤ q p) (hMass : (∑' p, q p) = W)
    (hBound : ∀ p, q p ≤ (C * W) * (sideWeight p.1 * sideWeight p.2)) :
    |psiCoefficientConvolution K q x y - W * bCoefficientPrefactor K * sideWeight (x + y)| ≤
      (W * (bCoefficientPrefactor K * sideWeight (x + y))) *
        (((44 + 6 * (M : ℝ)) / (L : ℝ)) +
          25932 * C * ((M : ℝ) + 1) ^ (-1 / 2 : ℝ)) := by
```

### GinibreProducts.Decorations.bivariateWeightedTerm_mul_range (component) GinibreProducts/Decorations/BivariateCoefficientConvolution.lean:40

COMPOSED correspondence: no single exported declaration states this entire lemma for the manuscript G_delta, which excludes both retained-vertex corners. The arbitrary-prefix open-chain count specializes to the two end-only corner lists; the bare regular-chain bound, finite Fuss-power coefficient/tail estimates, and generic singular convolution bound/error then supply the two coefficient estimates and singular asymptotic. Terminal lower colors i_x,i_y use reversed one-based matrix indices a=K-i_x,b=K-i_y, corresponding to Lean Fin K values a-1,b-1. Only the end factors and finite singular multiplier have finite critical masses; this does not assert a finite critical value for full block-chain G_delta or a uniform relative approximation of full G_delta by its singular part. The direct chain uses its finite monomial-times-Fuss product and its own exact critical mass. Specialized LiteralBlockEdgeData theorems include a retained corner on each side and are not exact G_delta wrappers.

```lean
theorem bivariateWeightedTerm_mul_range (r : ℝ)
    (A B : BivariateSeries ℝ) (x y : ℕ) :
    bivariateWeightedTerm r (A * B) (x, y) =
      ∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
        bivariateWeightedTerm r A (i, j) *
          bivariateWeightedTerm r B (x - i, y - j) := by
```

### GinibreProducts.Decorations.LiteralOpenChainCounting.cast_natCard_middleForestFamily (component) GinibreProducts/Decorations/LiteralOpenChainCounting.lean:630

COMPOSED correspondence: no single exported declaration states this entire lemma for the manuscript G_delta, which excludes both retained-vertex corners. The arbitrary-prefix open-chain count specializes to the two end-only corner lists; the bare regular-chain bound, finite Fuss-power coefficient/tail estimates, and generic singular convolution bound/error then supply the two coefficient estimates and singular asymptotic. Terminal lower colors i_x,i_y use reversed one-based matrix indices a=K-i_x,b=K-i_y, corresponding to Lean Fin K values a-1,b-1. Only the end factors and finite singular multiplier have finite critical masses; this does not assert a finite critical value for full block-chain G_delta or a uniform relative approximation of full G_delta by its singular part. The direct chain uses its finite monomial-times-Fuss product and its own exact critical mass. Specialized LiteralBlockEdgeData theorems include a retained corner on each side and are not exact G_delta wrappers.

```lean
theorem cast_natCard_middleForestFamily {i j : Fin K} (before after : Bool → List Corner)
    (phase : OpenChainPhases K i j before after)
    (hb : ∀ s c, c ∈ before s → Admissible K c)
    (ha : ∀ s c, c ∈ after s → Admissible K c) (N M : ℕ) :
    (Nat.card (Σ d : LiteralMiddleChain K i j,
      ActualFixedMiddleForests K before after phase d N M) : ℝ) =
      bivariateCoeff N M (openChainPrefix K before after *
        bivariateFussChain K (lowerColorChainEquiv K i) (lowerColorChainEquiv K j)) := by
```

## 5.1 Sum over compatible decorations [decoration-sum-bound] baseline line 950

\label{decoration-sum-bound}
Let \(\Gamma\) be a connected ribbon graph with minimum degree at least three, \(|E|\) edges, \(|V|\) vertices, and \(h=|E|-|V|>0\). Fix its labeled oriented faces and marked sides \(\zeta\). If every vertex of \(\Gamma\) has degree three, then
\begin{equation}
\sum_{\substack{\delta\in\operatorname{Dec}_K(\Gamma)\\\text{every edge has a block sequence}}}W_\delta
=\left(\frac{(K+1)^2}{2}\right)^{|V|}.
\label{critical-level-sum}
\end{equation}

For every \(J\subseteq E(\Gamma)\) and \(m\in\Lambda_\Gamma(n)\),
\begin{align}
&\rho_K^p[\mathbf z^m]H_{K,\Gamma}^J(\mathbf z) \leq C_s^{|E|} (K+1)^h
\prod_{e\notin J}(m_e^u+m_e^v+1)^{-3/2}
\prod_{e\in J}(m_e^u+1)^{-3/2}(m_e^v+1)^{-3/2}.
\label{decoration-coefficient-bound}
\end{align}

### GinibreProducts.Decorations.literalFaceCoefficient_bound (component) GinibreProducts/Decorations/GraphFaceCoefficientEnvelope.lean:98

The face-coefficient envelope and exact trivalent mass are separate components. The leadingGraphMass identity identifies the actual all-block multiplier sum with the retained graph mass before the trivalent evaluation.

```lean
theorem literalFaceCoefficient_bound {K : ℕ} (hK : 0 < K)
    (d n : Face → ℕ) (S : Estimates.SideIncidence (Edge := P.Pair) d)
```

### GinibreProducts.Decorations.retainedGraphMass_trivalent (component) GinibreProducts/Decorations/TrivalentMass.lean:232

Exact product of the actual trivalent vertex masses.

```lean
theorem retainedGraphMass_trivalent {Dart : Type*}
    (P : Ribbon.VertexPresentation.Data Dart) [Fintype Dart]
    [Fintype P.RotationOrbit] [Fintype (P.flagMap).Corner]
    {K : ℕ} (hK : 0 < K)
    (hcard : ∀ v : P.RotationOrbit, Fintype.card (P.DartsAt v) = 3)
    (hrot : ∀ d : Dart, P.rotation d ≠ d ∧ P.rotation (P.rotation d) ≠ d) :
    retainedGraphMass P K =
      (((K : ℝ) + 1) ^ 2 / 2) ^ Fintype.card P.RotationOrbit := by
```

### GinibreProducts.Decorations.localDecorationMass_trivalent (component) GinibreProducts/Decorations/TrivalentMass.lean:221

Actual local trivalent decoration mass equals (K+1)^2/2.

```lean
theorem localDecorationMass_trivalent {Slot : Type*} [Fintype Slot]
    {K : ℕ} (hK : 0 < K) (hcard : Fintype.card Slot = 3)
    (next : Equiv.Perm Slot) (hfix : ∀ d, next d ≠ d)
    (htwo : ∀ d, next (next d) ≠ d) :
    localDecorationMass K next = ((K : ℝ) + 1) ^ 2 / 2 := by
```

### GinibreProducts.Decorations.leadingGraphMass_eq_retainedGraphMass (component) GinibreProducts/Decorations/LeadingGraphMass.lean:298

Identifies the sum of actual all-block finite multiplier masses with the retained graph mass.

```lean
theorem leadingGraphMass_eq_retainedGraphMass (K : ℕ) :
    leadingGraphMass P cornerOwner K = retainedGraphMass P K := by
```

### GinibreProducts.Decorations.leadingGraphMass_trivalent (component) GinibreProducts/Decorations/LeadingGraphMass.lean:315

Exact all-block mass for a trivalent retained graph, with the literal ownership and rotation hypotheses explicit.

```lean
theorem leadingGraphMass_trivalent {K : ℕ} (hK : 0 < K)
    (hcard : ∀ v : P.RotationOrbit, Fintype.card (P.DartsAt v) = 3)
    (hrot : ∀ d : Dart, P.rotation d ≠ d ∧ P.rotation (P.rotation d) ≠ d) :
    leadingGraphMass P cornerOwner K =
      (((K : ℝ) + 1) ^ 2 / 2) ^ Fintype.card P.RotationOrbit := by
```

## 5.2 Graph integral [graph-integral-definition] baseline line 1046

\label{graph-integral-definition}
Fix \((\Gamma,\zeta)\) and positive face totals \(x=(x_1,\ldots,x_s)\). Give each side \(\sigma\) a nonnegative length \(y_\sigma\), writing \(y_e^u,y_e^v\) for the two sides of edge \(e\), in the same order as \(m_e^u,m_e^v\). Impose \(\sum_{\sigma\text{ on face }r}y_\sigma=x_r\). Eliminate one coordinate per face using these constraints, and let \(dy\) be Lebesgue measure in the remaining \(2|E|-s\) coordinates. Define
\begin{equation}
I_{\Gamma,\zeta}(x)
 =\int_{\substack{y_\sigma\geq0\\
           \sum_{\sigma\text{ on face }r}y_\sigma=x_r\ (1\leq r\leq s)}}
       \left(\prod_{r=1}^s y_{\zeta_r}\right)
       \prod_{e\in E(\Gamma)}(y_e^u+y_e^v)^{-3/2}\,dy.
 \label{graph-integral}
\end{equation}

### GinibreProducts.Estimates.graphIntegral (definition) GinibreProducts/Estimates/GraphIntegral.lean:206

The integral is defined in free face coordinates with the marked side omitted. The chart-swap determinant and measure-preservation theorems justify changing the omitted coordinate; integrability is established separately in the next lemma.

```lean
def graphIntegral (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
```

### GinibreProducts.Estimates.simplexChartLinear_abs_det (component) GinibreProducts/Estimates/SimplexChart.lean:99

Changing the omitted simplex coordinate has absolute determinant one.

```lean
theorem simplexChartLinear_abs_det (s : Finset I) (i : I) (hi : i ∈ s) :
    |LinearMap.det (simplexChartLinear s i)| = 1 := by
```

### GinibreProducts.Estimates.measurePreserving_simplexChartSwap (component) GinibreProducts/Estimates/SimplexChart.lean:144

The actual affine chart swap preserves Lebesgue measure.

```lean
theorem measurePreserving_simplexChartSwap (s : Finset I) (i : I)
    (hi : i ∈ s) (L : ℝ) : MeasurePreserving (simplexChartSwap s i L) := by
```

## 5.3 The side-length sum [moving-fiber-riemann] baseline line 1062

\label{moving-fiber-riemann}
Let \(K=K_N=o(N)\) and fix \((\Gamma,\zeta)\). Uniformly for \(n/a_N\) in a compact subset of \((0,\infty)^s\),
\[
a_N^{-|E|/2}\sum_{m\in\Lambda_\Gamma(n)}
       \left(\prod_{r=1}^s m_{\zeta_r}\right)
       \prod_{e\in E(\Gamma)}(m_e^u+m_e^v+1)^{-3/2}
 =I_{\Gamma,\zeta}(n/a_N)+o(1).
\]
The integral is finite and continuous on \((0,\infty)^s\).

### GinibreProducts.Estimates.side_sum_limit (component) GinibreProducts/Estimates/MovingRiemannLimit.lean:34

The moving-window lattice limit, singular integrability and positive-perimeter continuity are separate analytic results. The limit is uniform before quantifying over the integer perimeter vector.

```lean
theorem side_sum_limit (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
```

### GinibreProducts.Estimates.continuousOn_graphIntegral (component) GinibreProducts/Estimates/GraphIntegralContinuity.lean:84

Continuity on the positive perimeter orthant.

```lean
theorem continuousOn_graphIntegral (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) :
```

### GinibreProducts.Estimates.integrable_graphIntegrand (component) GinibreProducts/Estimates/GraphIntegrability.lean:19

Integrability of the actual singular graph integrand.

```lean
theorem integrable_graphIntegrand (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (x : Face → ℝ)
```

## 5.4 Limit for a fixed ribbon graph [fixed-diagram-limit] baseline line 1102

\label{fixed-diagram-limit}
Fix a marked reduced graph \((\Gamma,\zeta)\), and put \(h=|E|-|V|>0\). Let \(K=K_N=o(N)\). Uniformly when \(x=n/a_N\) stays in a compact subset of \((0,\infty)^s\),
\[
N^{-h}\lambda_K^{-p}\mathfrak F_{K,\Gamma,\zeta}(n)
=\mathbf1_{\{\deg_\Gamma(v)=3\ \text{for all }v\}}
\frac{I_{\Gamma,\zeta}(x)}{(8\pi^{3/2})^h}+o(1).
\]

### GinibreProducts.Limits.literalFullGraphSector_trivalent_limit (component) GinibreProducts/Limits/LiteralFixedGraphLimit.lean:72

The trivalent limit and strict-deficit vanishing are separate theorems for the actual literal coefficient array. Proposition 3.2 supplies its identification with original reconstructed gluings; the formal hypotheses retain the graph degrees, rotations and face incidence.

```lean
theorem literalFullGraphSector_trivalent_limit {K : ℕ → ℕ} (hK : sublinearFactors K)
    {h : ℕ} (hh : 0 < h) (hE : Fintype.card P.Pair = 3 * h)
    (hV : Fintype.card P.RotationOrbit = 2 * h)
    (hcard : ∀ v : P.RotationOrbit, Fintype.card (P.DartsAt v) = 3)
    (hrot : ∀ z : Dart, P.rotation z ≠ z ∧ P.rotation (P.rotation z) ≠ z)
    (d : Face → ℕ) (S : SideIncidence (Edge := P.Pair) d)
```

### GinibreProducts.Limits.literalFullGraphSector_strict_deficit_limit (component) GinibreProducts/Limits/LiteralFixedGraphLimit.lean:45

Strict edge-deficit literal graph contribution vanishes.

```lean
theorem literalFullGraphSector_strict_deficit_limit {K : ℕ → ℕ}
    (hK : sublinearFactors K) (d : Face → ℕ) (S : SideIncidence (Edge := P.Pair) d)
```

### GinibreProducts.Limits.literalFullGraphSector_eq_lambda_normalized_count (component) GinibreProducts/Limits/LiteralFullSeries.lean:228

This component identifies the spectral normalization of the exact raw marked graph count. The raw reconstruction proposition uses literalUnsplitGraphCount; this separate bridge is used when taking the normalized fixed-graph limit.

```lean
theorem literalFullGraphSector_eq_lambda_normalized_count (K : ℕ) (d n : Face → ℕ)
    (S : SideIncidence (Edge := P.Pair) d) :
```

## 5.5 Bound for a fixed ribbon graph [one-pattern-bound] baseline line 1169

\label{one-pattern-bound}
Let \(\Gamma\) be a connected ribbon graph with minimum degree at least three, marked sides \(\zeta\), \(|E|\) edges, and \(h=|E|-|V|>0\). For \(J\subseteq E(\Gamma)\), put \(k=|E|-|J|\). Then
\begin{equation}
\rho_K^p\sum_{m\in\Lambda_\Gamma(n)}\left(\prod_r m_{\zeta_r}\right)[\mathbf z^m]H_{K,\Gamma}^J(\mathbf z)
\leq C_s^{|E|}(K+1)^h(p+|E|)^{k/2}(k+1)^{-k/2+s/2}.
\label{one-diagram-bound}
\end{equation}

### GinibreProducts.Limits.literalMarkedGraphSector_le_oneGraph (component) GinibreProducts/Limits/LiteralFixedGraphBound.lean:44

This is the actual one-graph inequality, rather than its later vanishing consequence. The literal coefficient envelope and face convolution produce the displayed edge-count-dependent constant and k-dependent denominator.

```lean
theorem literalMarkedGraphSector_le_oneGraph {K : ℕ} (hK : 0 < K)
    (d n : Face → ℕ) (S : SideIncidence (Edge := P.Pair) d) (J : Finset P.Pair)
```

## 5.6 Uniform graph bound [all-graph-bound] baseline line 1231

\label{all-graph-bound}
Let \(K=o(N)\), and let \(U\) have compact closure contained in \((0,\infty)^s\). Suppose \(n/a_N\in U\). There is \(C=C(s,U)\) such that
\begin{equation}
N^{-h}\lambda_K^{-p}\mathfrak F_{K,h}(n)
\leq C^h(h+1)^{-h/2+3s/2+2},
\qquad 1\leq h\leq6p.
\label{moderate-defect-bound}
\end{equation}

Moreover,
\begin{equation}
\sup_{n/a_N\in U}\sum_{h>6p}N^{-h}\lambda_K^{-p}\mathfrak F_{K,h}(n)
\longrightarrow0.
\label{large-defect-tail}
\end{equation}

Consequently, for an integer cut-off \(H\),
\begin{equation}
\lim_{H\to\infty}\limsup_{N\to\infty}
\sup_{n/a_N\in U}\sum_{h\geq H}N^{-h}\lambda_K^{-p}\mathfrak F_{K,h}(n)=0.
\label{all-graph-tail}
\end{equation}

### GinibreProducts.ActualPositiveCounts.positiveDefectCounts (component) GinibreProducts/Main/ActualPositiveCounts.lean:21

Unconditional supplier of that exact original positive-defect count identity.

```lean
def positiveDefectCounts (s : ℕ) (hs : 0 < s) :
    ExactCountReduction.PositiveDefectCounts s :=
```

### GinibreProducts.Limits.ActualFixedDefect.eventuallyModerateDominated_of_counts (component) GinibreProducts/Limits/ActualFixedDefect.lean:83

The moderate majorant, high-defect tail and combined image-tail estimate are separate. The two analytic count-input helpers are used with the independently proved actual positiveDefectCounts supplier; none is presented alone as an unconditional proof of the full statement. A compact positive U is enclosed in a fixed positive rectangular window.

```lean
theorem eventuallyModerateDominated_of_counts
    {K : ℕ → ℕ} (hK : sublinearFactors K) (s : ℕ) (hs : 0 < s)
    (owner : ∀ h E (q : Classes E s (E - h)),
      (presentation q).Pair × Bool ≃ Fin (2 * E))
    (d : ∀ h E, Classes E s (E - h) → Fin s → ℕ)
    (S : ∀ h E (q : Classes E s (E - h)),
      SideIncidence (Edge := (presentation q).Pair) (d h E q))
```

### GinibreProducts.Ribbon.connectedGraphDefectImage_high_tail_uniformly_small (component) GinibreProducts/Tails/ConnectedUniformTail.lean:230

Unconditional uniform high-defect tail for actual original connected matching counts.

```lean
theorem connectedGraphDefectImage_high_tail_uniformly_small
    {s : ℕ} {K : ℕ → ℕ} (hK : sublinearFactors K) (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε < M)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ n : Fin s → ℕ,
      powerWindow N (K N) ε M n →
        (lambda (K N))⁻¹ ^ (∑ j, n j) *
          (∑ h ∈ (connectedGraphDefectImage (K N) n).filter
              (fun h => ((6 * (∑ j, n j) : ℕ) : ℤ) < h),
            (connectedGraphDefectCount (K N) n h : ℝ) * (N : ℝ) ^ (-h)) < η := by
```

### GinibreProducts.Limits.ActualFixedDefect.uniformImageTails_of_counts (component) GinibreProducts/Limits/ActualFixedDefect.lean:114

Combines moderate summability and the high tail, retaining the exact count input explicitly.

```lean
theorem uniformImageTails_of_counts
    {K : ℕ → ℕ} (hK : sublinearFactors K) (s : ℕ) (hs : 0 < s)
    (owner : ∀ h E (q : Classes E s (E - h)),
      (presentation q).Pair × Bool ≃ Fin (2 * E))
    (d : ∀ h E, Classes E s (E - h) → Fin s → ℕ)
    (S : ∀ h E (q : Classes E s (E - h)),
      SideIncidence (Edge := (presentation q).Pair) (d h E q))
```

## 6.1 One face [one-face] baseline line 1364

\label{one-face}
For \(n\geq1\),
\begin{align}
\mathfrak F_{K,-1}(n) &= [z^n]F_K(z),
\label{one-face-tree-exact}
\\
\mathfrak F_{K,0}(n) &= \frac{K(K+1)}{2} [t^{n-2}] \frac{(1+t)^{(K+1)n-1}}{1-Kt}.
\label{one-face-cycle-exact}
\end{align}

The tree coefficients are given by \eqref{Fuss-Catalan-coefficients}, and the cycle coefficient is zero when \(n=1\). If \(K=K_N=o(N)\), then, locally uniformly for \(x=n/a_N\in(0,\infty)\),
\begin{align}
N\lambda_K^{-n}\mathfrak F_{K,-1}(n) &= \frac{1}{2\sqrt\pi\,x^{3/2}}+o(1),
\label{one-face-tree-limit}
\\
\lambda_K^{-n}\mathfrak F_{K,0}(n) &= \frac14+o(1).
\label{one-face-cycle-limit}
\end{align}

### GinibreProducts.fussCatalanCoefficient_closed (component) GinibreProducts/Series/FussCoefficients.lean:99

Closed binomial Fuss-Catalan coefficient used in the exact tree formula.

```lean
theorem fussCatalanCoefficient_closed (K m : ℕ) :
    fussCatalanCoefficient K m = Nat.choose ((K + 1) * m) m / (K * m + 1) :=
```

### GinibreProducts.Ribbon.connectedGraphDefectCount_tree_formula (component) GinibreProducts/Ribbon/TraceTreeCounting.lean:161

The exact original tree and cycle counts, their closed coefficient formulas, the n=1 convention, and the uniform tree and cycle limits are separate linked results.

```lean
theorem connectedGraphDefectCount_tree_formula {s : ℕ} (K : ℕ) [NeZero K]
    (n : Fin s → ℕ) (hs : 0 < s) (hn : ∀ j : Fin s, 0 < n j) :
    connectedGraphDefectCount K n (-1) =
      if s = 1 then fussCatalanCoefficient K (∑ j : Fin s, n j) else 0 := by
```

### GinibreProducts.oneFaceCycleTerm_uniform_on_window (component) GinibreProducts/Exceptional/CycleUniform.lean:64

Uniform one-face cycle limit on the full moving window.

```lean
theorem oneFaceCycleTerm_uniform_on_window {K : ℕ → ℕ}
    (hK : sublinearFactors K) {ε M : ℝ} (hε : 0 < ε) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      ∀ n : ℕ, 0 < n →
        ε ≤ (n : ℝ) / edgeScale N (K N) →
        (n : ℝ) / edgeScale N (K N) ≤ M →
          |oneFaceCycleTerm (K N) n - (1 / 4 : ℝ)| < η := by
```

### GinibreProducts.ActualCycleCounts.oneFaceCycleCount (component) GinibreProducts/Exceptional/ActualCycleCounts.lean:22

Original one-face zero-defect count, including the actual real multiplicity.

```lean
theorem oneFaceCycleCount (K n : ℕ) (hK : 0 < K) (hn : 0 < n) :
    (connectedGraphDefectCount K (fun _ : Fin 1 => n) (0 : ℤ) : ℚ) =
      oneFaceCycleCoefficient K n := by
```

### GinibreProducts.oneFaceTreeTerm_uniform_on_window (component) GinibreProducts/Exceptional/TreeUniform.lean:148

Uniform tree asymptotic on the full moving window.

```lean
theorem oneFaceTreeTerm_uniform_on_window {K : ℕ → ℕ}
    (hK : sublinearFactors K) {ε M : ℝ} (hε : 0 < ε) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      ∀ n : ℕ, 0 < n →
        ε ≤ (n : ℝ) / edgeScale N (K N) →
        (n : ℝ) / edgeScale N (K N) ≤ M →
          |oneFaceTreeTerm N (K N) n -
            oneFaceTreeCriticalProfile
              ((n : ℝ) / edgeScale N (K N))| < η := by
```

### GinibreProducts.oneFaceCycleCoefficient_eq_generatingFunction (component) GinibreProducts/Exceptional/CycleGeneratingFunction.lean:74

Exact formal-series expression for the one-face cycle coefficient in degree n-2, stated for n >= 2.

```lean
theorem oneFaceCycleCoefficient_eq_generatingFunction
    (K n : ℕ) (hn : 2 ≤ n) :
    oneFaceCycleCoefficient K n =
      (K : ℚ) * (K + 1 : ℚ) / 2 *
        PowerSeries.coeff (n - 2)
          (((1 + PowerSeries.X : PowerSeries ℚ) ^ ((K + 1) * n - 1)) *
            (1 - PowerSeries.C (K : ℚ) * PowerSeries.X : PowerSeries ℚ)⁻¹) := by
```

### GinibreProducts.oneFaceCycleCoefficient_one (component) GinibreProducts/Exceptional/CycleCoefficients.lean:31

Covers the n=1 zero-coefficient convention separately from the n >= 2 generating function.

```lean
@[simp] theorem oneFaceCycleCoefficient_one (K : ℕ) :
    oneFaceCycleCoefficient K 1 = 0 := by
```

## 6.2 Two faces [two-faces] baseline line 1428

\label{two-faces}
For \(n_1,n_2\geq1\),
\begin{equation}
\mathfrak F_{K,0}(n_1,n_2)
=\frac{2Kn_1n_2}{(K+1)(n_1+n_2)}
 \binom{(K+1)n_1}{n_1}\binom{(K+1)n_2}{n_2}.
\label{two-faces-exact}
\end{equation}

Uniformly for \(K\geq1\), as \(n_1,n_2\to\infty\) with \(n_1/n_2\) in a compact subset of \((0,\infty)\),
\begin{equation}
\lambda_K^{-n_1-n_2}\mathfrak F_{K,0}(n_1,n_2) = \frac{\sqrt{n_1n_2}}{\pi(n_1+n_2)} \left(1+O(n_1^{-1}+n_2^{-1})\right).
\label{two-faces-asymptotic}
\end{equation}

### GinibreProducts.twoFaceCycleTerm_uniform_on_window (component) GinibreProducts/Exceptional/CycleUniform.lean:107

Uniform two-face cycle asymptotic on the full moving window.

```lean
theorem twoFaceCycleTerm_uniform_on_window {K : ℕ → ℕ}
    (hK : sublinearFactors K) {ε M : ℝ} (hε : 0 < ε) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      ∀ n : Fin 2 → ℕ, powerWindow N (K N) ε M n →
        |twoFaceCycleTerm (K N) (n 0) (n 1) -
          twoFaceCycleCriticalProfile ((n 0 : ℝ) / edgeScale N (K N))
            ((n 1 : ℝ) / edgeScale N (K N))| < η := by
```

### GinibreProducts.ActualCycleCounts.twoFaceCycleCount (component) GinibreProducts/Exceptional/ActualCycleCounts.lean:34

The original two-face count includes the actual factor 2. Its exact closed form and explicit uniform relative-error rate are linked separately from the moving-window convergence theorem.

```lean
theorem twoFaceCycleCount (K : ℕ) (n : Fin 2 → ℕ)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    (connectedGraphDefectCount K n (0 : ℤ) : ℚ) =
      twoFaceCycleCoefficient K (n 0) (n 1) := by
```

### GinibreProducts.twoFaceCycleCoefficient_eq_closedForm (component) GinibreProducts/Exceptional/CycleBinomial.lean:248

Exact closed binomial form of the two-face cycle coefficient; positive K and powers are explicit.

```lean
theorem twoFaceCycleCoefficient_eq_closedForm (K n₁ n₂ : ℕ)
    (hK : 0 < K) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    twoFaceCycleCoefficient K n₁ n₂ =
      twoFaceCycleClosedForm K n₁ n₂ := by
```

### GinibreProducts.twoFaceCycleClosedTerm_relative_error (component) GinibreProducts/Exceptional/CycleClosedAsymptotic.lean:141

Explicit relative error 1/(3n1)+1/(3n2)+1/(9n1n2), uniform for all positive K,n1,n2; this supplies the stated O(1/n1+1/n2) rate.

```lean
theorem twoFaceCycleClosedTerm_relative_error {K n₁ n₂ : ℕ}
    (hK : 0 < K) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    |twoFaceCycleClosedTerm K n₁ n₂ /
        twoFaceCycleCriticalProfile (n₁ : ℝ) (n₂ : ℝ) - 1| ≤
      1 / (3 * (n₁ : ℝ)) + 1 / (3 * (n₂ : ℝ)) +
        1 / (3 * (n₁ : ℝ)) * (1 / (3 * (n₂ : ℝ))) := by
```

## A.1 Uniform coefficients [uniform-fuss-estimates] baseline line 1526

\label{uniform-fuss-estimates}
For each fixed \(c_0<\infty\), there is \(C=C(c_0)\) such that, for \(K\geq1\), \(\nu,m,M\in\mathbb Z_{\geq0}\), and \(\nu\leq c_0(K+1)\),
\begin{align}
\tau_K^{-\nu}\rho_K^m[z^m]F_K(z)^\nu&\leq C(m+1)^{-3/2},
\label{uniform-F-power}\\
\sum_{m>M}\tau_K^{-\nu}\rho_K^m[z^m]F_K(z)^\nu&\leq C(M+1)^{-1/2}.
\label{uniform-F-tail}
\end{align}

Moreover, for \(m\geq1\),
\begin{align}
b_{K,m}&=\frac{K}{(K+1)((K+1)m-1)}\binom{(K+1)m}{m},
\label{B-coefficient}\\
\rho_K^mb_{K,m}&\leq\frac{C}{K+1}(m+1)^{-3/2},
\label{B-upper-bound}\\
\rho_K^mb_{K,m}&=\frac{\sqrt K}{\sqrt{2\pi}\,(K+1)^{3/2}m^{3/2}}\bigl(1+O(m^{-1})\bigr).
\label{B-asymptotic}
\end{align}

The last error is uniform in \(K\).

### GinibreProducts.fussCatalanBCoefficient_closed (component) GinibreProducts/Series/BivariateChain.lean:326

Exact closed binomial formula for the singular B coefficients.

```lean
theorem fussCatalanBCoefficient_closed [Field R] [CharZero R]
    (K m : ℕ) (hK : 0 < K) (hm : 0 < m) :
    fussCatalanBCoefficient (R := R) K m =
```

### GinibreProducts.uniform_fuss_power_estimates (component) GinibreProducts/Estimates/FussBounds.lean:253

The normalized Fuss power/tail estimates, exact B-coefficient formula and uniform B relative error are separate results. The relative error theorem supplies the paper uniform O(1/m) claim.

```lean
theorem uniform_fuss_power_estimates (c0 : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K ν m M : ℕ), 0 < K →
      (ν : ℝ) ≤ c0 * ((K : ℝ) + 1) →
      normalizedFussPowerCoefficient K ν m ≤ C * sideWeight m ∧
      (∑' j : ℕ, if M < j then normalizedFussPowerCoefficient K ν j else 0) ≤
        C * ((M : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
```

### GinibreProducts.rho_shifted_FussK_coefficient_bound_succWeight (component) GinibreProducts/Estimates/FussBounds.lean:320

Uniform normalized upper bound for the shifted F^K coefficient.

```lean
theorem rho_shifted_FussK_coefficient_bound_succWeight {K : ℕ}
    (hK : 0 < K) (m : ℕ) :
    rho K ^ (m + 1) * PowerSeries.coeff m (fussCatalanSeriesOver ℝ K ^ K) ≤
      ((2 : ℝ) ^ ((3 : ℝ) / 2) * fussPowerBoundConstant 1 / ((K : ℝ) + 1)) *
        sideWeight (m + 1) := by
```

### GinibreProducts.normalizedBCoefficient_relative_error (component) GinibreProducts/Estimates/BCoefficientAsymptotic.lean:83

Explicit uniform relative error at most 2/m.

```lean
theorem normalizedBCoefficient_relative_error {K m : ℕ}
    (hK : 0 < K) (hm : 0 < m) :
    |normalizedBCoefficient K m / bCoefficientLeading K m - 1| ≤
      2 / (m : ℝ) := by
```

## B.1 A convolution estimate [side-convolution-bound] baseline line 1567

\label{side-convolution-bound}
Let \(n,\ell_1,\ell_2\in\mathbb Z_{\geq0}\), and put \(c=\ell_1/4\). Then
\begin{align}
&n\sum_{\substack{x_1+\cdots+x_{\ell_1+\ell_2}=n\\x_i\geq0}}
\prod_{i\leq\ell_1}(x_i+1)^{-3/4}
\prod_{i>\ell_1}(x_i+1)^{-3/2} \notag\\
&\qquad\leq C^{\ell_1+\ell_2}\sqrt{c+1}
\left[e\left(1+\frac n{c+1}\right)\right]^c.
\label{side-convolution-estimate}
\end{align}

### GinibreProducts.side_convolution_estimate (component) GinibreProducts/Estimates/SingularFaceBound.lean:344

The ordered antidiagonal theorem is the literal face-assignment sum in the manuscript, with an explicit universal constant and the same singular/regular exponents.

```lean
theorem side_convolution_estimate
    (singular regular n : ℕ) :
    (n : ℝ) *
      (∑ x ∈ Finset.Nat.antidiagonalTuple
          (List.replicate singular singularSideWeight ++
            List.replicate regular sideWeight).length n,
        ∏ i : Fin (List.replicate singular singularSideWeight ++
            List.replicate regular sideWeight).length,
          ((List.replicate singular singularSideWeight ++
            List.replicate regular sideWeight).get i) (x i)) ≤
      (1024 : ℝ) ^ (singular + regular) * faceGrowthTarget singular n := by
```

### GinibreProducts.nat_mul_mixedFaceConvolution_le (component) GinibreProducts/Estimates/SingularFaceBound.lean:313

Equivalent mixed-convolution estimate including the marking factor n.

```lean
theorem nat_mul_mixedFaceConvolution_le
    (singular regular n : ℕ) :
    (n : ℝ) * mixedFaceConvolution singular regular n ≤
      (1024 : ℝ) ^ (singular + regular) * faceGrowthTarget singular n := by
```
