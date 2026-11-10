import GinibreProducts.Ribbon.FlagLeafPruning
import GinibreProducts.Ribbon.FlagDegreeOne
import GinibreProducts.Ribbon.FlagLeafGraph
import GinibreProducts.Ribbon.FlagLeafFaces

set_option autoImplicit false

section

/-! A graph leaf supplies the actual flag-leaf conditions. The only excluded
case is a whole connected component consisting of one isolated edge. A
surviving vertex of degree at least two excludes that case. -/


namespace GinibreProducts.Ribbon.FiniteMultigraph

variable (G : FiniteMultigraph)

theorem incident_eq_of_degree_one (v : G.Vertex) (hdegree : G.degree v = 1)
    {d e : G.Dart} (hd : G.vertex d = v) (he : G.vertex e = v) : d = e := by
  classical
  change (Finset.univ.filter fun q => G.vertex q = v).card = 1 at hdegree
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hdegree
  have hdm : d ∈ Finset.univ.filter (fun q => G.vertex q = v) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩
  have hem : e ∈ Finset.univ.filter (fun q => G.vertex q = v) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  rw [hq] at hdm hem
  exact (Finset.mem_singleton.mp hdm).trans (Finset.mem_singleton.mp hem).symm

/-- If both ends of a connected component have degree one, the component is
one edge. Thus a connected graph with any degree-two-or-higher vertex has a
nonleaf neighbor at every leaf. -/
theorem opposite_degree_ne_one_of_connected_high (d : G.Dart)
    (hdegree : G.degree (G.vertex d) = 1) (hconn : G.Connected)
    (hhigh : ∃ w : G.Vertex, 2 ≤ G.degree w) :
    G.degree (G.vertex (G.edgeFlip d)) ≠ 1 := by
  intro hother
  have hpair (z : G.Vertex) : z = G.vertex d ∨ z = G.vertex (G.edgeFlip d) := by
    have hpath := hconn.2 (G.vertex d) z
    change Relation.ReflTransGen G.Adjacent (G.vertex d) z at hpath
    induction hpath with
    | refl => exact Or.inl rfl
    | @tail x y _ hxy ih =>
        rcases hxy with ⟨e, he, hey⟩
        rcases ih with ih | ih
        · have hed : e = d :=
            G.incident_eq_of_degree_one _ hdegree (he.trans ih) rfl
          subst e
          exact Or.inr hey.symm
        · have hed : e = G.edgeFlip d :=
            G.incident_eq_of_degree_one _ hother (he.trans ih) rfl
          subst e
          exact Or.inl (by simpa only [G.involutive d] using hey.symm)
  obtain ⟨w, hw⟩ := hhigh
  rcases hpair w with h | h
  · rw [h, hdegree] at hw
    omega
  · rw [h, hother] at hw
    omega

end GinibreProducts.Ribbon.FiniteMultigraph

namespace GinibreProducts.Ribbon.FlagMap

variable {α : Type} (M : FlagMap α) [Fintype α]

/-- The actual flag involutions at a graph leaf agree on its two flags. -/
theorem r1_eq_r2_of_degree_one (c : α)
    (hdegree : M.toMultigraph.degree (Quotient.mk M.vertexSetoid c) = 1) :
    M.r1 c = M.r2 c := by
  have heq : (Quotient.mk M.halfedgeSetoid c : M.Halfedge) =
      Quotient.mk M.halfedgeSetoid (M.r1 c) := by
    exact M.toMultigraph.incident_eq_of_degree_one _ hdegree rfl
      (Quotient.sound (M.vertexSetoid.symm (M.vertex_r1 c)))
  have h := Quotient.exact heq
  change c = M.r1 c ∨ M.r2 c = M.r1 c at h
  rcases h with h | h
  · exact (M.free1 c h.symm).elim
  · exact h.symm

/-- A leaf in a connected map with a surviving nonleaf vertex has the
nonisolated local configuration required by the ribbon splice. -/
def localLeafDataOfDegreeOneConnectedHigh (c : α)
    (hdegree : M.toMultigraph.degree (Quotient.mk M.vertexSetoid c) = 1)
    (hconn : M.toMultigraph.Connected)
    (hhigh : ∃ w : M.toMultigraph.Vertex, 2 ≤ M.toMultigraph.degree w) :
    M.LocalLeafData where
  c := c
  leaf := M.r1_eq_r2_of_degree_one c hdegree
  nonisolated := by
    intro hbad
    have hother := M.degree_eq_one_of_r1_eq_r2 (M.r0 c) hbad
    exact M.toMultigraph.opposite_degree_ne_one_of_connected_high
      (Quotient.mk M.halfedgeSetoid c) hdegree hconn hhigh hother

/-- Every graph leaf admits the explicit flag-leaf operation as soon as a
nonleaf vertex remains in its connected component. -/
theorem exists_leafData_of_degree_one (v : M.toMultigraph.Vertex)
    (hdegree : M.toMultigraph.degree v = 1)
    (hconn : M.toMultigraph.Connected)
    (hhigh : ∃ w : M.toMultigraph.Vertex, 2 ≤ M.toMultigraph.degree w) :
    ∃ D : M.LocalLeafData, (Quotient.mk M.vertexSetoid D.c : M.Vertex) = v := by
  obtain ⟨c, rfl⟩ := Quotient.exists_rep v
  exact ⟨M.localLeafDataOfDegreeOneConnectedHigh c hdegree hconn hhigh, rfl⟩

end GinibreProducts.Ribbon.FlagMap

end

/-! Exact graph consequences of the actual ribbon leaf operation. -/


namespace GinibreProducts.Ribbon.FlagMap.LocalLeafData

variable {α : Type} {M : FlagMap α} [Fintype α] (D : M.LocalLeafData)

noncomputable local instance : Fintype M.Vertex := M.toMultigraph.vertexFintype
noncomputable local instance : DecidableEq M.Vertex := M.toMultigraph.vertexDecidableEq

theorem leaf_vertex_degree :
    M.toMultigraph.degree (Quotient.mk M.vertexSetoid D.c) = 1 :=
  M.degree_eq_one_of_r1_eq_r2 D.c D.leaf

theorem remaining_vertices_nonempty :
    (Finset.univ.erase (Quotient.mk M.vertexSetoid D.c)).Nonempty := by
  classical
  refine ⟨Quotient.mk M.vertexSetoid D.x, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
  exact D.vertex_ne_leaf_of_alive D.x_alive

theorem graph_connected (hconn : M.toMultigraph.Connected) : D.graph.Connected := by
  classical
  apply M.toMultigraph.inducedGraph_connected
  apply M.toMultigraph.isInducedConnected_delete_of_degree_lt_two
    Finset.univ (Quotient.mk M.vertexSetoid D.c)
    ((M.toMultigraph.connected_iff_isInducedConnected_univ).mp hconn)
    (Finset.mem_univ _) _ D.remaining_vertices_nonempty
  rw [M.toMultigraph.retainedDegree_univ, D.leaf_vertex_degree]
  exact Nat.one_lt_two

theorem map_graph_connected (hconn : M.toMultigraph.Connected) :
    D.map.toMultigraph.Connected :=
  D.graphEquiv.symm.connected_map (D.graph_connected hconn)

theorem graph_edgeVertex_balance (hconn : M.toMultigraph.Connected) :
    M.toMultigraph.edgeCount + Fintype.card D.graph.Vertex =
      D.graph.edgeCount + Fintype.card M.toMultigraph.Vertex := by
  classical
  have hlow : M.toMultigraph.retainedDegree Finset.univ
      (Quotient.mk M.vertexSetoid D.c) < 2 := by
    rw [M.toMultigraph.retainedDegree_univ, D.leaf_vertex_degree]
    exact Nat.one_lt_two
  have h := M.toMultigraph.delete_edgeVertex_balance
    Finset.univ (Quotient.mk M.vertexSetoid D.c)
    ((M.toMultigraph.connected_iff_isInducedConnected_univ).mp hconn)
    (Finset.mem_univ _) hlow D.remaining_vertices_nonempty
  rw [M.toMultigraph.inducedRetainedEdges_univ] at h
  simp only [Finset.card_univ] at h
  change M.toMultigraph.edgeCount +
      Fintype.card (M.toMultigraph.inducedGraph
        (Finset.univ.erase (Quotient.mk M.vertexSetoid D.c))).Vertex =
    (M.toMultigraph.inducedGraph
      (Finset.univ.erase (Quotient.mk M.vertexSetoid D.c))).edgeCount +
        Fintype.card M.toMultigraph.Vertex
  rw [M.toMultigraph.inducedGraph_vertexCard,
    M.toMultigraph.inducedGraph_edgeCount]
  exact h

theorem map_edgeCount_add_one (hconn : M.toMultigraph.Connected) :
    D.map.toMultigraph.edgeCount + 1 = M.toMultigraph.edgeCount := by
  have hbalance := D.graph_edgeVertex_balance hconn
  have hvertices := D.map_card_vertex_add_one
  rw [← D.graphEquiv.card_vertex_eq, ← D.graphEquiv.edgeCount_eq] at hbalance
  omega

/-- The integer edge-minus-vertex defect is exactly invariant. -/
theorem map_defect (hconn : M.toMultigraph.Connected) :
    D.map.toMultigraph.defect = M.toMultigraph.defect := by
  have hedge := D.map_edgeCount_add_one hconn
  have hvertex := D.map_card_vertex_add_one
  unfold FiniteMultigraph.defect
  omega

/-- Reattach a leaf by joining each original vertex to its projection onto the
retained graph, then lift the path between the projections. -/
theorem graph_connected_of_map_graph_connected
    (hconn : D.map.toMultigraph.Connected) : M.toMultigraph.Connected := by
  classical
  let G := M.toMultigraph
  let leaf : G.Vertex := Quotient.mk M.vertexSetoid D.c
  let root : G.Vertex := Quotient.mk M.vertexSetoid D.x
  have hroot : root ≠ leaf := D.vertex_ne_leaf_of_alive D.x_alive
  let retained (v : G.Vertex) (hv : v ≠ leaf) : D.graph.Vertex :=
    ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩⟩
  let project (v : G.Vertex) : D.graph.Vertex :=
    if h : v = leaf then retained root hroot else retained v h
  let edge : G.Dart := Quotient.mk M.halfedgeSetoid D.c
  have htarget : G.vertex (G.edgeFlip edge) = root :=
    Quotient.sound (M.vertex_r1 D.a)
  have hlink (v : G.Vertex) : G.Reachable v (project v).val ∧
      G.Reachable (project v).val v := by
    by_cases hv : v = leaf
    · subst v
      simp only [project, dif_pos rfl, retained]
      exact ⟨Relation.ReflTransGen.single ⟨edge, rfl, htarget⟩,
        Relation.ReflTransGen.single ⟨G.edgeFlip edge, htarget,
          congrArg G.vertex (G.edgeFlip_edgeFlip edge)⟩⟩
    · simp only [project, dif_neg hv, retained]
      exact ⟨.refl, .refl⟩
  refine ⟨⟨root⟩, fun u v => (hlink u).1.trans ?_⟩
  have hpath : G.Reachable (project u).val (project v).val :=
    Relation.ReflTransGen.lift (fun w : D.graph.Vertex => w.val)
      (fun _ _ hab => by
        obtain ⟨d, hd, hd'⟩ := hab
        exact ⟨d.val, congrArg Subtype.val hd, congrArg Subtype.val hd'⟩)
      _ _ ((D.graphEquiv.connected_map hconn).2 (project u) (project v))
  exact hpath.trans (hlink v).2

end GinibreProducts.Ribbon.FlagMap.LocalLeafData
