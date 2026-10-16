import GinibreProducts.Ribbon.FlagLeafPruning
import GinibreProducts.Ribbon.FlagDegreeOne

/-! A graph leaf supplies the actual flag-leaf conditions. The only excluded
case is a whole connected component consisting of one isolated edge. A
surviving vertex of degree at least two excludes that case. -/

set_option autoImplicit false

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

/-- A degree-one incidence cannot have both ends at its leaf vertex. -/
theorem opposite_ne_of_degree_one (d : G.Dart)
    (hdegree : G.degree (G.vertex d) = 1) :
    G.vertex (G.edgeFlip d) ≠ G.vertex d := by
  intro heq
  exact G.fixedpointfree d
    (G.incident_eq_of_degree_one _ hdegree heq rfl)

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
