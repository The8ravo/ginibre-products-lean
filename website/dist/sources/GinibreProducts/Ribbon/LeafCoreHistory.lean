import GinibreProducts.Ribbon.PruningHistory

/-!
# The canonical core of an actual leaf-pruning history

Every literal ribbon leaf step deletes a vertex of retained incidence degree
one in the original graph.  Carrying its natural incidence chart through the
history gives an original low-degree reduction.  A terminal ribbon of minimum
degree two therefore represents precisely the original canonical two-core,
with the same surviving vertex and dart inclusions.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

namespace RibbonPruningTransport

open FiniteMultigraph

variable {F H : FiniteOrientedRibbon} {t : RibbonPruningTransport F H}

/-- An actual leaf history induces a legal low-degree deletion sequence in
any ambient incidence chart, preserving its literal vertex and dart maps. -/
theorem IsLeafPruning.exists_incidence_reduction (history : t.IsLeafPruning) :
    ∀ (G : FiniteMultigraph) (S : Finset G.Vertex)
      (eF : IncidenceEquiv F.graph (G.inducedGraph S)),
    ∃ T : Finset G.Vertex,
      ∃ eH : IncidenceEquiv H.graph (G.inducedGraph T),
        G.LowDegreeReduction S T ∧ t.IncidenceNaturality G eF eH := by
  induction history with
  | refl F =>
      intro G S eF
      exact ⟨S, eF, .refl S, incidenceNaturality_refl F G eF⟩
  | leaf F D tail _ ih =>
      intro G S eF
      let c : F.graph.Vertex := Quotient.mk F.map.vertexSetoid D.c
      let v : G.Vertex := (eF.vertices c).val
      have hv : v ∈ S := (eF.vertices c).property
      have hD : eF.vertices (Quotient.mk F.map.vertexSetoid D.c) =
          (⟨v, hv⟩ : (G.inducedGraph S).Vertex) := by
        apply Subtype.ext
        rfl
      have hdegree := eF.degree_eq c
      rw [G.inducedGraph_degree] at hdegree
      have hlow : G.retainedDegree S v < 2 := by
        change G.retainedDegree S (eF.vertices c).val < 2
        rw [← hdegree]
        change F.map.toMultigraph.degree
          (Quotient.mk F.map.vertexSetoid D.c) < 2
        rw [F.map.degree_eq_one_of_r1_eq_r2 D.c D.leaf]
        exact Nat.one_lt_two
      let eNext : IncidenceEquiv (F.removeLeaf D).graph
          (G.inducedGraph (G.deleteVertex S v)) :=
        G.ribbonLeafIncidenceStep hv F eF D hD
      obtain ⟨T, eH, hred, hNatural⟩ := ih G (G.deleteVertex S v) eNext
      exact ⟨T, eH, .delete v hv hlow hred,
        (G.ribbonLeafIncidenceStep_natural hv F eF D hD).trans hNatural⟩

/-- The terminal incidence chart is forced to be the canonical two-core of
the original graph as soon as the actual final ribbon has minimum degree two.
Both maps are those of the given pruning transport. -/
theorem IsLeafPruning.exists_twoCore_incidenceEquiv (history : t.IsLeafPruning)
    (hmin : ∀ v, 2 ≤ H.graph.degree v) :
    ∃ e : IncidenceEquiv H.graph (F.graph.inducedGraph F.graph.twoCoreVertices),
      (∀ v, (e.vertices v).val = t.vertexEmbedding v) ∧
      (∀ d, (e.darts d).val = t.halfedgeEmbedding d) := by
  obtain ⟨T, eH, hred, hNatural⟩ := history.exists_incidence_reduction
    F.graph Finset.univ (IncidenceEquiv.induced_univ F.graph)
  have hclosed : F.graph.IsTwoClosed T := by
    intro v hv
    have h := hmin (eH.vertices.symm ⟨v, hv⟩)
    rw [eH.degree_eq, eH.vertices.apply_symm_apply, F.graph.inducedGraph_degree] at h
    exact h
  have hT : T = F.graph.twoCoreVertices :=
    F.graph.terminal_reduction_eq_twoCore hred hclosed
  subst T
  exact ⟨eH, hNatural.vertices, hNatural.darts⟩

local instance finalVertexFintype : Fintype H.map.Vertex := H.graph.vertexFintype

local instance initialVertexDecidableEq : DecidableEq F.map.Vertex :=
  F.graph.vertexDecidableEq

/-- The surviving original vertices of any terminal actual leaf history are
exactly the original canonical two-core. -/
theorem IsLeafPruning.image_vertexEmbedding_eq_twoCore (history : t.IsLeafPruning)
    (hmin : ∀ v, 2 ≤ H.graph.degree v) :
    Finset.image (t.vertexEmbedding : H.graph.Vertex → F.graph.Vertex)
      Finset.univ = F.graph.twoCoreVertices := by
  classical
  obtain ⟨e, hVertices, _⟩ := history.exists_twoCore_incidenceEquiv hmin
  ext v
  constructor
  · intro hv
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
    rw [← hVertices w]
    exact (e.vertices w).property
  · intro hv
    let w : H.graph.Vertex := e.vertices.symm ⟨v, hv⟩
    apply Finset.mem_image.mpr
    refine ⟨w, Finset.mem_univ _, ?_⟩
    exact (hVertices w).symm.trans
      (congrArg Subtype.val (e.vertices.apply_symm_apply ⟨v, hv⟩))

end RibbonPruningTransport
end
end GinibreProducts.Ribbon
