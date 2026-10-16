import GinibreProducts.Ribbon.RibbonPruning

/-!
# A common witness for all data of actual leaf pruning

The history is indexed by the literal transport, including its corner map.
Consequently boundary first returns, deleted-strip contractions and inherited
orientations can all be proved for the same pruning witness.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

namespace RibbonPruningTransport

/-- A transport obtained by the actual local flag leaf operation. -/
inductive IsLeafPruning : {F H : FiniteOrientedRibbon} →
    RibbonPruningTransport F H → Prop
  | refl (F : FiniteOrientedRibbon) : IsLeafPruning (RibbonPruningTransport.refl F)
  | leaf (F : FiniteOrientedRibbon) (D : F.map.LocalLeafData)
      {H : FiniteOrientedRibbon} (tail : RibbonPruningTransport (F.removeLeaf D) H)
      (history : IsLeafPruning tail) : IsLeafPruning ((F.leafTransport D).trans tail)

end RibbonPruningTransport

namespace FiniteMultigraph

variable (G : FiniteMultigraph)

/-- The finite incidence pruning is realized by a single literal flag
history, with its natural quotient inclusions. -/
theorem exists_ribbon_after_reduction_with_history {S T : Finset G.Vertex}
    (red : G.LowDegreeReduction S T) :
    ∀ (_hconn : G.IsInducedConnected S) (_htwo : G.IsTwoClosed T)
      (_hne : T.Nonempty) (F : FiniteOrientedRibbon)
      (e : IncidenceEquiv F.graph (G.inducedGraph S)),
    ∃ H : FiniteOrientedRibbon,
      ∃ eH : IncidenceEquiv H.graph (G.inducedGraph T),
      ∃ t : RibbonPruningTransport F H,
        t.IncidenceNaturality G e eH ∧ t.IsLeafPruning := by
  induction red with
  | refl S =>
      intro _ _ _ F e
      exact ⟨F, e, RibbonPruningTransport.refl F,
        RibbonPruningTransport.incidenceNaturality_refl F G e,
        RibbonPruningTransport.IsLeafPruning.refl F⟩
  | @delete S T v hv hlow tail ih =>
      intro hconn htwo hne F e
      have hTnext : T ⊆ G.deleteVertex S v :=
        LowDegreeReduction.result_subset G tail
      have hnext : (G.deleteVertex S v).Nonempty := by
        obtain ⟨w, hw⟩ := hne
        exact ⟨w, hTnext hw⟩
      have hdegree : G.retainedDegree S v = 1 :=
        G.retainedDegree_eq_one_of_isInducedConnected_of_lt_two
          S v hconn hv hlow hnext
      have hcurrent : F.graph.Connected :=
        e.symm.connected_map (G.inducedGraph_connected S hconn)
      let curv : F.graph.Vertex := e.vertices.symm ⟨v, hv⟩
      have hcurdegree : F.graph.degree curv = 1 := by
        rw [e.degree_eq, show e.vertices curv = ⟨v, hv⟩ from
          e.vertices.apply_symm_apply _]
        rw [G.inducedGraph_degree]
        exact hdegree
      have hTS : T ⊆ S := fun w hw =>
        Finset.mem_of_mem_erase (hTnext hw)
      have hhigh : ∃ w : F.graph.Vertex, 2 ≤ F.graph.degree w := by
        obtain ⟨w, hw⟩ := hne
        refine ⟨e.vertices.symm ⟨w, hTS hw⟩, ?_⟩
        rw [e.degree_eq, e.vertices.apply_symm_apply, G.inducedGraph_degree]
        exact (htwo w hw).trans (G.retainedDegree_mono hTS w)
      obtain ⟨D, hD⟩ := F.map.exists_leafData_of_degree_one
        curv hcurdegree hcurrent hhigh
      have hDe : e.vertices (Quotient.mk F.map.vertexSetoid D.c) = ⟨v, hv⟩ := by
        rw [hD]
        exact e.vertices.apply_symm_apply _
      let Fnext := F.removeLeaf D
      let enext : IncidenceEquiv Fnext.graph
          (G.inducedGraph (G.deleteVertex S v)) :=
        G.ribbonLeafIncidenceStep hv F e D hDe
      have hconnNext : G.IsInducedConnected (G.deleteVertex S v) :=
        G.isInducedConnected_delete_of_degree_lt_two S v hconn hv hlow hnext
      obtain ⟨H, eH, tH, hNatural, hHistory⟩ := ih hconnNext htwo hne Fnext enext
      exact ⟨H, eH, (F.leafTransport D).trans tH,
        (G.ribbonLeafIncidenceStep_natural hv F e D hDe).trans hNatural,
        RibbonPruningTransport.IsLeafPruning.leaf F D tH hHistory⟩

end FiniteMultigraph

namespace FiniteOrientedRibbon

/-- The canonical incidence two-core carries one common actual pruning
history for all subsequent ribbon and corner transport theorems. -/
theorem exists_ribbon_twoCore_with_history (F : FiniteOrientedRibbon)
    (hconn : F.graph.Connected) (hne : F.graph.twoCoreVertices.Nonempty) :
    ∃ H : FiniteOrientedRibbon,
      ∃ t : RibbonPruningTransport F H,
      ∃ e : FiniteMultigraph.IncidenceEquiv H.graph
          (F.graph.inducedGraph F.graph.twoCoreVertices),
        (∀ v, (e.vertices v).val = t.vertexEmbedding v) ∧
        (∀ h, (e.darts h).val = t.halfedgeEmbedding h) ∧
        t.IsLeafPruning ∧
        (∀ v, 2 ≤ H.graph.degree v) ∧ H.graph.defect = F.graph.defect := by
  obtain ⟨H, e, t, hNatural, hHistory⟩ :=
    F.graph.exists_ribbon_after_reduction_with_history
      F.graph.exists_reduction_to_twoCore
      ((F.graph.connected_iff_isInducedConnected_univ).mp hconn)
      F.graph.twoCore_isTwoClosed hne F
      (FiniteMultigraph.IncidenceEquiv.induced_univ F.graph)
  refine ⟨H, t, e, hNatural.vertices, hNatural.darts, hHistory, ?_, ?_⟩
  · intro v
    rw [e.degree_eq]
    exact F.graph.inducedGraph_twoCore_minDegree (e.vertices v)
  · exact e.defect_eq.trans (F.graph.inducedGraph_twoCore_defect
      ((F.graph.connected_iff_isInducedConnected_univ).mp hconn) hne)

end FiniteOrientedRibbon
end
end GinibreProducts.Ribbon
