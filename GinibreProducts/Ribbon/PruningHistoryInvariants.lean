import GinibreProducts.Ribbon.PruningHistory
import GinibreProducts.Ribbon.AttachedTreeFlagMap

/-! All corner and direction invariants belong to one actual leaf-pruning
history. No separate existential choices of pruning transports are combined. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

namespace RibbonPruningTransport

variable {F H : FiniteOrientedRibbon} {t : RibbonPruningTransport F H}

theorem IsLeafPruning.contractsDeletedEdges (history : t.IsLeafPruning) :
    t.ContractsDeletedEdges := by
  induction history with
  | refl F => exact contractsDeletedEdges_refl F
  | leaf F D tail _ ih => exact (F.leafTransport_contractsDeletedEdges D).trans ih

theorem IsLeafPruning.contractsDeletedSides (history : t.IsLeafPruning) :
    t.ContractsDeletedSides := by
  induction history with
  | refl F => exact contractsDeletedSides_refl F
  | leaf F D tail _ ih => exact (F.leafTransport_contractsDeletedSides D).trans ih

theorem IsLeafPruning.deletedStripOrientation (history : t.IsLeafPruning) :
    t.DeletedStripOrientation := by
  induction history with
  | refl F => exact deletedStripOrientation_refl F
  | leaf F D tail _ ih => exact (F.leafTransport_deletedStripOrientation D).trans ih

theorem IsLeafPruning.corner_orientation_invariants (history : t.IsLeafPruning) :
    t.ContractsDeletedEdges ∧ t.ContractsDeletedSides ∧ t.DeletedStripOrientation :=
  ⟨history.contractsDeletedEdges, history.contractsDeletedSides, history.deletedStripOrientation⟩

end RibbonPruningTransport

namespace FiniteMultigraph

variable (G : FiniteMultigraph)

theorem exists_ribbon_after_reduction_with_all_invariants {S T : Finset G.Vertex}
    (red : G.LowDegreeReduction S T)
    (hconn : G.IsInducedConnected S) (htwo : G.IsTwoClosed T)
    (hne : T.Nonempty) (F : FiniteOrientedRibbon)
    (e : IncidenceEquiv F.graph (G.inducedGraph S)) :
    ∃ H : FiniteOrientedRibbon,
      ∃ eH : IncidenceEquiv H.graph (G.inducedGraph T),
      ∃ t : RibbonPruningTransport F H,
        t.IncidenceNaturality G e eH ∧ t.IsLeafPruning ∧
          t.ContractsDeletedEdges ∧ t.ContractsDeletedSides ∧ t.DeletedStripOrientation := by
  obtain ⟨H, eH, t, hNatural, hHistory⟩ :=
    G.exists_ribbon_after_reduction_with_history red hconn htwo hne F e
  exact ⟨H, eH, t, hNatural, hHistory, hHistory.contractsDeletedEdges,
    hHistory.contractsDeletedSides, hHistory.deletedStripOrientation⟩

end FiniteMultigraph

namespace FiniteOrientedRibbon

/-- The canonical core has one common witness for its natural incidence
maps, actual leaf history, corner contractions, and original strip directions. -/
theorem exists_ribbon_twoCore_with_all_invariants (F : FiniteOrientedRibbon)
    (hconn : F.graph.Connected) (hne : F.graph.twoCoreVertices.Nonempty) :
    ∃ H : FiniteOrientedRibbon,
      ∃ t : RibbonPruningTransport F H,
      ∃ e : FiniteMultigraph.IncidenceEquiv H.graph
          (F.graph.inducedGraph F.graph.twoCoreVertices),
        t.IncidenceNaturality F.graph
            (FiniteMultigraph.IncidenceEquiv.induced_univ F.graph) e ∧
          t.IsLeafPruning ∧ t.ContractsDeletedEdges ∧ t.ContractsDeletedSides ∧
          t.DeletedStripOrientation ∧
          (∀ v, 2 ≤ H.graph.degree v) ∧ H.graph.defect = F.graph.defect := by
  obtain ⟨H, e, t, hNatural, hHistory, hEdges, hSides, hOrientation⟩ :=
    F.graph.exists_ribbon_after_reduction_with_all_invariants
      F.graph.exists_reduction_to_twoCore
      ((F.graph.connected_iff_isInducedConnected_univ).mp hconn)
      F.graph.twoCore_isTwoClosed hne F
      (FiniteMultigraph.IncidenceEquiv.induced_univ F.graph)
  refine ⟨H, t, e, hNatural, hHistory, hEdges, hSides, hOrientation, ?_, ?_⟩
  · intro v
    rw [e.degree_eq]
    exact F.graph.inducedGraph_twoCore_minDegree (e.vertices v)
  · exact e.defect_eq.trans (F.graph.inducedGraph_twoCore_defect
      ((F.graph.connected_iff_isInducedConnected_univ).mp hconn) hne)

end FiniteOrientedRibbon
end
end GinibreProducts.Ribbon
