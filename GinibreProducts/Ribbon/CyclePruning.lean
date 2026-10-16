import GinibreProducts.Ribbon.RibbonPruning
import GinibreProducts.Ribbon.CycleReduction

/-!
# The actual zero-defect ribbon core

Pruning a connected zero-defect ribbon leaves a nonempty connected core.
Its actual vertices all have degree two.  The face quotient transported
through its leaf deletions and degree-two splices is therefore equivalent
to either one point or two points.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FiniteOrientedRibbon

noncomputable section

theorem exists_cycle_core (F : FiniteOrientedRibbon)
    (hconn : F.graph.Connected) (hdefect : F.graph.defect = 0) :
    ∃ H : FiniteOrientedRibbon,
      ∃ t : RibbonPruningTransport F H,
      ∃ e : FiniteMultigraph.IncidenceEquiv H.graph
          (F.graph.inducedGraph F.graph.twoCoreVertices),
        (∀ v, (e.vertices v).val = t.vertexEmbedding v) ∧
        (∀ h, (e.darts h).val = t.halfedgeEmbedding h) ∧
        H.graph.Connected ∧ H.graph.defect = 0 ∧
        (∀ v, H.graph.degree v = 2) := by
  have hfull := (F.graph.connected_iff_isInducedConnected_univ).mp hconn
  have hmore : Fintype.card F.graph.Vertex ≤ F.graph.edgeCount := by
    unfold FiniteMultigraph.defect at hdefect
    omega
  have hne := F.graph.twoCoreVertices_nonempty_of_connected_edgeCard_ge_vertexCard
    hfull hmore
  obtain ⟨H, t, e, hv, hd, hmin, hdef⟩ := F.exists_ribbon_twoCore_natural hconn hne
  have hconnH : H.graph.Connected :=
    e.symm.connected_map (F.graph.inducedGraph_connected _
      (F.graph.twoCore_isInducedConnected hfull hne))
  have hzero : H.graph.defect = 0 := hdef.trans hdefect
  exact ⟨H, t, e, hv, hd, hconnH, hzero,
    H.graph.degree_eq_two_of_minDegree_two_of_defect_eq_zero hmin hzero⟩

/-- Classification of the original face quotient, including all its pruned
trees, by actual composed ribbon face equivalences. -/
theorem zeroDefect_faceEquiv_bool_or_punit (F : FiniteOrientedRibbon)
    (hconn : F.graph.Connected) (hdefect : F.graph.defect = 0) :
    Nonempty (F.map.Face ≃ Bool) ∨ Nonempty (F.map.Face ≃ PUnit.{1}) := by
  obtain ⟨H, t, _e, _hv, _hd, hc, _hz, hdegree⟩ := F.exists_cycle_core hconn hdefect
  rcases H.cycle_face_equiv_bool_or_punit hc hdegree with he | he
  · obtain ⟨e⟩ := he
    exact Or.inl ⟨t.faces.trans e⟩
  · obtain ⟨e⟩ := he
    exact Or.inr ⟨t.faces.trans e⟩

theorem zeroDefect_faceCard_eq_one_or_two (F : FiniteOrientedRibbon)
    (hconn : F.graph.Connected) (hdefect : F.graph.defect = 0) :
    Nat.card F.map.Face = 1 ∨ Nat.card F.map.Face = 2 := by
  rcases F.zeroDefect_faceEquiv_bool_or_punit hconn hdefect with he | he
  · obtain ⟨e⟩ := he
    exact Or.inr ((Nat.card_congr e).trans (by simp))
  · obtain ⟨e⟩ := he
    exact Or.inl ((Nat.card_congr e).trans (by simp))

end
end GinibreProducts.Ribbon.FiniteOrientedRibbon
