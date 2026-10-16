import GinibreProducts.Ribbon.TraceReductionComparison
import GinibreProducts.Ribbon.SuppressionSideNaturality
import GinibreProducts.Ribbon.MarkedFlagIsoUniqueness

/-!
# The marked reduced class is independent of the actual reduction order

The core comparison preserves the contracted original corners. Its
suppression comparison preserves actual side ownership. Thus the same
original upper-turn mark becomes the same oriented reduced flag under the
comparison, and standard marked presentations determine one actual class.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.TraceReducedCore
noncomputable section

open TraceExpansion

variable {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}
    (D E : TraceReducedCore K n M)

theorem exists_markedComparison (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    ∃ r : FlagIso D.reduced.map E.reduced.map,
      (∀ j, r.equiv (D.mark hK hn j) = E.mark hK hn j) ∧
      (∀ f, E.originalInclusion (r.equiv f) = D.originalInclusion f) ∧
      ∀ f, E.reduced.orientation.endpoint (r.equiv f) =
        D.reduced.orientation.endpoint f := by
  obtain ⟨e, r, he, hO, hc, hs, hr⟩ := D.exists_reductionComparison E
  have hassigned (c : (traceFlagMap K n M).Corner) :
      e.sideEquiv (D.pruning.transport.assignedSide c) =
        E.pruning.transport.assignedSide c := by
    change e.sideEquiv (D.pruning.core.orientation.cornerFollowingSideEquiv
      (D.pruning.transport.corners c)) = _
    rw [e.sideEquiv_cornerFollowingSide D.pruning.core.orientation
      E.pruning.core.orientation hO, hc]
    rfl
  have howners (c : (traceFlagMap K n M).Corner) :
      r.sideEquiv (D.pruning.transport.assignedReducedSide D.suppression c) =
        E.pruning.transport.assignedReducedSide E.suppression c := by
    unfold RibbonPruningTransport.assignedReducedSide
    rw [D.history.isSuppression.sides_naturality E.history.isSuppression
      e r hO hs, hassigned]
  have hside (j : Fin s) :
      r.sideEquiv (D.markedSide hK hn j) = E.markedSide hK hn j :=
    howners (D.peakCorner hK hn j)
  refine ⟨r, ?_, ?_, hr⟩
  · intro j
    let f : E.reduced.orientation.StartFlag :=
      ⟨r.equiv (D.mark hK hn j), (hr _).trans (D.mark_endpoint hK hn j)⟩
    have hstart : E.reduced.orientation.sideStartEquiv.symm f = E.markedSide hK hn j := by
      change (Quotient.mk E.reduced.map.sideSetoid
        (r.equiv (D.mark hK hn j)) : E.reduced.map.Side) = _
      rw [← r.sideEquiv_mk]
      change r.sideEquiv
        (D.reduced.orientation.sideStartEquiv.symm
          (D.reduced.orientation.sideStartEquiv (D.markedSide hK hn j))) = _
      rw [D.reduced.orientation.sideStartEquiv.symm_apply_apply]
      exact hside j
    have hf : f = E.reduced.orientation.sideStartEquiv (E.markedSide hK hn j) :=
      E.reduced.orientation.sideStartEquiv.symm.injective
        (hstart.trans
          (E.reduced.orientation.sideStartEquiv.symm_apply_apply (E.markedSide hK hn j)).symm)
    exact congrArg Subtype.val hf
  · intro f
    change E.pruning.transport.inclusion (E.suppression.inclusion (r.equiv f)) = _
    rw [← hs, he]
    rfl

/-- Any two standard charts of these actual marked reductions describe the
same genuine map class. No presentation labels or local directions are fixed. -/
theorem standardCharts_isomorphic (hK : 0 < K) (hn : ∀ j, 0 < n j)
    {edge vertices : ℕ} (A B : ActualMapClass.MarkedMap edge s vertices)
    (a : FlagIso D.reduced.map A.map) (b : FlagIso E.reduced.map B.map)
    (ha : ∀ j, a.equiv (D.mark hK hn j) = A.marks j)
    (hb : ∀ j, b.equiv (E.mark hK hn j) = B.marks j) :
    ActualMapClass.Isomorphic A B := by
  obtain ⟨r, hr, _, _⟩ := D.exists_markedComparison E hK hn
  refine ⟨(a.symm.trans r).trans b, ?_⟩
  intro j
  change b.equiv (r.equiv (a.equiv.symm (A.marks j))) = B.marks j
  rw [← ha j, a.equiv.symm_apply_apply, hr j, hb j]

theorem standardCharts_class_eq (hK : 0 < K) (hn : ∀ j, 0 < n j)
    {edge vertices : ℕ} (A B : ActualMapClass.MarkedMap edge s vertices)
    (a : FlagIso D.reduced.map A.map) (b : FlagIso E.reduced.map B.map)
    (ha : ∀ j, a.equiv (D.mark hK hn j) = A.marks j)
    (hb : ∀ j, b.equiv (E.mark hK hn j) = B.marks j) :
    (Quotient.mk (ActualMapClass.isomorphismSetoid edge s vertices) A :
      ActualMapClass.Classes edge s vertices) = Quotient.mk _ B :=
  Quotient.sound (D.standardCharts_isomorphic E hK hn A B a b ha hb)

/-- A fixed standard representative has only one actual mark-preserving
chart when at least one trace face is present. -/
theorem standardChart_subsingleton (hK : 0 < K) (hn : ∀ j, 0 < n j)
    (hs : 0 < s) {edge vertices : ℕ}
    (A : ActualMapClass.MarkedMap edge s vertices) :
    Subsingleton (FlagIso.MarkedIso D.reduced.map A.map (D.mark hK hn) A.marks) :=
  FlagIso.markedIso_subsingleton
    (D.reduced.map.system_connected_of_toMultigraph_connected D.connected)
    hs (D.mark hK hn) A.marks

end
end GinibreProducts.Ribbon.TraceReducedCore
