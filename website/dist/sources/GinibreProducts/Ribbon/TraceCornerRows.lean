import GinibreProducts.Ribbon.RibbonColoredContours
import GinibreProducts.Ribbon.TraceForestExpansion
import GinibreProducts.Ribbon.OwnedCornerSeries

/-!
# The actual extracted trace corners in their literal contour rows

Every row uses the same retained trace levels, raw signs, and extracted
matching. Incoming and outgoing directions select the row internally.
Original eligible marks retain their finite gap positions, including the
separately retained upper terminal occurrence.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section
attribute [local instance] Classical.propDecidable

open TraceExpansion Series.TreeContour

private def rowPartialCongr {K : ℕ} [NeZero K]
    {phase phase' : ZMod (2 * K)} {L L' : ℕ}
    (hp : phase = phase') (hL : L = L') (T : PartialGinibreContour K phase L) :
    PartialGinibreContour K phase' L' := by
  subst phase'
  exact castPartialContour hL T

private theorem rowPartialCongr_partner_val {K : ℕ} [NeZero K]
    {phase phase' : ZMod (2 * K)} {L L' : ℕ}
    (hp : phase = phase') (hL : L = L') (T : PartialGinibreContour K phase L)
    (i : Fin L) :
    ((rowPartialCongr hp hL T).val.partner (Fin.cast hL i)).val =
      (T.val.partner i).val := by
  subst phase'
  subst L'
  rfl

namespace TraceCorePruning

variable {s K : ℕ} [NeZero K] {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)} (D : TraceCorePruning K n M)

def rowSide (a : D.core.orientation.StartFlag) : D.core.map.Side :=
  D.core.orientation.sideStartEquiv.symm a

def rowPeriods (a : D.core.orientation.StartFlag) : ℕ :=
  D.transport.traceIntervalPeriods (D.rowSide a)

omit [NeZero K] in
theorem rowStartLevel_eq (a : D.core.orientation.StartFlag) :
    (D.ribbonLevelData.startLevel a).val =
      traceBoundaryStartLevel K n M D.compatible (D.transport.startFlagEmbedding a) := rfl

omit [NeZero K] in
theorem rowEndLevel_eq (a : D.core.orientation.StartFlag) :
    (D.ribbonLevelData.endLevel a).val =
      traceBoundaryEndLevel K n M D.compatible (D.transport.startFlagEmbedding a) := by
  change traceFlagLevelNat K n M (D.transport.inclusion (D.core.map.r0 a.val)) =
    traceFlagLevelNat K n M ((traceFlagMap K n M).r0 (D.transport.inclusion a.val))
  rw [D.transport.along]
  rfl

omit [NeZero K] in
theorem rowDown_eq (a : D.core.orientation.StartFlag) :
    D.ribbonLevelData.down a = traceTranspose K n (D.transport.startFlagEmbedding a).val.1 :=
  (traceSignedPairing K n M).rawColoring_startFlag (traceNext K n)
    (D.transport.startFlagEmbedding a)

omit [NeZero K] in
theorem rowOutgoingPhase_eq (a : D.core.orientation.StartFlag) :
    traceBoundaryPhase K n M (D.transport.startFlagEmbedding a) =
      D.ribbonLevelData.outgoingPhase a := by
  unfold RibbonColoredContours.LevelData.outgoingPhase
  rw [D.rowDown_eq, D.rowStartLevel_eq]
  exact traceBoundaryPhase_eq_signed_startLevel K n M D.compatible
    (D.transport.startFlagEmbedding a)

omit [NeZero K] in
/-- The actual preceding retained side fixes the row's phase. -/
theorem rowPhase_eq (a : D.core.orientation.StartFlag) :
    D.transport.traceExpansionPhase a = D.ribbonLevelData.incomingPhase a := by
  change traceBoundaryPhase K n M (D.transport.tracePreviousRetained (D.rowSide a)) + 1 =
    D.ribbonLevelData.outgoingPhase (D.ribbonLevelData.previous a) + 1
  rw [D.transport.tracePreviousRetained_eq D.history]
  simp only [rowSide, D.core.orientation.sideStartEquiv.apply_symm_apply]
  exact congrArg (fun p : ZMod (2 * K) => p + 1)
    (D.rowOutgoingPhase_eq (D.core.orientation.boundaryStep.symm a))

omit [NeZero K] in
theorem rowRetainedLevel_eq (a : D.core.orientation.StartFlag) :
    D.transport.traceRetainedLevel D.compatible (D.rowSide a) =
      D.ribbonLevelData.startLevel a := by
  change D.transport.traceVertexLevel D.compatible
      (Quotient.mk _ (D.core.orientation.sideStartEquiv
        (D.core.orientation.sideStartEquiv.symm a)).val) = _
  rw [D.core.orientation.sideStartEquiv.apply_symm_apply]
  rfl

omit [NeZero K] in
theorem rowIncomingLevel_eq (a : D.core.orientation.StartFlag) :
    traceBoundaryStartLevel K n M D.compatible
        (D.transport.tracePreviousRetained (D.rowSide a)) =
      (D.ribbonLevelData.startLevel (D.ribbonLevelData.previous a)).val := by
  rw [D.transport.tracePreviousRetained_eq D.history]
  simp only [rowSide, D.core.orientation.sideStartEquiv.apply_symm_apply]
  exact (D.rowStartLevel_eq (D.core.orientation.boundaryStep.symm a)).symm

omit [NeZero K] in
theorem rowOutgoingLevel_eq (a : D.core.orientation.StartFlag) :
    traceBoundaryEndLevel K n M D.compatible
        (D.transport.traceRetainedStart (D.rowSide a)) =
      (D.ribbonLevelData.endLevel a).val := by
  change traceBoundaryEndLevel K n M D.compatible
    (D.transport.startFlagEmbedding
      (D.core.orientation.sideStartEquiv (D.core.orientation.sideStartEquiv.symm a))) = _
  rw [D.core.orientation.sideStartEquiv.apply_symm_apply]
  exact (D.rowEndLevel_eq a).symm

omit [NeZero K] in
theorem rowTraceIntervalLength_eq (a : D.core.orientation.StartFlag) :
    D.transport.traceIntervalLength (D.rowSide a) = D.transport.expansionLength a := by
  simp only [RibbonPruningTransport.traceIntervalLength, rowSide,
    D.core.orientation.sideStartEquiv.apply_symm_apply, RibbonPruningTransport.expansionLength]

omit [NeZero K] in
private theorem rowIncoming_up (a : D.core.orientation.StartFlag)
    (h : D.ribbonLevelData.down (D.ribbonLevelData.previous a) = false) :
    (D.transport.traceRetainedLevel D.compatible (D.rowSide a)).val =
      traceBoundaryStartLevel K n M D.compatible
        (D.transport.tracePreviousRetained (D.rowSide a)) + 1 := by
  rw [D.rowRetainedLevel_eq, D.rowIncomingLevel_eq]
  have hp := (D.ribbonLevelData.down_eq_false_iff (D.ribbonLevelData.previous a)).mp h
  rwa [D.ribbonLevelData.previous_endLevel] at hp

omit [NeZero K] in
private theorem rowIncoming_down (a : D.core.orientation.StartFlag)
    (h : D.ribbonLevelData.down (D.ribbonLevelData.previous a) = true) :
    traceBoundaryStartLevel K n M D.compatible
        (D.transport.tracePreviousRetained (D.rowSide a)) =
      (D.transport.traceRetainedLevel D.compatible (D.rowSide a)).val + 1 := by
  rw [D.rowRetainedLevel_eq, D.rowIncomingLevel_eq]
  have hp := (D.ribbonLevelData.down_eq_true_iff (D.ribbonLevelData.previous a)).mp h
  rwa [D.ribbonLevelData.previous_endLevel] at hp

omit [NeZero K] in
private theorem rowOutgoing_up (a : D.core.orientation.StartFlag)
    (h : D.ribbonLevelData.down a = false) :
    traceBoundaryEndLevel K n M D.compatible
        (D.transport.traceRetainedStart (D.rowSide a)) =
      (D.transport.traceRetainedLevel D.compatible (D.rowSide a)).val + 1 := by
  rw [D.rowRetainedLevel_eq, D.rowOutgoingLevel_eq]
  exact (D.ribbonLevelData.down_eq_false_iff a).mp h

omit [NeZero K] in
private theorem rowOutgoing_down (a : D.core.orientation.StartFlag)
    (h : D.ribbonLevelData.down a = true) :
    (D.transport.traceRetainedLevel D.compatible (D.rowSide a)).val =
      traceBoundaryEndLevel K n M D.compatible
        (D.transport.traceRetainedStart (D.rowSide a)) + 1 := by
  rw [D.rowRetainedLevel_eq, D.rowOutgoingLevel_eq]
  exact (D.ribbonLevelData.down_eq_true_iff a).mp h

/-- All four actual direction cases give the same unconditional row API. -/
theorem rowLength_eq (a : D.core.orientation.StartFlag) :
    D.transport.expansionLength a =
      D.ribbonLevelData.residualLength a (D.rowPeriods a) := by
  rw [← D.rowTraceIntervalLength_eq a]
  cases hin : D.ribbonLevelData.down (D.ribbonLevelData.previous a) <;>
    cases hout : D.ribbonLevelData.down a
  all_goals
    simp only [RibbonColoredContours.LevelData.residualLength,
      RibbonColoredContours.LevelData.passage, hin, hout, Bool.false_eq_true, ↓reduceIte]
  · simpa only [rowPeriods] using
      D.transport.traceInterval_monotone_up_length D.history (NeZero.pos K) D.compatible
        (D.rowSide a) (D.rowIncoming_up a hin) (D.rowOutgoing_up a hout)
  · simpa only [D.rowRetainedLevel_eq, rowPeriods] using
      D.transport.traceInterval_upper_length D.history (NeZero.pos K) D.compatible
        (D.rowSide a) (D.rowIncoming_up a hin) (D.rowOutgoing_down a hout)
  · simpa only [D.rowRetainedLevel_eq, rowPeriods] using
      D.transport.traceInterval_lower_length D.history (NeZero.pos K) D.compatible
        (D.rowSide a) (D.rowIncoming_down a hin) (D.rowOutgoing_up a hout)
  · simpa only [rowPeriods] using
      D.transport.traceInterval_monotone_down_length D.history (NeZero.pos K) D.compatible
        (D.rowSide a) (D.rowIncoming_down a hin) (D.rowOutgoing_down a hout)

def rowPartialContour (a : D.core.orientation.StartFlag) :
    PartialGinibreContour K (D.ribbonLevelData.incomingPhase a)
      (D.ribbonLevelData.residualLength a (D.rowPeriods a)) :=
  rowPartialCongr (D.rowPhase_eq a) (D.rowLength_eq a) (D.expansionContour a)

def rowContours : D.ribbonLevelData.IndependentContours D.rowPeriods := D.rowPartialContour

theorem rowPartialContour_partner_val (a : D.core.orientation.StartFlag)
    (i : Fin (D.transport.expansionLength a)) :
    ((D.rowPartialContour a).val.partner (Fin.cast (D.rowLength_eq a) i)).val =
      ((D.expansionContour a).val.partner i).val :=
  rowPartialCongr_partner_val (D.rowPhase_eq a) (D.rowLength_eq a) (D.expansionContour a) i

end TraceCorePruning
end
end GinibreProducts.Ribbon
