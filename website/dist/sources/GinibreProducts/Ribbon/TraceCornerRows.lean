import GinibreProducts.Ribbon.RibbonColoredContours
import GinibreProducts.Ribbon.TraceForestExpansion
import GinibreProducts.Ribbon.TraceCornerMarks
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

private theorem rowPartialCongr_pairing {K : ℕ} [NeZero K]
    {phase phase' : ZMod (2 * K)} {L L' : ℕ}
    (hp : phase = phase') (hL : L = L') (T : PartialGinibreContour K phase L) :
    SignedPairing.partialContourPairing (rowPartialCongr hp hL T) =
      (SignedPairing.partialContourPairing T).relabel (finCongr hL) := by
  subst phase'
  subst L'
  rfl

private theorem rowPartialCongr_partner_val {K : ℕ} [NeZero K]
    {phase phase' : ZMod (2 * K)} {L L' : ℕ}
    (hp : phase = phase') (hL : L = L') (T : PartialGinibreContour K phase L)
    (i : Fin L) :
    ((rowPartialCongr hp hL T).val.partner (Fin.cast hL i)).val =
      (T.val.partner i).val := by
  subst phase'
  subst L'
  rfl

private def rowMarkCongr {K : ℕ} [NeZero K]
    {phase phase' : ZMod (2 * K)} {L L' : ℕ}
    (hp : phase = phase') (hL : L = L') :
    PartialColorKMark K phase L ≃ PartialColorKMark K phase' L' := by
  subst phase'
  subst L'
  exact Equiv.refl _

private theorem rowMarkCongr_val {K : ℕ} [NeZero K]
    {phase phase' : ZMod (2 * K)} {L L' : ℕ}
    (hp : phase = phase') (hL : L = L') (p : PartialColorKMark K phase L) :
    (rowMarkCongr hp hL p).val.val = p.val.val := by
  subst phase'
  subst L'
  rfl

private def splitMarkPosition {K L : ℕ} [NeZero K]
    {phase : ZMod (2 * K)} {A : Type}
    (p : PartialColorKMark K phase L ⊕ A) : ℕ :=
  match p with
  | .inl q => q.val.val
  | .inr _ => L

private theorem splitMarkPosition_sumCongr {K : ℕ} [NeZero K]
    {phase phase' : ZMod (2 * K)} {L L' : ℕ} {A B : Type}
    (hp : phase = phase') (hL : L = L') (e : A ≃ B)
    (p : PartialColorKMark K phase L ⊕ A) :
    splitMarkPosition ((Equiv.sumCongr (rowMarkCongr hp hL) e) p) =
      splitMarkPosition p := by
  subst phase'
  subst L'
  cases p <;> rfl

private def dropEmptyTerminal {K L : ℕ} [NeZero K]
    {phase : ZMod (2 * K)} {P : Prop} (h : ¬ P) :
    (PartialColorKMark K phase L ⊕ {_u : PUnit.{1} // P}) ≃
      PartialColorKMark K phase L where
  toFun
    | .inl p => p
    | .inr p => False.elim (h p.property)
  invFun := Sum.inl
  left_inv p := by
    cases p with
    | inl p => rfl
    | inr p => exact False.elim (h p.property)
  right_inv _ := rfl

private theorem partialTerminal_position {K L : ℕ} [NeZero K]
    (phase : ZMod (2 * K)) (p : PartialColorKMark K phase (L + 1)) :
    splitMarkPosition (partialMarksWithTerminalEquiv K L phase p) = p.val.val := by
  have hp (h : ¬ p.val.val < L) :
      phase + (L : ZMod (2 * K)) = (K : ZMod (2 * K)) := by
    have he : p.val.val = L := by have := p.val.isLt; omega
    simpa only [he] using p.property
  change splitMarkPosition
    (if h : p.val.val < L then
      Sum.inl (⟨⟨p.val.val, h⟩, p.property⟩ : PartialColorKMark K phase L)
    else Sum.inr (⟨PUnit.unit, hp h⟩ :
      {u : PUnit.{1} // phase + (L : ZMod (2 * K)) = (K : ZMod (2 * K))})) = p.val.val
  split_ifs with h
  · rfl
  · change L = p.val.val
    have hp := p.val.isLt
    omega

private def contourRowMarkEquiv {K : ℕ} [NeZero K]
    (phase : ZMod (2 * K)) (c : CornerFactors.Corner) (m : ℕ)
    (T : CornerContourAtPeaks K phase c
      (match c.passage with | .upper => m + 1 | _ => m)) :
    (match c.passage with
      | .monotone => FullColorKMark K phase m
      | .lower => PartialColorKMark K ((2 * K - c.color : ℕ) : ZMod (2 * K))
          (2 * c.color + 2 * K * m)
      | .upper => UpperPartialCorner K c.color m) ≃
        OwnedCornerSeries.CornerMark K phase c
          (match c.passage with | .upper => m + 1 | _ => m) T := by
  rcases c with ⟨i, p⟩
  cases p <;> exact Equiv.refl _

private def contourSplitMarkEquiv {K : ℕ} [NeZero K]
    (phase : ZMod (2 * K)) (c : CornerFactors.Corner) (m L : ℕ)
    (T : CornerContourAtPeaks K phase c
      (match c.passage with | .upper => m + 1 | _ => m))
    (hc : CornerFactors.Admissible K c)
    (hl : c.passage = .lower → phase = ((2 * K - c.color : ℕ) : ZMod (2 * K)))
    (hu : c.passage = .upper → phase = (c.color : ZMod (2 * K)))
    (hL : L = match c.passage with
      | .monotone => 2 * K * m
      | .lower => 2 * c.color + 2 * K * m
      | .upper => 2 * (K - c.color) + 2 * K * m) :
    (PartialColorKMark K phase L ⊕ {_u : PUnit.{1} // c.color = K}) ≃
      OwnedCornerSeries.CornerMark K phase c
        (match c.passage with | .upper => m + 1 | _ => m) T := by
  rcases c with ⟨i, p⟩
  cases p with
  | monotone =>
      change 0 < i ∧ i < K at hc
      exact (dropEmptyTerminal (K := K) (L := L) (phase := phase)
        (P := i = K) (ne_of_lt hc.2)).trans (rowMarkCongr rfl hL)
  | lower =>
      change i < K at hc
      exact (dropEmptyTerminal (K := K) (L := L) (phase := phase)
        (P := i = K) (ne_of_lt hc)).trans (rowMarkCongr (hl rfl) hL)
  | upper =>
      exact Equiv.sumCongr (rowMarkCongr (hu rfl) hL) (Equiv.refl _)

private theorem contourSplitMarkEquiv_position {K : ℕ} [NeZero K]
    (phase : ZMod (2 * K)) (c : CornerFactors.Corner) (m L : ℕ)
    (T : CornerContourAtPeaks K phase c
      (match c.passage with | .upper => m + 1 | _ => m))
    (hc : CornerFactors.Admissible K c)
    (hl : c.passage = .lower → phase = ((2 * K - c.color : ℕ) : ZMod (2 * K)))
    (hu : c.passage = .upper → phase = (c.color : ZMod (2 * K)))
    (hL : L = match c.passage with
      | .monotone => 2 * K * m
      | .lower => 2 * c.color + 2 * K * m
      | .upper => 2 * (K - c.color) + 2 * K * m)
    (x : PartialColorKMark K phase L ⊕ {_u : PUnit.{1} // c.color = K}) :
    OwnedCornerSeries.cornerMarkPosition K phase c
        (match c.passage with | .upper => m + 1 | _ => m) T
        (contourSplitMarkEquiv phase c m L T hc hl hu hL x) = splitMarkPosition x := by
  rcases c with ⟨i, p⟩
  cases p with
  | monotone =>
      cases x with
      | inl q =>
          change (rowMarkCongr rfl hL q).val.val = q.val.val
          exact rowMarkCongr_val rfl hL q
      | inr q =>
          change 0 < i ∧ i < K at hc
          exact (ne_of_lt hc.2 q.property).elim
  | lower =>
      cases x with
      | inl q =>
          change (rowMarkCongr (hl rfl) hL q).val.val = q.val.val
          exact rowMarkCongr_val (hl rfl) hL q
      | inr q =>
          change i < K at hc
          exact (ne_of_lt hc q.property).elim
  | upper =>
      cases x with
      | inl q =>
          change (rowMarkCongr (hu rfl) hL q).val.val = q.val.val
          exact rowMarkCongr_val (hu rfl) hL q
      | inr q =>
          change 2 * (K - i) + 2 * K * m = L
          exact hL.symm

namespace TraceCorePruning

variable {s K : ℕ} [NeZero K] {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)} (D : TraceCorePruning K n M)

def rowSide (a : D.core.orientation.StartFlag) : D.core.map.Side :=
  D.core.orientation.sideStartEquiv.symm a

def rowPeriods (a : D.core.orientation.StartFlag) : ℕ :=
  D.transport.traceIntervalPeriods (D.rowSide a)

def rowGrade (a : D.core.orientation.StartFlag) : ℕ :=
  D.ribbonLevelData.peaks a (D.rowPeriods a)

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

def rowContour (a : D.core.orientation.StartFlag) :
    CornerContourAtPeaks K (D.ribbonLevelData.incomingPhase a)
      (D.ribbonLevelData.corner a) (D.rowGrade a) :=
  D.ribbonLevelData.cornerContourEquiv a (D.rowPeriods a) (D.rowPartialContour a)

/-- Only the proved finite length cast changes the pairing carrier. -/
theorem rowPartialContour_pairing (a : D.core.orientation.StartFlag) :
    SignedPairing.partialContourPairing (D.rowPartialContour a) =
      (D.transport.expansionBlockPairing D.history.contractsDeletedEdges
        D.history.contractsDeletedSides
        ((traceSignedPairing K n M).rawColoring (traceNext K n)) a).relabel
          (finCongr (D.rowLength_eq a)) := by
  rw [rowPartialContour, rowPartialCongr_pairing, D.expansionContour_pairing]

theorem rowPartialContour_partner_val (a : D.core.orientation.StartFlag)
    (i : Fin (D.transport.expansionLength a)) :
    ((D.rowPartialContour a).val.partner (Fin.cast (D.rowLength_eq a) i)).val =
      ((D.expansionContour a).val.partner i).val :=
  rowPartialCongr_partner_val (D.rowPhase_eq a) (D.rowLength_eq a) (D.expansionContour a) i

/-- The dependent mark carrier is the same literal row mark carrier. -/
def rowPeakMarksEquivCornerMark (a : D.core.orientation.StartFlag) :
    D.ribbonLevelData.PeakMarks a (D.rowPeriods a) ≃
      OwnedCornerSeries.CornerMark K (D.ribbonLevelData.incomingPhase a)
        (D.ribbonLevelData.corner a) (D.rowGrade a) (D.rowContour a) := by
  exact contourRowMarkEquiv (D.ribbonLevelData.incomingPhase a)
    (D.ribbonLevelData.corner a) (D.rowPeriods a) (D.rowContour a)

def rowPeakMarkPosition (a : D.core.orientation.StartFlag)
    (p : D.ribbonLevelData.PeakMarks a (D.rowPeriods a)) : ℕ :=
  OwnedCornerSeries.cornerMarkPosition K (D.ribbonLevelData.incomingPhase a)
    (D.ribbonLevelData.corner a) (D.rowGrade a) (D.rowContour a)
    (D.rowPeakMarksEquivCornerMark a p)

def rowOriginalMarkPosition (a : D.core.orientation.StartFlag)
    (p : CornerAssignment.CornersOn (D.transport.tracePeakOwner D.compatible) (D.rowSide a)) : ℕ :=
  ((D.transport.traceWholeGapMarkEquiv D.history D.compatible (D.rowSide a)).symm p).val.val

private theorem rowTraceSplitPosition (a : D.core.orientation.StartFlag)
    (p : CornerAssignment.CornersOn (D.transport.tracePeakOwner D.compatible) (D.rowSide a)) :
    splitMarkPosition
        (D.transport.tracePeakCornerDecomposition D.history D.compatible (D.rowSide a) p) =
      D.rowOriginalMarkPosition a p := by
  let L := D.transport.traceIntervalLength (D.rowSide a)
  let phase := D.transport.traceIntervalPhase (D.rowSide a)
  have hL : L + 1 =
      D.transport.cornerGapLength (D.core.orientation.sideStartEquiv (D.rowSide a)) := by
    dsimp [L, RibbonPruningTransport.traceIntervalLength]
    have h := D.transport.cornerGapLength_pos
      (D.core.orientation.sideStartEquiv (D.rowSide a))
    omega
  let i := (D.transport.traceWholeGapMarkEquiv D.history D.compatible (D.rowSide a)).symm p
  let e : PartialColorKMark K phase (L + 1) ≃
      PartialColorKMark K phase
        (D.transport.cornerGapLength (D.core.orientation.sideStartEquiv (D.rowSide a))) :=
    Equiv.subtypeEquiv (finCongr hL) (fun _ => Iff.rfl)
  let terminal :
      {u : PUnit.{1} // phase + (L : ZMod (2 * K)) = (K : ZMod (2 * K))} ≃
        {u : PUnit.{1} //
          (D.transport.traceRetainedLevel D.compatible (D.rowSide a)).val = K} :=
    Equiv.subtypeEquiv (Equiv.refl PUnit.{1})
      (fun _ => D.transport.traceInterval_terminal_eligible_iff D.compatible (D.rowSide a))
  change splitMarkPosition ((Equiv.sumCongr (Equiv.refl _) terminal)
      (partialMarksWithTerminalEquiv K L phase (e.symm i))) = i.val.val
  have ht (x : PartialColorKMark K phase L ⊕
      {u : PUnit.{1} // phase + (L : ZMod (2 * K)) = (K : ZMod (2 * K))}) :
      splitMarkPosition ((Equiv.sumCongr (Equiv.refl _) terminal) x) =
        splitMarkPosition x := by cases x <;> rfl
  exact (ht _).trans ((partialTerminal_position phase (e.symm i)).trans (by rfl))

private def rowTerminalEquiv (a : D.core.orientation.StartFlag) :
    {_u : PUnit.{1} //
      (D.transport.traceRetainedLevel D.compatible (D.rowSide a)).val = K} ≃
      {_u : PUnit.{1} // (D.ribbonLevelData.startLevel a).val = K} :=
  Equiv.subtypeEquiv (Equiv.refl PUnit.{1}) (fun _ => by rw [D.rowRetainedLevel_eq])

private def rowOriginalSplitMarkEquiv (a : D.core.orientation.StartFlag) :
    CornerAssignment.CornersOn (D.transport.tracePeakOwner D.compatible) (D.rowSide a) ≃
      (PartialColorKMark K (D.ribbonLevelData.incomingPhase a)
        (D.ribbonLevelData.residualLength a (D.rowPeriods a)) ⊕
          {_u : PUnit.{1} // (D.ribbonLevelData.startLevel a).val = K}) :=
  (D.transport.tracePeakCornerDecomposition D.history D.compatible (D.rowSide a)).trans
    (Equiv.sumCongr (rowMarkCongr (D.rowPhase_eq a)
      ((D.rowTraceIntervalLength_eq a).trans (D.rowLength_eq a))) (D.rowTerminalEquiv a))

private theorem rowOriginalSplitMarkPosition (a : D.core.orientation.StartFlag)
    (p : CornerAssignment.CornersOn (D.transport.tracePeakOwner D.compatible) (D.rowSide a)) :
    splitMarkPosition (D.rowOriginalSplitMarkEquiv a p) = D.rowOriginalMarkPosition a p :=
  (splitMarkPosition_sumCongr (D.rowPhase_eq a)
    ((D.rowTraceIntervalLength_eq a).trans (D.rowLength_eq a)) (D.rowTerminalEquiv a)
    (D.transport.tracePeakCornerDecomposition D.history D.compatible (D.rowSide a) p)).trans
      (D.rowTraceSplitPosition a p)

private def rowSplitPeakMarksEquiv (a : D.core.orientation.StartFlag) :
    (PartialColorKMark K (D.ribbonLevelData.incomingPhase a)
      (D.ribbonLevelData.residualLength a (D.rowPeriods a)) ⊕
        {_u : PUnit.{1} // (D.ribbonLevelData.startLevel a).val = K}) ≃
      D.ribbonLevelData.PeakMarks a (D.rowPeriods a) :=
  (contourSplitMarkEquiv (D.ribbonLevelData.incomingPhase a) (D.ribbonLevelData.corner a)
    (D.rowPeriods a) (D.ribbonLevelData.residualLength a (D.rowPeriods a)) (D.rowContour a)
    (D.ribbonLevelData.corner_admissible a)
    (D.ribbonLevelData.incomingPhase_lower a) (D.ribbonLevelData.incomingPhase_upper a) rfl).trans
      (D.rowPeakMarksEquivCornerMark a).symm

private theorem rowSplitPeakMarkPosition (a : D.core.orientation.StartFlag)
    (x : PartialColorKMark K (D.ribbonLevelData.incomingPhase a)
      (D.ribbonLevelData.residualLength a (D.rowPeriods a)) ⊕
        {_u : PUnit.{1} // (D.ribbonLevelData.startLevel a).val = K}) :
    D.rowPeakMarkPosition a (D.rowSplitPeakMarksEquiv a x) = splitMarkPosition x := by
  let y := contourSplitMarkEquiv (D.ribbonLevelData.incomingPhase a)
    (D.ribbonLevelData.corner a) (D.rowPeriods a)
    (D.ribbonLevelData.residualLength a (D.rowPeriods a)) (D.rowContour a)
    (D.ribbonLevelData.corner_admissible a)
    (D.ribbonLevelData.incomingPhase_lower a) (D.ribbonLevelData.incomingPhase_upper a) rfl x
  have hy := congrArg
    (OwnedCornerSeries.cornerMarkPosition K (D.ribbonLevelData.incomingPhase a)
      (D.ribbonLevelData.corner a) (D.rowGrade a) (D.rowContour a))
    ((D.rowPeakMarksEquivCornerMark a).apply_symm_apply y)
  exact hy.trans (contourSplitMarkEquiv_position
    (D.ribbonLevelData.incomingPhase a) (D.ribbonLevelData.corner a)
    (D.rowPeriods a) (D.ribbonLevelData.residualLength a (D.rowPeriods a)) (D.rowContour a)
    (D.ribbonLevelData.corner_admissible a)
    (D.ribbonLevelData.incomingPhase_lower a) (D.ribbonLevelData.incomingPhase_upper a) rfl x)

/-- Every eligible original corner is carried to its genuine local row mark. -/
def originalCornerPeakMarksEquiv (a : D.core.orientation.StartFlag) :
    CornerAssignment.CornersOn (D.transport.tracePeakOwner D.compatible) (D.rowSide a) ≃
      D.ribbonLevelData.PeakMarks a (D.rowPeriods a) :=
  (D.rowOriginalSplitMarkEquiv a).trans (D.rowSplitPeakMarksEquiv a)

def originalCornerRowMarkEquiv (a : D.core.orientation.StartFlag) :
    CornerAssignment.CornersOn (D.transport.tracePeakOwner D.compatible) (D.rowSide a) ≃
      OwnedCornerSeries.CornerMark K (D.ribbonLevelData.incomingPhase a)
        (D.ribbonLevelData.corner a) (D.rowGrade a) (D.rowContour a) :=
  (D.originalCornerPeakMarksEquiv a).trans (D.rowPeakMarksEquivCornerMark a)

theorem originalCornerPeakMarksEquiv_position (a : D.core.orientation.StartFlag)
    (p : CornerAssignment.CornersOn (D.transport.tracePeakOwner D.compatible) (D.rowSide a)) :
    D.rowPeakMarkPosition a (D.originalCornerPeakMarksEquiv a p) =
      D.rowOriginalMarkPosition a p :=
  (D.rowSplitPeakMarkPosition a (D.rowOriginalSplitMarkEquiv a p)).trans
    (D.rowOriginalSplitMarkPosition a p)

theorem originalCornerRowMarkEquiv_position (a : D.core.orientation.StartFlag)
    (p : CornerAssignment.CornersOn (D.transport.tracePeakOwner D.compatible) (D.rowSide a)) :
    OwnedCornerSeries.cornerMarkPosition K (D.ribbonLevelData.incomingPhase a)
        (D.ribbonLevelData.corner a) (D.rowGrade a) (D.rowContour a)
        (D.originalCornerRowMarkEquiv a p) = D.rowOriginalMarkPosition a p :=
  D.originalCornerPeakMarksEquiv_position a p

/-- The final row grade is derived from the actual original eligible fibre. -/
theorem rowOriginalCornerMark_count (a : D.core.orientation.StartFlag) :
    Nat.card (CornerAssignment.CornersOn (D.transport.tracePeakOwner D.compatible) (D.rowSide a)) =
      D.rowGrade a := by
  rw [Nat.card_congr (D.originalCornerRowMarkEquiv a)]
  exact OwnedCornerSeries.natCard_cornerMark K (D.ribbonLevelData.incomingPhase a)
    (D.ribbonLevelData.corner a) (D.rowGrade a) (D.rowContour a)
    (D.ribbonLevelData.corner_admissible a)

end TraceCorePruning
end
end GinibreProducts.Ribbon
