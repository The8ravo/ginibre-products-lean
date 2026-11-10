import GinibreProducts.Ribbon.TraceCornerRows
import GinibreProducts.Ribbon.TraceOwnedExpansionMarks
import GinibreProducts.Ribbon.TraceForestNaturality
import GinibreProducts.Ribbon.TraceWordChartTransport
import GinibreProducts.Ribbon.RibbonContourNaturality

/-!
# The actual trace word on the extracted corner rows

The row lengths and phases are derived from the original pruning gaps.
Changing only their finite bounds preserves each block owner and every
literal position. The resulting chart therefore recovers the original
trace matching and every original Gram-block peak.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.TraceCorePruning
noncomputable section

open TraceExpansion Series.TreeContour SignedPairing

variable {s K : ℕ} [NeZero K] {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)} (D : TraceCorePruning K n M)

local instance recoveryCoreStartFintype : Fintype D.core.orientation.StartFlag :=
  Fintype.ofFinite _

private def expansionContoursColorChart :
    TraceWordChart
      (SignedPairing.boundaryExpandPartialPairing
        D.transport.traceExpansionCorePairing D.transport.expansionLength
        D.transport.traceExpansionPhase D.expansionContour)
      (SignedPairing.boundaryExpandNext D.transport.expansionLength
        D.core.orientation.boundaryStep)
      K (SignedPairing.boundaryExpandColor D.transport.expansionLength
        D.transport.traceExpansionPhase D.transport.traceExpansionCoreColor) n :=
  TraceWordChart.congrColor
    (D.transport.traceExpansionColor_eq_boundaryExpandColor D.history.contractsDeletedSides)
    D.expansionContoursWordChart

private theorem expansionContoursColorChart_slots :
    D.expansionContoursColorChart.slots =
      D.transport.traceExpansionSlots D.history.contractsDeletedSides := by
  rw [expansionContoursColorChart, TraceWordChart.congrColor_slots,
    D.expansionContoursWordChart_slots]

private theorem expansionContoursColorChart_matching :
    D.expansionContoursColorChart.matching = M := by
  rw [expansionContoursColorChart, TraceWordChart.congrColor_matching]
  exact D.expansionContours_original_matching

/-- A row occurrence keeps its actual gap owner and natural position. -/
def rowSlotEquiv :
    BoundarySlots (fun a => D.ribbonLevelData.residualLength a (D.rowPeriods a)) ≃
      BoundarySlots D.transport.expansionLength :=
  Equiv.sigmaCongrRight (fun a => finCongr
    (congrArg (fun L => L + 1) (D.rowLength_eq a).symm))

@[simp] theorem rowSlotEquiv_apply (a : D.core.orientation.StartFlag)
    (i : Fin (D.ribbonLevelData.residualLength a (D.rowPeriods a) + 1)) :
    D.rowSlotEquiv ⟨a, i⟩ =
      ⟨a, Fin.cast (congrArg (fun L => L + 1) (D.rowLength_eq a).symm) i⟩ := rfl

@[simp] theorem rowSlotEquiv_owner
    (x : BoundarySlots (fun a => D.ribbonLevelData.residualLength a (D.rowPeriods a))) :
    (D.rowSlotEquiv x).1 = x.1 := rfl

@[simp] theorem rowSlotEquiv_position
    (x : BoundarySlots (fun a => D.ribbonLevelData.residualLength a (D.rowPeriods a))) :
    (D.rowSlotEquiv x).2.val = x.2.val := rfl

theorem rowSlotEquiv_last (a : D.core.orientation.StartFlag) :
    D.rowSlotEquiv
        ⟨a, Fin.last (D.ribbonLevelData.residualLength a (D.rowPeriods a))⟩ =
      ⟨a, Fin.last (D.transport.expansionLength a)⟩ := by
  refine Sigma.ext ?_ ?_
  · rfl
  · exact heq_of_eq (Fin.ext (D.rowLength_eq a).symm)

theorem rowSlotEquiv_interior (a : D.core.orientation.StartFlag)
    (i : Fin (D.ribbonLevelData.residualLength a (D.rowPeriods a))) :
    D.rowSlotEquiv ⟨a, i.castSucc⟩ =
      ⟨a, (Fin.cast (D.rowLength_eq a).symm i).castSucc⟩ := by
  apply Sigma.ext rfl
  exact heq_of_eq (Fin.ext rfl)

theorem rowSlotEquiv_succ (a : D.core.orientation.StartFlag)
    (i : Fin (D.ribbonLevelData.residualLength a (D.rowPeriods a))) :
    D.rowSlotEquiv ⟨a, i.succ⟩ =
      ⟨a, (Fin.cast (D.rowLength_eq a).symm i).succ⟩ := by
  apply Sigma.ext rfl
  exact heq_of_eq (Fin.ext rfl)

theorem rowSlotEquiv_zero (a : D.core.orientation.StartFlag) :
    D.rowSlotEquiv ⟨a, 0⟩ = ⟨a, 0⟩ := by
  apply Sigma.ext rfl
  exact heq_of_eq (Fin.ext rfl)

theorem rowSlotEquiv_next
    (x : BoundarySlots (fun a => D.ribbonLevelData.residualLength a (D.rowPeriods a))) :
    D.rowSlotEquiv
        (boundaryExpandNext (fun a => D.ribbonLevelData.residualLength a (D.rowPeriods a))
          D.core.orientation.boundaryStep x) =
      boundaryExpandNext D.transport.expansionLength D.core.orientation.boundaryStep
        (D.rowSlotEquiv x) := by
  rcases x with ⟨a, i⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [boundaryExpandNext_apply_last, D.rowSlotEquiv_last,
      boundaryExpandNext_apply_last, D.rowSlotEquiv_zero]
  · rw [boundaryExpandNext_apply_interior, D.rowSlotEquiv_succ,
      D.rowSlotEquiv_interior, boundaryExpandNext_apply_interior]

theorem rowSlotEquiv_phase
    (x : BoundarySlots (fun a => D.ribbonLevelData.residualLength a (D.rowPeriods a))) :
    boundaryExpandPhase (fun a => D.ribbonLevelData.residualLength a (D.rowPeriods a))
        D.ribbonLevelData.incomingPhase x =
      boundaryExpandPhase D.transport.expansionLength D.transport.traceExpansionPhase
        (D.rowSlotEquiv x) := by
  change D.ribbonLevelData.incomingPhase x.1 + (x.2.val : ZMod (2 * K)) =
    D.transport.traceExpansionPhase x.1 + (x.2.val : ZMod (2 * K))
  rw [D.rowPhase_eq]

omit [NeZero K] in
theorem rowCoreColor_eq (a : D.core.orientation.StartFlag) :
    D.ribbonLevelData.coreColor a = D.transport.traceExpansionCoreColor a :=
  D.ribbonLevelData_coreColor a

omit [NeZero K] in
theorem rowCorePairing_eq :
    D.ribbonLevelData.corePairing = D.transport.traceExpansionCorePairing := rfl

/-- The original local partner is retained under the exact row bound cast. -/
theorem rowPartialContour_partner_cast (a : D.core.orientation.StartFlag)
    (i : Fin (D.ribbonLevelData.residualLength a (D.rowPeriods a))) :
    Fin.cast (D.rowLength_eq a).symm ((D.rowContours a).val.partner i) =
      (D.expansionContour a).val.partner (Fin.cast (D.rowLength_eq a).symm i) := by
  apply Fin.ext
  have hp := D.rowPartialContour_partner_val a (Fin.cast (D.rowLength_eq a).symm i)
  have hi : Fin.cast (D.rowLength_eq a) (Fin.cast (D.rowLength_eq a).symm i) = i :=
    Fin.ext rfl
  rw [hi] at hp
  exact hp

theorem rowSlotEquiv_partner
    (x : BoundarySlots (fun a => D.ribbonLevelData.residualLength a (D.rowPeriods a))) :
    D.rowSlotEquiv
        ((D.ribbonLevelData.expandedPairing D.rowPeriods D.rowContours).partner x) =
      (boundaryExpandPartialPairing D.transport.traceExpansionCorePairing
        D.transport.expansionLength D.transport.traceExpansionPhase D.expansionContour).partner
          (D.rowSlotEquiv x) := by
  rcases x with ⟨a, i⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [RibbonColoredContours.LevelData.expandedPairing,
      boundaryExpandPartialPairing, boundaryExpand_partner_last, D.rowSlotEquiv_last]
    rfl
  · simp only [RibbonColoredContours.LevelData.expandedPairing,
      boundaryExpandPartialPairing, boundaryExpand_partner_interior,
      D.rowSlotEquiv_interior, partialContourPairing_partner]
    exact congrArg (fun j : Fin (D.transport.expansionLength a) =>
      (⟨a, j.castSucc⟩ : BoundarySlots D.transport.expansionLength))
      (D.rowPartialContour_partner_cast a i)

theorem rowSlotEquiv_transpose
    (x : BoundarySlots (fun a => D.ribbonLevelData.residualLength a (D.rowPeriods a))) :
    (D.ribbonLevelData.expandedPairing D.rowPeriods D.rowContours).transpose x =
      (boundaryExpandPartialPairing D.transport.traceExpansionCorePairing
        D.transport.expansionLength D.transport.traceExpansionPhase D.expansionContour).transpose
          (D.rowSlotEquiv x) := by
  rcases x with ⟨a, i⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [RibbonColoredContours.LevelData.expandedPairing,
      boundaryExpandPartialPairing, boundaryExpand_transpose_last, D.rowSlotEquiv_last]
    rfl
  · simp only [RibbonColoredContours.LevelData.expandedPairing,
      boundaryExpandPartialPairing, boundaryExpand_transpose_interior,
      D.rowSlotEquiv_interior, partialContourPairing_transpose]
    change (ginibreLetter K
      (D.ribbonLevelData.incomingPhase a + (i.val : ZMod (2 * K)))).2 =
      (ginibreLetter K (D.transport.traceExpansionPhase a + (i.val : ZMod (2 * K)))).2
    rw [D.rowPhase_eq]

theorem rowSlotEquiv_color
    (x : BoundarySlots (fun a => D.ribbonLevelData.residualLength a (D.rowPeriods a))) :
    boundaryExpandColor (fun a => D.ribbonLevelData.residualLength a (D.rowPeriods a))
        D.ribbonLevelData.incomingPhase D.ribbonLevelData.coreColor x =
      boundaryExpandColor D.transport.expansionLength D.transport.traceExpansionPhase
        D.transport.traceExpansionCoreColor (D.rowSlotEquiv x) := by
  rcases x with ⟨a, i⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [D.rowSlotEquiv_last, boundaryExpandColor_last, boundaryExpandColor_last]
    exact D.rowCoreColor_eq a
  · rw [D.rowSlotEquiv_interior, boundaryExpandColor_interior, boundaryExpandColor_interior]
    change (ginibreLetter K
      (D.ribbonLevelData.incomingPhase a + (i.val : ZMod (2 * K)))).1 =
      (ginibreLetter K (D.transport.traceExpansionPhase a + (i.val : ZMod (2 * K)))).1
    rw [D.rowPhase_eq]

/-- The actual row coordinates give the full original trace word. -/
def rowWordChart :
    TraceWordChart (D.ribbonLevelData.expandedPairing D.rowPeriods D.rowContours)
      (boundaryExpandNext (fun a => D.ribbonLevelData.residualLength a (D.rowPeriods a))
        D.core.orientation.boundaryStep)
      K (boundaryExpandColor (fun a => D.ribbonLevelData.residualLength a (D.rowPeriods a))
        D.ribbonLevelData.incomingPhase D.ribbonLevelData.coreColor) n :=
  D.expansionContoursColorChart.reindex D.rowSlotEquiv _ _ _
    D.rowSlotEquiv_next D.rowSlotEquiv_color D.rowSlotEquiv_transpose

/-- Every original occurrence, with its full face index, in row coordinates. -/
def rowSlots :
    BoundarySlots (fun a => D.ribbonLevelData.residualLength a (D.rowPeriods a)) ≃
      MixedTraceSlots K n :=
  D.rowSlotEquiv.trans (D.transport.traceExpansionSlots D.history.contractsDeletedSides)

@[simp] theorem rowWordChart_slots : D.rowWordChart.slots = D.rowSlots := by
  simp only [rowWordChart, TraceWordChart.reindex_slots,
    D.expansionContoursColorChart_slots, rowSlots]

/-- The decoded row matching is the original Wick matching itself. -/
theorem rowWordChart_matching : D.rowWordChart.matching = M :=
  (D.expansionContoursColorChart.reindex_matching D.rowSlotEquiv _ _ _
    D.rowSlotEquiv_next D.rowSlotEquiv_color D.rowSlotEquiv_transpose
    D.rowSlotEquiv_partner).trans D.expansionContoursColorChart_matching

theorem rowSlots_next
    (x : BoundarySlots (fun a => D.ribbonLevelData.residualLength a (D.rowPeriods a))) :
    D.rowSlots
        (boundaryExpandNext (fun a => D.ribbonLevelData.residualLength a (D.rowPeriods a))
          D.core.orientation.boundaryStep x) = traceNext K n (D.rowSlots x) := by
  simpa only [D.rowWordChart_slots] using D.rowWordChart.next_image x

theorem rowSlots_partner
    (x : BoundarySlots (fun a => D.ribbonLevelData.residualLength a (D.rowPeriods a))) :
    M.partner (D.rowSlots x) =
      D.rowSlots ((D.ribbonLevelData.expandedPairing D.rowPeriods D.rowContours).partner x) := by
  simpa only [D.rowWordChart_slots, D.rowWordChart_matching] using
    D.rowWordChart.matching_partner_image x

theorem rowSlots_letter
    (x : BoundarySlots (fun a => D.ribbonLevelData.residualLength a (D.rowPeriods a))) :
    (boundaryExpandColor (fun a => D.ribbonLevelData.residualLength a (D.rowPeriods a))
        D.ribbonLevelData.incomingPhase D.ribbonLevelData.coreColor x,
      (D.ribbonLevelData.expandedPairing D.rowPeriods D.rowContours).transpose x) =
        slotLetter K n (D.rowSlots x) := by
  simpa only [D.rowWordChart_slots] using D.rowWordChart.letter_image x

theorem rowSlots_phase
    (x : BoundarySlots (fun a => D.ribbonLevelData.residualLength a (D.rowPeriods a))) :
    boundaryExpandPhase (fun a => D.ribbonLevelData.residualLength a (D.rowPeriods a))
        D.ribbonLevelData.incomingPhase x = traceSlotPhase K n (D.rowSlots x) := by
  rw [D.rowSlotEquiv_phase, D.transport.traceExpansionPhase_original
    D.history.contractsDeletedSides]
  rfl

theorem rowSlots_last (a : D.core.orientation.StartFlag) :
    D.rowSlots ⟨a, Fin.last (D.ribbonLevelData.residualLength a (D.rowPeriods a))⟩ =
      (D.transport.inclusion a.val).1 := by
  change (D.transport.expansionStartEquiv D.history.contractsDeletedSides
    (D.rowSlotEquiv _)).val.1 = _
  rw [D.rowSlotEquiv_last, D.transport.expansionStartEquiv_last]
  rfl

/-- Every original Gram-block peak has its actual row owner and position. -/
def rowPeakCoordinates (j : Fin s) (b : Fin (n j)) :
    BoundarySlots (fun a => D.ribbonLevelData.residualLength a (D.rowPeriods a)) :=
  D.rowSlotEquiv.symm (D.peakGapCoordinates j b)

theorem rowPeakCoordinates_owner (j : Fin s) (b : Fin (n j)) :
    (D.rowPeakCoordinates j b).1 = (D.peakGapCoordinates j b).1 :=
  congrArg Sigma.fst (D.rowSlotEquiv.apply_symm_apply (D.peakGapCoordinates j b))

theorem rowPeakCoordinates_position (j : Fin s) (b : Fin (n j)) :
    (D.rowPeakCoordinates j b).2.val = (D.peakGapCoordinates j b).2.val :=
  congrArg (fun x : BoundarySlots D.transport.expansionLength => x.2.val)
    (D.rowSlotEquiv.apply_symm_apply (D.peakGapCoordinates j b))

theorem rowSlots_peak (j : Fin s) (b : Fin (n j)) :
    D.rowSlots (D.rowPeakCoordinates j b) =
      tracePeakSideAtBlock K n j (NeZero.pos K) b := by
  change D.transport.traceExpansionSlots D.history.contractsDeletedSides
    (D.rowSlotEquiv (D.rowSlotEquiv.symm (D.peakGapCoordinates j b))) = _
  rw [Equiv.apply_symm_apply]
  exact D.peakGapCoordinates_original j b

theorem rowSlots_peak_face (j : Fin s) (b : Fin (n j)) :
    (D.rowSlots (D.rowPeakCoordinates j b)).1 = j := by
  rw [D.rowSlots_peak]
  rfl

/-- Full occurrence indices are retained even when colors repeat. -/
theorem rowSlots_peak_val (j : Fin s) (b : Fin (n j)) :
    (D.rowSlots (D.rowPeakCoordinates j b)).2.val = 2 * K * b.val + K := by
  rw [D.rowSlots_peak]
  exact tracePeakSideAtBlock_val K n j (NeZero.pos K) b

theorem rowPeakCoordinates_first (hn : ∀ j, 0 < n j) (j : Fin s) :
    D.rowPeakCoordinates j ⟨0, hn j⟩ = D.rowSlotEquiv.symm (D.expandedPeak hn j) := by
  have h : D.peakGapCoordinates j ⟨0, hn j⟩ = D.expandedPeak hn j := by
    apply (D.transport.traceExpansionSlots D.history.contractsDeletedSides).injective
    rw [D.peakGapCoordinates_original, D.expandedPeak_slots]
  exact congrArg D.rowSlotEquiv.symm h

theorem rowSlots_first_peak_val (hn : ∀ j, 0 < n j) (j : Fin s) :
    (D.rowSlots (D.rowSlotEquiv.symm (D.expandedPeak hn j))).2.val = K := by
  rw [← D.rowPeakCoordinates_first hn j, D.rowSlots_peak_val]
  simp only [Nat.mul_zero, zero_add]

end
end GinibreProducts.Ribbon.TraceCorePruning
