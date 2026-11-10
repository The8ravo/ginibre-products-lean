import GinibreProducts.Ribbon.TraceCornerRows
import GinibreProducts.Ribbon.TraceOwnedExpansionMarks
import GinibreProducts.Ribbon.LeafCoreUniqueness
import GinibreProducts.Ribbon.PartialSignedContours
import GinibreProducts.Ribbon.TraceWordReconstruction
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

omit [NeZero K] in
theorem rowCoreColor_eq (a : D.core.orientation.StartFlag) :
    D.ribbonLevelData.coreColor a = D.transport.traceExpansionCoreColor a :=
  D.ribbonLevelData_coreColor a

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

end
end GinibreProducts.Ribbon.TraceCorePruning
