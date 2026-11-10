import GinibreProducts.Ribbon.TraceCorePruning
import GinibreProducts.Ribbon.TraceExpansionFaces
import GinibreProducts.Ribbon.TracePeakCorners

/-!
# The original trace marks in the actual owned expansion

The first upper turn on each original trace face pulls back through the
actual pruning coordinates, retaining its face label and natural position.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.TraceCorePruning
noncomputable section

open TraceExpansion
open Series.TreeContour

variable {s K : ℕ} [NeZero K] {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}
    (D : TraceCorePruning K n M)

omit [NeZero K] in
private theorem original_cornerStart_slot
    (c : (traceFlagMap K n M).Corner) :
    ((traceFiniteOrientedRibbon K n M).orientation.cornerStartEquiv c).val.1 =
      traceCornerSlotEquiv K n M c := by
  induction c using Quotient.inductionOn with
  | h f =>
      rcases f with ⟨t, b⟩
      cases b <;> rfl

/-- The level-`K` corner in the first original Gram block. -/
def firstPeakCorner (hn : ∀ j, 0 < n j) (j : Fin s) :
    (traceFlagMap K n M).Corner :=
  (traceLevelKCornerEquiv K n M D.compatible j (NeZero.pos K) ⟨0, hn j⟩).val

/-- The before-letter flag of that exact original corner occurrence. -/
def firstPeakStart (hn : ∀ j, 0 < n j) (j : Fin s) :
    (traceFiniteOrientedRibbon K n M).orientation.StartFlag :=
  (traceFiniteOrientedRibbon K n M).orientation.cornerStartEquiv
    (D.firstPeakCorner hn j)

theorem firstPeakStart_slot (hn : ∀ j, 0 < n j) (j : Fin s) :
    (D.firstPeakStart hn j).val.1 =
      tracePeakSideAtBlock K n j (NeZero.pos K) ⟨0, hn j⟩ := by
  rw [firstPeakStart, original_cornerStart_slot]
  change traceCornerSlotEquiv K n M
    (tracePeakCornerAtBlock K n M j (NeZero.pos K) ⟨0, hn j⟩) = _
  exact traceCornerSlotEquiv_peakCornerAtBlock K n M j (NeZero.pos K) ⟨0, hn j⟩

/-- Coordinates of the first peak in the literal expanded carrier. -/
def expandedPeak (hn : ∀ j, 0 < n j) (j : Fin s) :
    SignedPairing.BoundarySlots D.transport.expansionLength :=
  (D.transport.expansionStartEquiv D.history.contractsDeletedSides).symm
    (D.firstPeakStart hn j)

theorem expandedPeak_original (hn : ∀ j, 0 < n j) (j : Fin s) :
    D.transport.expansionStartEquiv D.history.contractsDeletedSides
        (D.expandedPeak hn j) = D.firstPeakStart hn j :=
  (D.transport.expansionStartEquiv D.history.contractsDeletedSides).apply_symm_apply _

/-- The original chart locates the exact first-block peak, rather than a
different occurrence having the same phase. -/
theorem expandedPeak_slots (hn : ∀ j, 0 < n j) (j : Fin s) :
    D.transport.traceExpansionSlots D.history.contractsDeletedSides
        (D.expandedPeak hn j) =
      tracePeakSideAtBlock K n j (NeZero.pos K) ⟨0, hn j⟩ := by
  change (D.transport.expansionStartEquiv D.history.contractsDeletedSides
    (D.expandedPeak hn j)).val.1 = _
  rw [D.expandedPeak_original hn j]
  exact D.firstPeakStart_slot hn j

theorem expandedPeak_slots_face (hn : ∀ j, 0 < n j) (j : Fin s) :
    (D.transport.traceExpansionSlots D.history.contractsDeletedSides
      (D.expandedPeak hn j)).1 = j := by
  rw [D.expandedPeak_slots hn j]
  exact tracePeakSideAtBlock_face K n j (NeZero.pos K) ⟨0, hn j⟩

/-- Natural position in the full original face, before reducing modulo `2K`. -/
theorem expandedPeak_slots_val (hn : ∀ j, 0 < n j) (j : Fin s) :
    (D.transport.traceExpansionSlots D.history.contractsDeletedSides
      (D.expandedPeak hn j)).2.val = K := by
  rw [D.expandedPeak_slots hn j]
  simpa only [Nat.mul_zero, Nat.zero_add] using
    tracePeakSideAtBlock_val K n j (NeZero.pos K) ⟨0, hn j⟩

theorem expandedPeak_phase (hn : ∀ j, 0 < n j) (j : Fin s) :
    SignedPairing.boundaryExpandPhase D.transport.expansionLength
        D.transport.traceExpansionPhase (D.expandedPeak hn j) =
      (K : ZMod (2 * K)) := by
  rw [D.transport.traceExpansionPhase_original D.history.contractsDeletedSides]
  change ((D.transport.traceExpansionSlots D.history.contractsDeletedSides
    (D.expandedPeak hn j)).2.val : ZMod (2 * K)) = _
  exact congrArg (fun i : ℕ => (i : ZMod (2 * K))) (D.expandedPeak_slots_val hn j)

theorem expandedPeak_label (hn : ∀ j, 0 < n j) (j : Fin s) :
    D.transport.traceExpansionLabel (D.expandedPeak hn j).1 = j :=
  (D.transport.traceExpansionSlots_label D.history.contractsDeletedSides
    (D.expandedPeak hn j)).symm.trans (D.expandedPeak_slots_face hn j)

end
end GinibreProducts.Ribbon.TraceCorePruning
