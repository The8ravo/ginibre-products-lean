import GinibreProducts.Ribbon.TraceCorePruning
import GinibreProducts.Ribbon.TraceExpansionFaces
import GinibreProducts.Ribbon.TracePeakShift
import GinibreProducts.Ribbon.OwnedBoundaryDecoding
import GinibreProducts.Ribbon.BoundaryDecoderUniqueness

/-!
# The original trace marks in the actual owned expansion

The first upper turn on each original trace face pulls back through the
actual pruning coordinates. Its owner is the reduced side assigned to that
same original corner. Both its face label and its full natural position
are retained. Recovering the original trace start uses the inverse boundary
permutation on the whole expanded face.

These actual marks and the local letters of the extraction supply the
owned decoder. No choice of a completed word chart or of marks is an input.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.TraceCorePruning
noncomputable section

open TraceExpansion
open Series.TreeContour

variable {s K : ℕ} [NeZero K] {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}
    (D : TraceCorePruning K n M)

local instance coreStartFintype : Fintype D.core.orientation.StartFlag :=
  Fintype.ofFinite _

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

theorem firstPeakCorner_isLevelK (hn : ∀ j, 0 < n j) (j : Fin s) :
    IsTraceLevelKCorner K n M D.compatible j (D.firstPeakCorner hn j) :=
  (traceLevelKCornerEquiv K n M D.compatible j (NeZero.pos K) ⟨0, hn j⟩).property

theorem firstPeakCorner_eq_tracePeakMark (hn : ∀ j, 0 < n j) (j : Fin s) :
    D.firstPeakCorner hn j =
      Quotient.mk (traceFlagMap K n M).cornerSetoid
        (tracePeakMark K n j (NeZero.pos K) (hn j)) :=
  traceLevelKCornerEquiv_zero_eq_tracePeakMark K n M D.compatible j (NeZero.pos K) (hn j)

/-- The before-letter flag of that exact original corner occurrence. -/
def firstPeakStart (hn : ∀ j, 0 < n j) (j : Fin s) :
    (traceFiniteOrientedRibbon K n M).orientation.StartFlag :=
  (traceFiniteOrientedRibbon K n M).orientation.cornerStartEquiv
    (D.firstPeakCorner hn j)

theorem firstPeakStart_corner (hn : ∀ j, 0 < n j) (j : Fin s) :
    Quotient.mk (traceFlagMap K n M).cornerSetoid (D.firstPeakStart hn j).val =
      D.firstPeakCorner hn j :=
  (traceFiniteOrientedRibbon K n M).orientation.cornerStartEquiv.symm_apply_apply _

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

/-- An expanded block is owned by its actual reduced side occurrence. -/
def expandedOwner (a : D.core.orientation.StartFlag) : D.core.map.Side :=
  D.core.orientation.sideStartEquiv.symm a

/-- The reduced marked side is assigned to the first original upper turn. -/
def markedSides (hn : ∀ j, 0 < n j) (j : Fin s) : D.core.map.Side :=
  D.transport.assignedSide (D.firstPeakCorner hn j)

theorem expandedPeak_owner (hn : ∀ j, 0 < n j) (j : Fin s) :
    D.expandedOwner (D.expandedPeak hn j).1 = D.markedSides hn j := by
  have h := D.transport.expansionStartEquiv_ownedStart
    D.history.contractsDeletedSides (D.expandedPeak hn j)
  rw [D.expandedPeak_original hn j] at h
  change D.core.orientation.sideStartEquiv.symm (D.expandedPeak hn j).1 =
    D.transport.assignedSide (D.firstPeakCorner hn j)
  rw [← h]
  change D.core.orientation.sideStartEquiv.symm
      (D.core.orientation.cornerStartEquiv (D.transport.corners
        (Quotient.mk (traceFlagMap K n M).cornerSetoid
          (D.firstPeakStart hn j).val))) = _
  rw [D.firstPeakStart_corner hn j]
  rfl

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

omit [NeZero K] in
theorem expandedOwner_face (a : D.core.orientation.StartFlag) :
    D.transport.traceFaceLabel (D.core.map.sideFace (D.expandedOwner a)) =
      D.transport.traceExpansionLabel a := by
  rw [expandedOwner, D.core.orientation.sideStartEquiv_symm_apply]
  rfl

theorem markedSides_face (hn : ∀ j, 0 < n j) (j : Fin s) :
    D.transport.traceFaceLabel (D.core.map.sideFace (D.markedSides hn j)) = j := by
  change D.transport.traceFaceLabel
    (D.core.map.sideFace (D.transport.assignedSide (D.firstPeakCorner hn j))) = j
  rw [D.transport.assignedSide_face]
  change traceFlagFaceLabel K n M
    (D.transport.faces.symm (D.transport.faces
      ((traceFlagMap K n M).cornerFace (D.firstPeakCorner hn j)))) = j
  rw [D.transport.faces.symm_apply_apply, traceCorner_faceLabel]
  exact (D.firstPeakCorner_isLevelK hn j).1

private theorem equiv_inverse_iterate_image {α β : Type*}
    (e : α ≃ β) (p : Equiv.Perm α) (q : Equiv.Perm β)
    (hnext : ∀ x, e (p x) = q (e x)) (m : ℕ) (x : α) :
    e ((p.symm^[m]) x) = (q.symm^[m]) (e x) := by
  have hinv : ∀ y, e (p.symm y) = q.symm (e y) := by
    intro y
    apply q.injective
    rw [q.apply_symm_apply, ← hnext, p.apply_symm_apply]
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', hinv, ih, Function.iterate_succ_apply']

/-- The inverse acts on the full expanded occurrence circuit and returns
the original position-zero mark on this labelled face. -/
theorem expandedPeak_inverse_start_slots (hn : ∀ j, 0 < n j) (j : Fin s)
    (hlen : 0 < (traceLetters K (n j)).length) :
    D.transport.traceExpansionSlots D.history.contractsDeletedSides
        (((SignedPairing.boundaryExpandNext D.transport.expansionLength
          D.core.orientation.boundaryStep).symm^[K]) (D.expandedPeak hn j)) =
      (traceFaceMark K n j hlen).1 := by
  have hnext := (D.transport.tracePruningWordChart D.history.contractsDeletedEdges
    D.history.contractsDeletedSides D.history.firstReturnCompatible).next_image
  rw [equiv_inverse_iterate_image
    (D.transport.traceExpansionSlots D.history.contractsDeletedSides)
    (SignedPairing.boundaryExpandNext D.transport.expansionLength
      D.core.orientation.boundaryStep) (traceNext K n) hnext K,
    D.expandedPeak_slots hn j,
    ← traceNext_iterate_K_faceMark K n j (NeZero.pos K) (hn j) hlen]
  exact Function.LeftInverse.iterate (traceNext K n).symm_apply_apply K _

/-- The actual first upper turns are eligible marks on their assigned sides. -/
def ownedMarks (hn : ∀ j, 0 < n j) :
    SignedPairing.OwnedBoundaryMarkChoices D.transport.expansionLength
      D.transport.traceExpansionPhase D.expandedOwner (D.markedSides hn) :=
  fun j => ⟨D.expandedPeak hn j, D.expandedPeak_owner hn j, D.expandedPeak_phase hn j⟩

/-- All local decoder inputs come from this same actual pruning. -/
def ownedDecoder (hn : ∀ j, 0 < n j) :
    SignedPairing.OwnedBoundaryDecoder D.transport.traceExpansionCorePairing
      D.core.orientation.boundaryStep D.transport.expansionLength
      D.transport.traceExpansionPhase D.transport.traceExpansionCoreColor
      D.expandedOwner (D.markedSides hn) where
  label := D.transport.traceExpansionLabel
  label_next := D.transport.traceExpansionLabel_next
  label_cycle := D.transport.traceExpansionLabel_cycle
  ownerFace := fun b => D.transport.traceFaceLabel (D.core.map.sideFace b)
  owner_face := D.expandedOwner_face
  marked_face := D.markedSides_face hn
  seam := D.transport.traceExpansionPhase_seam D.history
  terminal := D.transport.traceExpansion_terminalLetter
  core_compatible := D.transport.traceExpansion_coreColor_compatible D.compatible
  core_connected :=
    (D.core.orientation.startPairingFlagIso
      (D.transport.restrictRaw ((traceSignedPairing K n M).rawColoring
        (traceNext K n)))).incidenceEquiv.connected_map D.connected

/-- Actual face powers, with the original first-block peaks as marks. -/
def ownedData (hn : ∀ j, 0 < n j) :
    BoundaryTraceDecoder.Data
      (SignedPairing.boundaryExpandNext D.transport.expansionLength
        D.core.orientation.boundaryStep) K s :=
  (D.ownedDecoder hn).data (D.ownedMarks hn)

@[simp] theorem ownedData_label (hn : ∀ j, 0 < n j)
    (x : SignedPairing.BoundarySlots D.transport.expansionLength) :
    (D.ownedData hn).label x = D.transport.traceExpansionLabel x.1 := rfl

@[simp] theorem ownedData_mark (hn : ∀ j, 0 < n j) (j : Fin s) :
    (D.ownedData hn).mark j = D.expandedPeak hn j := rfl

/-- The independently decoded powers are the original literal trace powers. -/
theorem ownedData_powers (hn : ∀ j, 0 < n j) : (D.ownedData hn).powers = n := by
  apply (D.ownedData hn).powers_eq_of_chart
    (D.transport.tracePruningWordChart D.history.contractsDeletedEdges
      D.history.contractsDeletedSides D.history.firstReturnCompatible)
  intro x
  exact D.transport.traceExpansionSlots_label D.history.contractsDeletedSides x

theorem ownedData_powers_pos (hn : ∀ j, 0 < n j) (j : Fin s) :
    0 < (D.ownedData hn).powers j := by
  rw [D.ownedData_powers hn]
  exact hn j

/-- The owned decoder's start is the very same original trace occurrence. -/
theorem ownedData_start_slots (hn : ∀ j, 0 < n j) (j : Fin s)
    (hlen : 0 < (traceLetters K (n j)).length) :
    D.transport.traceExpansionSlots D.history.contractsDeletedSides
        ((D.ownedData hn).start j).val = (traceFaceMark K n j hlen).1 := by
  rw [(D.ownedData hn).start_val]
  exact D.expandedPeak_inverse_start_slots hn j hlen

end
end GinibreProducts.Ribbon.TraceCorePruning
