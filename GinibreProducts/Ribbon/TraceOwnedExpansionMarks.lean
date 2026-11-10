import GinibreProducts.Ribbon.TraceCornerPhases
import GinibreProducts.Ribbon.PruningBoundaryExpansion
import GinibreProducts.Ribbon.SignedStartNormalization
import GinibreProducts.Ribbon.BoundaryExpansionLetters
import GinibreProducts.Ribbon.TracePruningWordChart
import GinibreProducts.Ribbon.TraceFaceOrbit
import GinibreProducts.Ribbon.FaceCircuits
import GinibreProducts.Ribbon.TraceCorePruning
import GinibreProducts.Ribbon.TracePeakCorners

set_option autoImplicit false

/-!
# Actual terminal letters and seams of trace-core expansions

The phases and the terminal core signs are restrictions of the original
trace occurrences. The seam is obtained from the actual preceding retained
side. These are the local decoder inputs, rather than an assumed completed
periodic word.
-/


namespace GinibreProducts.Ribbon.RibbonPruningTransport
noncomputable section

open TraceExpansion Series.TreeContour

variable {s K : ℕ} [NeZero K] {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}
    {H : FiniteOrientedRibbon}
    (t : RibbonPruningTransport (traceFiniteOrientedRibbon K n M) H)

def traceExpansionPhase (a : H.orientation.StartFlag) : ZMod (2 * K) :=
  t.traceIntervalPhase (H.orientation.sideStartEquiv.symm a)

def traceExpansionCoreColor (a : H.orientation.StartFlag) : Fin K :=
  slotColor K n (t.startFlagEmbedding a).val.1

def traceExpansionCorePairing : SignedPairing H.orientation.StartFlag :=
  H.orientation.startPairing
    (t.restrictRaw ((traceSignedPairing K n M).rawColoring (traceNext K n)))

end
end GinibreProducts.Ribbon.RibbonPruningTransport

/-!
# Actual face labels of extracted trace blocks

The core face label and the literal expanded occurrence label agree through
the same corner contraction. Equal labels give one actual core boundary
cycle, so the decoder needs no separately supplied face-circuit chart.
-/


namespace GinibreProducts.Ribbon.RibbonPruningTransport
noncomputable section

open TraceExpansion Series.TreeContour

variable {s K : ℕ} [NeZero K] {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}
    {H : FiniteOrientedRibbon}
    (t : RibbonPruningTransport (traceFiniteOrientedRibbon K n M) H)

def traceExpansionLabel (a : H.orientation.StartFlag) : Fin s :=
  t.traceFaceLabel (Quotient.mk H.map.faceSetoid a.val)

omit [NeZero K] in
theorem expansionStartEquiv_ownedStart (hSides : t.ContractsDeletedSides)
    (x : SignedPairing.BoundarySlots t.expansionLength) :
    t.ownedStart (t.expansionStartEquiv hSides x) = x.1 := by
  change t.ownedStart (t.startGapEquiv hSides
    ⟨x.1, finCongr (t.expansionLength_add_one x.1) x.2⟩) = x.1
  rw [← t.startGapEquiv_symm_owner]
  exact congrArg Sigma.fst ((t.startGapEquiv hSides).symm_apply_apply _)

omit [NeZero K] in
theorem traceExpansionSlots_label (hSides : t.ContractsDeletedSides)
    (x : SignedPairing.BoundarySlots t.expansionLength) :
    (t.traceExpansionSlots hSides x).1 = t.traceExpansionLabel x.1 := by
  have hc := (t.ownedStart_eq_iff (t.expansionStartEquiv hSides x) x.1).mp
    (t.expansionStartEquiv_ownedStart hSides x)
  have hf := congrArg H.map.cornerFace hc
  rw [← t.corner_face] at hf
  change t.faces
      (Quotient.mk (traceFlagMap K n M).faceSetoid
        (t.expansionStartEquiv hSides x).val) =
    Quotient.mk H.map.faceSetoid x.1.val at hf
  change _ = traceFlagFaceLabel K n M
    (t.faces.symm (Quotient.mk H.map.faceSetoid x.1.val))
  rw [← hf, t.faces.symm_apply_apply]
  rfl

/-- The expanded phase is evaluated at the exact original occurrence. -/
theorem traceExpansionPhase_original (hSides : t.ContractsDeletedSides)
    (x : SignedPairing.BoundarySlots t.expansionLength) :
    SignedPairing.boundaryExpandPhase t.expansionLength t.traceExpansionPhase x =
      traceBoundaryPhase K n M (t.expansionStartEquiv hSides x) := by
  rw [t.expansionStartEquiv_val]
  have hphase := traceBoundaryPhase_boundaryStep_iterate K n M (NeZero.pos K)
    (FirstReturn.previousRetained
      (traceFiniteOrientedRibbon K n M).orientation.boundaryStep
      (Set.range t.startFlagEmbedding) (t.retainedStart x.1)).val (x.2.val + 1)
  refine Eq.trans ?_ hphase.symm
  change traceBoundaryPhase K n M
      (t.tracePreviousRetained (H.orientation.sideStartEquiv.symm x.1)) + 1 +
        (x.2.val : ZMod (2 * K)) =
    traceBoundaryPhase K n M
      (FirstReturn.previousRetained
        (traceFiniteOrientedRibbon K n M).orientation.boundaryStep
        (Set.range t.startFlagEmbedding) (t.retainedStart x.1)).val +
      ((x.2.val + 1 : ℕ) : ZMod (2 * K))
  simp only [tracePreviousRetained, H.orientation.sideStartEquiv.apply_symm_apply,
    Nat.cast_add, Nat.cast_one]
  abel

/-- Literal phase and terminal color formulas recover the same original
slot colors, without adding a completed-word hypothesis. -/
theorem traceExpansionColor_eq_boundaryExpandColor (hSides : t.ContractsDeletedSides) :
    t.traceExpansionColor hSides =
      SignedPairing.boundaryExpandColor t.expansionLength t.traceExpansionPhase
        t.traceExpansionCoreColor := by
  funext x
  rcases x with ⟨a, i⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [SignedPairing.boundaryExpandColor_last]
    change slotColor K n (t.expansionStartEquiv hSides
      ⟨a, Fin.last (t.expansionLength a)⟩).val.1 = _
    rw [t.expansionStartEquiv_last]
    rfl
  · rw [SignedPairing.boundaryExpandColor_interior]
    have hl := congrArg Prod.fst
      (traceBoundaryColorTranspose_eq_ginibreLetter K n M (NeZero.pos K)
        (t.expansionStartEquiv hSides ⟨a, i.castSucc⟩))
    rw [← t.traceExpansionPhase_original hSides] at hl
    exact hl

end
end GinibreProducts.Ribbon.RibbonPruningTransport

/-!
# The original trace marks in the actual owned expansion

The first upper turn on each original trace face pulls back through the
actual pruning coordinates, retaining its face label and natural position.
-/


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
