import GinibreProducts.Ribbon.TraceExpansionLetters
import GinibreProducts.Ribbon.BoundaryExpansionLetters
import GinibreProducts.Ribbon.TracePruningWordChart
import GinibreProducts.Ribbon.TraceFaceOrbit
import GinibreProducts.Ribbon.FaceCircuits

/-!
# Actual face labels of extracted trace blocks

The core face label and the literal expanded occurrence label agree through
the same corner contraction. Equal labels give one actual core boundary
cycle, so the decoder needs no separately supplied face-circuit chart.
-/

set_option autoImplicit false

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
theorem traceExpansionLabel_next (a : H.orientation.StartFlag) :
    t.traceExpansionLabel (H.orientation.boundaryStep a) = t.traceExpansionLabel a := by
  apply congrArg t.traceFaceLabel
  exact Quotient.sound (H.map.faceSetoid.symm (H.orientation.boundaryStep_same_face a))

omit [NeZero K] in
theorem traceExpansionLabel_cycle (a b : H.orientation.StartFlag)
    (hab : t.traceExpansionLabel a = t.traceExpansionLabel b) :
    H.orientation.boundaryStep.SameCycle a b := by
  apply (H.orientation.face_iff_boundaryStep_sameCycle a b).mp
  apply Quotient.exact
  apply t.faces.symm.injective
  apply (traceFlagFaceEquiv K n M).injective
  exact Subtype.ext hab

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
