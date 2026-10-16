import GinibreProducts.Ribbon.PruningBoundaryExpansion
import GinibreProducts.Ribbon.TraceWordReconstruction
import GinibreProducts.Ribbon.SignedStartNormalization
import GinibreProducts.Ribbon.TracePruning

/-!
# The original trace chart of its extracted boundary blocks

The literal first-arrival interval coordinates provide a trace-word chart
back to the original labelled occurrences. Decoding the extracted signed
pairing through this chart recovers the original Wick partner map exactly.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.RibbonPruningTransport
noncomputable section
attribute [local instance] Classical.propDecidable

open TraceExpansion

variable {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}
    {H : FiniteOrientedRibbon}
    (t : RibbonPruningTransport (traceFiniteOrientedRibbon K n M) H)

def traceExpansionSlots (hSides : t.ContractsDeletedSides) :
    SignedPairing.BoundarySlots t.expansionLength ≃ MixedTraceSlots K n :=
  (t.expansionStartEquiv hSides).trans
    ((traceSignedPairing K n M).startFlagEquiv (traceNext K n)).symm

@[simp] theorem traceExpansionSlots_apply (hSides : t.ContractsDeletedSides)
    (a : SignedPairing.BoundarySlots t.expansionLength) :
    t.traceExpansionSlots hSides a = (t.expansionStartEquiv hSides a).val.1 := rfl

def traceExpansionColor (hSides : t.ContractsDeletedSides)
    (a : SignedPairing.BoundarySlots t.expansionLength) : Fin K :=
  slotColor K n (t.traceExpansionSlots hSides a)

def tracePruningWordChart (hEdges : t.ContractsDeletedEdges)
    (hSides : t.ContractsDeletedSides) (hreturn : t.FirstReturnCompatible) :
    TraceWordChart
      (t.expansionPairing hEdges hSides
        ((traceSignedPairing K n M).rawColoring (traceNext K n)))
      (SignedPairing.boundaryExpandNext t.expansionLength H.orientation.boundaryStep)
      K (t.traceExpansionColor hSides) n where
  slots := t.traceExpansionSlots hSides
  next_image a := by
    change ((traceSignedPairing K n M).startFlagEquiv (traceNext K n)).symm
        (t.expansionStartEquiv hSides
          (SignedPairing.boundaryExpandNext t.expansionLength H.orientation.boundaryStep a)) = _
    rw [t.expansionStartEquiv_next hSides hreturn]
    exact (traceSignedPairing K n M).startFlagEquiv_symm_boundaryStep
      (traceNext K n) (t.expansionStartEquiv hSides a)
  letter_image a := by
    apply Prod.ext
    · rfl
    · rw [t.expansionPairing_transpose,
        FaceOrientation.startPairing_transpose, SignedPairing.rawColoring_startFlag]
      rfl

/-- Reconstruction retains the original partner at every literal trace slot. -/
theorem tracePruningWordChart_matching (hEdges : t.ContractsDeletedEdges)
    (hSides : t.ContractsDeletedSides) (hreturn : t.FirstReturnCompatible) :
    (t.tracePruningWordChart hEdges hSides hreturn).matching = M := by
  apply (t.tracePruningWordChart hEdges hSides hreturn).matching_unique M
  intro a
  let e := (traceSignedPairing K n M).startFlagEquiv (traceNext K n)
  apply e.injective
  change e (M.partner (t.traceExpansionSlots hSides a)) =
    e (e.symm (t.expansionStartEquiv hSides
      ((t.expansionPairing hEdges hSides
        ((traceSignedPairing K n M).rawColoring (traceNext K n))).partner a)))
  rw [e.apply_symm_apply, t.expansionPairing_partner]
  have hp := (traceSignedPairing K n M).startPairing_partner_startFlag
    (traceNext K n) ((traceSignedPairing K n M).rawColoring (traceNext K n))
    (t.traceExpansionSlots hSides a)
  have he : e (t.traceExpansionSlots hSides a) = t.expansionStartEquiv hSides a :=
    e.apply_symm_apply _
  change
    ((traceFiniteOrientedRibbon K n M).orientation.startPairing
      ((traceSignedPairing K n M).rawColoring (traceNext K n))).partner
        (e (t.traceExpansionSlots hSides a)) =
      e (M.partner (t.traceExpansionSlots hSides a)) at hp
  rw [he] at hp
  exact hp.symm

end
end GinibreProducts.Ribbon.RibbonPruningTransport
