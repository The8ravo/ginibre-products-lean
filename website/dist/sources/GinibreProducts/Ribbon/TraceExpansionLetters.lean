import GinibreProducts.Ribbon.TraceCornerPhases
import GinibreProducts.Ribbon.PruningBoundaryExpansion
import GinibreProducts.Ribbon.SignedStartNormalization

/-!
# Actual terminal letters and seams of trace-core expansions

The phases and the terminal core signs are restrictions of the original
trace occurrences. The seam is obtained from the actual preceding retained
side. These are the local decoder inputs, rather than an assumed completed
periodic word.
-/

set_option autoImplicit false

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

theorem traceExpansionPhase_terminal (a : H.orientation.StartFlag) :
    t.traceExpansionPhase a + (t.expansionLength a : ZMod (2 * K)) =
      traceBoundaryPhase K n M (t.startFlagEmbedding a) := by
  have h := t.traceIntervalPhase_add_length (NeZero.pos K)
    (H.orientation.sideStartEquiv.symm a)
  simpa only [traceExpansionPhase, traceIntervalLength, expansionLength,
    traceRetainedStart, H.orientation.sideStartEquiv.apply_symm_apply] using h

theorem traceExpansionPhase_seam (history : t.IsLeafPruning)
    (a : H.orientation.StartFlag) :
    t.traceExpansionPhase (H.orientation.boundaryStep a) =
      t.traceExpansionPhase a + (t.expansionLength a : ZMod (2 * K)) + 1 := by
  rw [t.traceExpansionPhase_terminal]
  change traceBoundaryPhase K n M
    (t.tracePreviousRetained
      (H.orientation.sideStartEquiv.symm (H.orientation.boundaryStep a))) + 1 = _
  rw [t.tracePreviousRetained_eq history,
    H.orientation.sideStartEquiv.apply_symm_apply,
    H.orientation.boundaryStep.symm_apply_apply]

omit [NeZero K] in
theorem traceExpansionCorePairing_transpose (a : H.orientation.StartFlag) :
    t.traceExpansionCorePairing.transpose a =
      traceTranspose K n (t.startFlagEmbedding a).val.1 := by
  rw [traceExpansionCorePairing, H.orientation.startPairing_transpose]
  exact (traceSignedPairing K n M).rawColoring_startFlag (traceNext K n)
    (t.startFlagEmbedding a)

theorem traceExpansion_terminalLetter (a : H.orientation.StartFlag) :
    ginibreLetter K
        (t.traceExpansionPhase a + (t.expansionLength a : ZMod (2 * K))) =
      (t.traceExpansionCoreColor a, t.traceExpansionCorePairing.transpose a) := by
  rw [t.traceExpansionPhase_terminal, t.traceExpansionCorePairing_transpose]
  exact (traceBoundaryColorTranspose_eq_ginibreLetter K n M (NeZero.pos K)
    (t.startFlagEmbedding a)).symm

omit [NeZero K] in
theorem traceExpansion_coreColor_compatible
    (h : WickQuotient.traceColorCompatible K n M) (a : H.orientation.StartFlag) :
    t.traceExpansionCoreColor (t.traceExpansionCorePairing.partner a) =
      t.traceExpansionCoreColor a := by
  let f := t.startFlagEmbedding a
  let e := (traceSignedPairing K n M).startFlagEquiv (traceNext K n)
  have he : e f.val.1 = f := e.apply_symm_apply f
  have hp := t.startPairing_partner_inclusion
    ((traceSignedPairing K n M).rawColoring (traceNext K n)) a
  have hq := (traceSignedPairing K n M).startPairing_partner_startFlag (traceNext K n)
    ((traceSignedPairing K n M).rawColoring (traceNext K n)) f.val.1
  change
    ((traceFiniteOrientedRibbon K n M).orientation.startPairing
      ((traceSignedPairing K n M).rawColoring (traceNext K n))).partner (e f.val.1) =
      e (M.partner f.val.1) at hq
  rw [he] at hq
  have hh := congrArg (fun q : (traceFiniteOrientedRibbon K n M).orientation.StartFlag =>
    q.val.1) (hp.trans hq)
  change (t.startFlagEmbedding (t.traceExpansionCorePairing.partner a)).val.1 =
    M.partner f.val.1 at hh
  change slotColor K n (t.startFlagEmbedding (t.traceExpansionCorePairing.partner a)).val.1 =
    slotColor K n f.val.1
  rw [hh]
  exact (h f.val.1).symm

end
end GinibreProducts.Ribbon.RibbonPruningTransport
