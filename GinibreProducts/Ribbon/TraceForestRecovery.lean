import GinibreProducts.Ribbon.TraceForestExpansion
import GinibreProducts.Ribbon.TraceOwnedExpansionMarks
import GinibreProducts.Ribbon.BoundaryDecoderUniqueness

/-!
# The marked forest decoder recovers the original trace matching

The extracted contour pairing and colors give an original-occurrence word
chart. The first original upper-turn mark fixes each whole face chart.
Decoder uniqueness then identifies both the recovered powers and the
matching, with their dependent slot type, with the original input.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.TraceCorePruning
noncomputable section

open TraceExpansion Series.TreeContour

variable {s K : ℕ} [NeZero K] {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)} (D : TraceCorePruning K n M)

local instance recoveryCoreStartFintype : Fintype D.core.orientation.StartFlag :=
  Fintype.ofFinite _

def expansionContoursColorChart :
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

@[simp] theorem expansionContoursColorChart_slots :
    D.expansionContoursColorChart.slots =
      D.transport.traceExpansionSlots D.history.contractsDeletedSides := by
  rw [expansionContoursColorChart, TraceWordChart.congrColor_slots,
    D.expansionContoursWordChart_slots]

theorem expansionContoursColorChart_matching :
    D.expansionContoursColorChart.matching = M := by
  rw [expansionContoursColorChart, TraceWordChart.congrColor_matching]
  exact D.expansionContours_original_matching

/-- The decoded matching includes its actual recovered face powers. -/
def decodedForests (hn : ∀ j, 0 < n j) :
    Σ m : Fin s → ℕ, Probability.PerfectMatching (MixedTraceSlots K m) :=
  ⟨(D.ownedData hn).powers,
    (D.ownedDecoder hn).matching D.expansionContour (D.ownedMarks hn)⟩

/-- The decoder acts on the same concrete signed pairing and agrees with
the original chart at the same first-block peak on every labelled face. -/
theorem forestDecoderChart_heq (hn : ∀ j, 0 < n j) :
    HEq ((D.ownedDecoder hn).chart D.expansionContour (D.ownedMarks hn))
      D.expansionContoursColorChart := by
  apply (D.ownedData hn).traceWordChart_heq_of_chart
    (SignedPairing.boundaryExpand_letter D.transport.traceExpansionCorePairing
      D.transport.expansionLength D.transport.traceExpansionPhase
      D.transport.traceExpansionCoreColor D.expansionContour
      D.transport.traceExpansion_terminalLetter)
    D.expansionContoursColorChart
  · intro x
    rw [D.expansionContoursColorChart_slots]
    exact D.transport.traceExpansionSlots_label D.history.contractsDeletedSides x
  · intro j
    rw [D.ownedData_mark, D.expansionContoursColorChart_slots]
    exact D.expandedPeak_slots_val hn j

/-- A full inverse identity for the actual forest decoder, including the
original powers and every original Wick partner occurrence. -/
theorem decodedForests_eq_original (hn : ∀ j, 0 < n j) :
    D.decodedForests hn = ⟨n, M⟩ := by
  let Q := SignedPairing.boundaryExpandPartialPairing
    D.transport.traceExpansionCorePairing D.transport.expansionLength
    D.transport.traceExpansionPhase D.expansionContour
  let p := SignedPairing.boundaryExpandNext D.transport.expansionLength
    D.core.orientation.boundaryStep
  let color := SignedPairing.boundaryExpandColor D.transport.expansionLength
    D.transport.traceExpansionPhase D.transport.traceExpansionCoreColor
  have hc :
      (⟨(D.ownedData hn).powers,
        (D.ownedDecoder hn).chart D.expansionContour (D.ownedMarks hn)⟩ :
        Σ m : Fin s → ℕ, TraceWordChart Q p K color m) =
      ⟨n, D.expansionContoursColorChart⟩ :=
    Sigma.ext (D.ownedData_powers hn) (D.forestDecoderChart_heq hn)
  have hm := congrArg
    (fun x : Σ m : Fin s → ℕ, TraceWordChart Q p K color m =>
      (⟨x.1, x.2.matching⟩ :
        Σ m : Fin s → ℕ, Probability.PerfectMatching (MixedTraceSlots K m))) hc
  change D.decodedForests hn = ⟨n, D.expansionContoursColorChart.matching⟩ at hm
  rw [D.expansionContoursColorChart_matching] at hm
  exact hm

end
end GinibreProducts.Ribbon.TraceCorePruning
