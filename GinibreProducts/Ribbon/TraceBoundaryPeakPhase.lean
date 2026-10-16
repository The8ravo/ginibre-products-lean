import GinibreProducts.Ribbon.TraceBoundaryPhases
import GinibreProducts.Ribbon.TracePeakCorners

/-!
# Actual level-K corners and the literal trace phase

Eligibility is tested on original corner occurrences.  A corner is at
level `K` exactly when its following original side starts at Gram phase
`K`.  This criterion does not identify different occurrences of that phase.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

open TraceExpansion
open Series.TreeContour

theorem ginibreLetter_startLevel_eq_top_iff (K : ℕ) [NeZero K]
    (p : ZMod (2 * K)) :
    (ginibreLetter K p).1.val + Bool.toNat (ginibreLetter K p).2 = K ↔
      p = (K : ZMod (2 * K)) := by
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hp := p.val_lt
  have hvalK : (K : ZMod (2 * K)).val = K :=
    ZMod.val_natCast_of_lt (by omega)
  have heq : p = (K : ZMod (2 * K)) ↔ p.val = K := by
    constructor
    · intro h
      rw [h, hvalK]
    · intro h
      exact ZMod.val_injective (2 * K) (h.trans hvalK.symm)
  rw [heq]
  by_cases h : p.val < K <;>
    simp only [ginibreLetter, h, ↓reduceDIte, Bool.toNat_false, Bool.toNat_true,
      Nat.add_zero] <;> omega

theorem traceBoundaryStartLevel_eq_top_iff_phase {s K : ℕ} [NeZero K]
    (n : Fin s → ℕ) (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M)
    (f : TraceBoundaryStartFlag K n M) :
    traceBoundaryStartLevel K n M h f = K ↔
      traceBoundaryPhase K n M f = (K : ZMod (2 * K)) := by
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hlevel : traceBoundaryStartLevel K n M h f =
      (slotColor K n f.val.1).val + Bool.toNat (traceTranspose K n f.val.1) := by
    obtain ⟨a, rfl⟩ :=
      ((traceSignedPairing K n M).startFlagEquiv (traceNext K n)).surjective f
    exact traceFlagLevelNat_start_eq K n M a
  rw [hlevel]
  have hl := congrArg (fun a : Fin K × Bool => a.1.val + Bool.toNat a.2)
    (traceBoundaryColorTranspose_eq_ginibreLetter K n M hK f)
  rw [hl]
  exact ginibreLetter_startLevel_eq_top_iff K (traceBoundaryPhase K n M f)

theorem traceCornerLevelNat_startFlag {s K : ℕ}
    (n : Fin s → ℕ) (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M)
    (f : TraceBoundaryStartFlag K n M) :
    traceCornerLevelNat K n M h
        (Quotient.mk (traceFlagMap K n M).cornerSetoid f.val) =
      traceBoundaryStartLevel K n M h f := rfl

theorem traceCornerLevelNat_eq_top_iff_phase {s K : ℕ} [NeZero K]
    (n : Fin s → ℕ) (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M)
    (f : TraceBoundaryStartFlag K n M) :
    traceCornerLevelNat K n M h
        (Quotient.mk (traceFlagMap K n M).cornerSetoid f.val) = K ↔
      traceBoundaryPhase K n M f = (K : ZMod (2 * K)) :=
  traceBoundaryStartLevel_eq_top_iff_phase n M h f

end
end GinibreProducts.Ribbon
