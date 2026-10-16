import GinibreProducts.Ribbon.TracePeakCorners
import Mathlib.Logic.Function.Iterate

/-!
# The fixed cyclic shift from the trace start to the upper turn

The literal trace starts at level zero.  Advancing exactly `K` sides reaches
the original upper-turn corner in its first Gram block.  This is an equality
of corner occurrences, before identifying any visits to the same vertex.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section
open TraceExpansion

/-- Advance one corner in the prescribed direction of each trace polygon. -/
def traceCornerStep {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) :
    Equiv.Perm (traceFlagMap K n M).Corner :=
  (traceCornerSlotEquiv K n M).trans
    ((traceNext K n).trans (traceCornerSlotEquiv K n M).symm)

/-- The occurrence step traverses one actual side and its following corner. -/
theorem traceCornerStep_start {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (t : MixedTraceSlots K n) :
    traceCornerStep K n M
        (Quotient.mk (traceFlagMap K n M).cornerSetoid (t, false)) =
      Quotient.mk (traceFlagMap K n M).cornerSetoid
        ((traceFlagMap K n M).r1 ((traceFlagMap K n M).r0 (t, false))) := rfl

@[simp] theorem traceCornerSlotEquiv_step {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (c : (traceFlagMap K n M).Corner) :
    traceCornerSlotEquiv K n M (traceCornerStep K n M c) =
      traceNext K n (traceCornerSlotEquiv K n M c) := by
  exact (traceCornerSlotEquiv K n M).apply_symm_apply _

theorem traceCornerSlotEquiv_iterate {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (c : (traceFlagMap K n M).Corner) (m : ℕ) :
    traceCornerSlotEquiv K n M ((traceCornerStep K n M)^[m] c) =
      (traceNext K n)^[m] (traceCornerSlotEquiv K n M c) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [Function.iterate_succ', Function.comp_apply,
        traceCornerSlotEquiv_step, ih]

/-- Exactly `K` literal boundary steps take the first side to the transposed
top-factor side, which follows the upper-turn corner. -/
theorem traceNext_iterate_K_faceMark {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (hK : 0 < K) (hn : 0 < n j)
    (hlen : 0 < (traceLetters K (n j)).length) :
    (traceNext K n)^[K] (traceFaceMark K n j hlen).1 =
      tracePeakSideAtBlock K n j hK ⟨0, hn⟩ := by
  have hlt : K < (traceLetters K (n j)).length := by
    rw [length_traceLetters]
    have hmul : 2 * K ≤ 2 * K * n j := by
      calc
        2 * K = 2 * K * 1 := by omega
        _ ≤ 2 * K * n j := Nat.mul_le_mul_left _ hn
    omega
  let v : Fin (traceLetters K (n j)).length := ⟨K, hlt⟩
  haveI : NeZero (traceLetters K (n j)).length := ⟨Nat.ne_of_gt hlen⟩
  have hrot : (finRotate (traceLetters K (n j)).length)^[K]
      (⟨0, hlen⟩ : Fin (traceLetters K (n j)).length) = v := by
    change (finRotate (traceLetters K (n j)).length)^[v.val] 0 = v
    rw [← finCycle_eq_finRotate_iterate (k := v), finCycle_apply, zero_add]
  change (traceNext K n)^[K]
      (toLex ⟨j, (⟨0, hlen⟩ : Fin (traceLetters K (n j)).length)⟩) = _
  rw [traceNext_iterate_apply, hrot]
  apply (ofLex : MixedTraceSlots K n ≃
    Σ i : Fin s, Fin (traceLetters K (n i)).length).injective
  have hface := (tracePeakSideAtBlock_face K n j hK ⟨0, hn⟩).symm
  refine Sigma.ext hface ?_
  apply (Fin.heq_ext_iff (congrArg
    (fun i : Fin s => (traceLetters K (n i)).length) hface)).mpr
  change K = (tracePeakSideAtBlock K n j hK ⟨0, hn⟩).2.val
  simpa only [Nat.mul_zero, Nat.zero_add] using
    (tracePeakSideAtBlock_val K n j hK ⟨0, hn⟩).symm

/-- The manuscript's upper-turn mark is obtained from the literal level-zero
mark by the fixed `K`-step cyclic shift, as an original corner occurrence. -/
theorem traceCornerStep_iterate_K_faceMark {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (j : Fin s) (hK : 0 < K) (hn : 0 < n j)
    (hlen : 0 < (traceLetters K (n j)).length) :
    (traceCornerStep K n M)^[K]
      (Quotient.mk (traceFlagMap K n M).cornerSetoid
        (traceFaceMark K n j hlen)) =
      Quotient.mk (traceFlagMap K n M).cornerSetoid
        (tracePeakMark K n j hK hn) := by
  rw [← tracePeakCornerAtBlock_zero_eq_tracePeakMark K n M j hK hn]
  apply (traceCornerSlotEquiv K n M).injective
  rw [traceCornerSlotEquiv_iterate]
  change (traceNext K n)^[K] (traceFaceMark K n j hlen).1 =
    traceCornerSlotEquiv K n M (tracePeakCornerAtBlock K n M j hK ⟨0, hn⟩)
  rw [traceNext_iterate_K_faceMark K n j hK hn hlen]
  exact (traceCornerSlotEquiv_peakCornerAtBlock K n M j hK ⟨0, hn⟩).symm

/-- Recover the same labelled trace start by moving `K` steps backwards from
its upper-turn mark.  The inverse acts on the complete occurrence circuit;
it does not identify different Gram blocks having the same color phase. -/
theorem traceCornerStep_symm_iterate_K_peakMark {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (j : Fin s) (hK : 0 < K) (hn : 0 < n j)
    (hlen : 0 < (traceLetters K (n j)).length) :
    (traceCornerStep K n M).symm^[K]
      (Quotient.mk (traceFlagMap K n M).cornerSetoid
        (tracePeakMark K n j hK hn)) =
      Quotient.mk (traceFlagMap K n M).cornerSetoid
        (traceFaceMark K n j hlen) := by
  rw [← traceCornerStep_iterate_K_faceMark K n M j hK hn hlen]
  exact Function.LeftInverse.iterate
    (traceCornerStep K n M).symm_apply_apply K _

end
end GinibreProducts.Ribbon
