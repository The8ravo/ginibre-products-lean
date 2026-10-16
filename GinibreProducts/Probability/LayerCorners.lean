import GinibreProducts.Probability.LayerMatchings
import GinibreProducts.Probability.TraceSlotLayers

/-! # Explicit corners in matrix-layer coordinates -/
set_option autoImplicit false

namespace GinibreProducts.Probability.LayerMatchings
noncomputable section
open TraceExpansion

theorem extendedTraceCorners_ext {s : ℕ} {K : ℕ} {n : Fin s → ℕ}
    {u v : ExtendedTraceCorners K n} (hface : u.1 = v.1)
    (hval : u.2.val = v.2.val) : u = v := by
  rcases u with ⟨j, r⟩
  rcases v with ⟨k, t⟩
  change j = k at hface
  cases hface
  exact congrArg (Sigma.mk j) (Fin.ext hval)

/-- The color-level corner of a signed Gram-factor occurrence. -/
def layerCorner {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (x : Fin (K + 1) × (TraceFactors n × Bool)) : ExtendedTraceCorners K n :=
  ⟨x.2.1.1, ⟨2 * K * x.2.1.2.val + (if x.2.2 then 2 * K - x.1.val else x.1.val), by
    have ha : x.1.val ≤ K := Nat.le_of_lt_succ x.1.isLt
    have hoff : (if x.2.2 then 2 * K - x.1.val else x.1.val) ≤ 2 * K := by
      split <;> omega
    have hmul : 2 * K * x.2.1.2.val + 2 * K ≤ 2 * K * n x.2.1.1 := by
      calc
        _ = 2 * K * (x.2.1.2.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt x.2.1.2.isLt)
    rw [length_traceLetters]
    omega⟩⟩

@[simp] theorem layerCorner_face {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (a : Fin (K + 1)) (t : TraceFactors n) (b : Bool) :
    (layerCorner K n (a, (t, b))).1 = t.1 := rfl

@[simp] theorem layerCorner_val {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (a : Fin (K + 1)) (t : TraceFactors n) (b : Bool) :
    (layerCorner K n (a, (t, b))).2.val =
      2 * K * t.2.val + (if b then 2 * K - a.val else a.val) := rfl

/-- A raw matrix row is the corner at its lower color level, independently
of whether the letter is transposed in the polygon word. -/
theorem rowCorner_traceSlotLayersEquiv_symm {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (a : Fin K) (j : Fin s) (q : Fin (n j)) (b : Bool) :
    rowCorner K n ((traceSlotLayersEquiv K n).symm (a, (⟨j, q⟩, b))) =
      layerCorner K n (a.castSucc, (⟨j, q⟩, b)) := by
  unfold rowCorner
  rw [slotLetter_traceSlotLayersEquiv_symm]
  cases b
  · simp only [Bool.false_eq_true, if_false]
    refine extendedTraceCorners_ext rfl ?_
    simp only [Bool.false_eq_true, if_false, beforeCorner, Fin.val_castSucc,
      traceSlotLayersEquiv_symm_val, layerCorner_val]
  · simp only [if_true]
    refine extendedTraceCorners_ext rfl ?_
    simp only [if_true, afterCorner, Fin.val_succ,
      traceSlotLayersEquiv_symm_val, layerCorner_val, Fin.val_castSucc]
    have ha := a.isLt
    omega

/-- A raw matrix column is the corner one color level above its row. -/
theorem colCorner_traceSlotLayersEquiv_symm {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (a : Fin K) (j : Fin s) (q : Fin (n j)) (b : Bool) :
    colCorner K n ((traceSlotLayersEquiv K n).symm (a, (⟨j, q⟩, b))) =
      layerCorner K n (a.succ, (⟨j, q⟩, b)) := by
  unfold colCorner
  rw [slotLetter_traceSlotLayersEquiv_symm]
  cases b
  · simp only [Bool.false_eq_true, if_false]
    refine extendedTraceCorners_ext rfl ?_
    simp only [Bool.false_eq_true, if_false, afterCorner, Fin.val_succ,
      traceSlotLayersEquiv_symm_val, layerCorner_val]
    omega
  · simp only [if_true]
    refine extendedTraceCorners_ext rfl ?_
    simp only [if_true, beforeCorner, Fin.val_castSucc,
      traceSlotLayersEquiv_symm_val, layerCorner_val, Fin.val_succ]
    have ha := a.isLt
    omega

theorem rowCorner_traceSlotLayersEquiv_symm_general {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (a : Fin K) (h : TraceFactors n × Bool) :
    rowCorner K n ((traceSlotLayersEquiv K n).symm (a, h)) =
      layerCorner K n (a.castSucc, h) := by
  rcases h with ⟨⟨j, q⟩, b⟩
  exact rowCorner_traceSlotLayersEquiv_symm K n a j q b

theorem colCorner_traceSlotLayersEquiv_symm_general {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (a : Fin K) (h : TraceFactors n × Bool) :
    colCorner K n ((traceSlotLayersEquiv K n).symm (a, h)) =
      layerCorner K n (a.succ, h) := by
  rcases h with ⟨⟨j, q⟩, b⟩
  exact colCorner_traceSlotLayersEquiv_symm K n a j q b

/-- The two signs at the upper turn are the same polygon corner. -/
theorem layerCorner_upper_turn {s : ℕ} (K : ℕ) (n : Fin s → ℕ) (t : TraceFactors n) :
    layerCorner K n (Fin.last K, (t, false)) =
      layerCorner K n (Fin.last K, (t, true)) := by
  refine extendedTraceCorners_ext rfl ?_
  simp only [layerCorner_val, Fin.val_last, Bool.false_eq_true, if_false, if_true]
  omega

/-- A version of the cyclic successor formula that also states its bound
using the original variable length. -/
theorem finRotate_val_general {m : ℕ} (q : Fin m) :
    (finRotate m q).val = if q.val + 1 = m then 0 else q.val + 1 := by
  cases m with
  | zero => exact q.elim0
  | succ m =>
      rw [coe_finRotate]
      by_cases hq : q = Fin.last m
      · simp [hq]
      · have hval : q.val ≠ m := by
          intro h
          exact hq (Fin.ext h)
        simp [hq, hval]

theorem layerCorner_initial {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (j : Fin s) (hn : 0 < n j) :
    layerCorner K n (0, (⟨j, ⟨0, hn⟩⟩, false)) = startCorner K n j := by
  refine extendedTraceCorners_ext rfl ?_
  simp [layerCorner, startCorner]

theorem layerCorner_final_of_last {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (j : Fin s) (q : Fin (n j)) (hlast : q.val + 1 = n j) :
    layerCorner K n (0, (⟨j, q⟩, true)) = finalCorner K n j := by
  refine extendedTraceCorners_ext rfl ?_
  simp only [layerCorner_val, Fin.val_zero, Nat.sub_zero, if_true,
    finalCorner, Fin.val_last, length_traceLetters]
  calc
    _ = 2 * K * (q.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ = _ := by rw [hlast]

/-- Every original polygon corner has a signed-factor representative. -/
theorem layerCorner_surjective {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (hn : ∀ j, 0 < n j) : Function.Surjective (layerCorner K n) := by
  rintro ⟨j, r⟩
  by_cases hr : r.val < (traceLetters K (n j)).length
  · let t : MixedTraceSlots K n := toLex ⟨j, ⟨r.val, hr⟩⟩
    rcases hz : traceSlotLayersEquiv K n t with ⟨a, ⟨u, b⟩⟩
    have ht : (traceSlotLayersEquiv K n).symm (a, (u, b)) = t := by
      rw [← hz, Equiv.symm_apply_apply]
    rcases u with ⟨j', q⟩
    cases b
    · refine ⟨(a.castSucc, (⟨j', q⟩, false)), ?_⟩
      rw [← rowCorner_traceSlotLayersEquiv_symm, ht]
      have hletter : slotLetter K n t = (a, false) := by
        rw [← ht, slotLetter_traceSlotLayersEquiv_symm]
      simp only [rowCorner, hletter]
      refine extendedTraceCorners_ext rfl ?_
      rfl
    · refine ⟨(a.succ, (⟨j', q⟩, true)), ?_⟩
      rw [← colCorner_traceSlotLayersEquiv_symm, ht]
      have hletter : slotLetter K n t = (a, true) := by
        rw [← ht, slotLetter_traceSlotLayersEquiv_symm]
      simp only [colCorner, hletter, if_true]
      refine extendedTraceCorners_ext rfl ?_
      rfl
  · let q : Fin (n j) := ⟨n j - 1, Nat.sub_lt (hn j) (by omega)⟩
    have hnj := hn j
    refine ⟨(0, (⟨j, q⟩, true)), ?_⟩
    rw [layerCorner_final_of_last K n j q (by dsimp [q]; omega)]
    refine extendedTraceCorners_ext rfl ?_
    simp only [finalCorner, Fin.val_last]
    have hrBound := r.isLt
    omega

/-- At the bottom turn, continuation to the next Gram factor either is
literal corner equality or uses the original trace-closing generator. -/
theorem layerCorner_lower_turn {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : PerfectMatching (MixedTraceSlots K n)) (t : TraceFactors n) :
    (WickQuotient.traceEndpointSetoid K n M).r
      (layerCorner K n (0, (t, true)))
      (layerCorner K n (0, (factorNext n t, false))) := by
  rcases t with ⟨j, q⟩
  by_cases hlast : q.val + 1 = n j
  · have hleft := layerCorner_final_of_last K n j q hlast
    have hright : layerCorner K n (0, (factorNext n ⟨j, q⟩, false)) =
        startCorner K n j := by
      refine extendedTraceCorners_ext rfl ?_
      change 2 * K * (finRotate (n j) q).val + 0 = 0
      rw [finRotate_val_general, if_pos hlast]
      simp
    rw [hleft, hright]
    exact Relation.EqvGen.rel _ _ (Or.inl ⟨j, rfl, rfl⟩)
  · have heq : layerCorner K n (0, (⟨j, q⟩, true)) =
        layerCorner K n (0, (factorNext n ⟨j, q⟩, false)) := by
      refine extendedTraceCorners_ext rfl ?_
      change 2 * K * q.val + 2 * K = 2 * K * (finRotate (n j) q).val
      rw [finRotate_val_general, if_neg hlast, Nat.mul_add, Nat.mul_one]
    rw [heq]

end
end GinibreProducts.Probability.LayerMatchings
