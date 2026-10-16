import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the moderate-defect edge range

Once a reduced graph has defect `h > 0`, the number of edges lies between
`h+1` and `3h`.  This module bounds the finite sum of the elementary
counting majorants uniformly over that whole range.  It does not assume a
graph-count estimate; callers supply the estimate for each edge count.
-/

set_option autoImplicit false

open scoped BigOperators

namespace GinibreProducts.Tails
noncomputable section

/-- There are at most `3h` possible edge counts in the moderate range. -/
theorem card_moderate_edge_range_le (h : ℕ) (hh : 0 < h) :
    (Finset.Icc (h + 1) (3 * h)).card ≤ 3 * h := by
  rw [Nat.card_Icc]
  omega

/-- A direct finite-sum bound before absorbing fixed factors into the
constant raised to the defect. -/
theorem moderate_edge_sum_le_coarse (C : ℝ) (h s : ℕ)
    (hC : 1 ≤ C) (hh : 0 < h) :
    (∑ E ∈ Finset.Icc (h + 1) (3 * h),
      C ^ E * (E : ℝ) ^ (h + s)) ≤
      (3 * h : ℕ) * C ^ (3 * h) * ((3 * h : ℕ) : ℝ) ^ (h + s) := by
  let range := Finset.Icc (h + 1) (3 * h)
  let M : ℝ := C ^ (3 * h) * ((3 * h : ℕ) : ℝ) ^ (h + s)
  have hterm : ∀ E ∈ range, C ^ E * (E : ℝ) ^ (h + s) ≤ M := by
    intro E hE
    have hEupper : E ≤ 3 * h := (Finset.mem_Icc.mp hE).2
    have hCpow : C ^ E ≤ C ^ (3 * h) :=
      pow_le_pow_right₀ hC hEupper
    have hEpow : (E : ℝ) ^ (h + s) ≤ ((3 * h : ℕ) : ℝ) ^ (h + s) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hEupper) _
    calc
      C ^ E * (E : ℝ) ^ (h + s) ≤
          C ^ (3 * h) * (E : ℝ) ^ (h + s) :=
        mul_le_mul_of_nonneg_right hCpow (by positivity)
      _ ≤ M := mul_le_mul_of_nonneg_left hEpow (by positivity)
  have hsum :
      (∑ E ∈ range, C ^ E * (E : ℝ) ^ (h + s)) ≤
        (range.card : ℝ) * M := by
    simpa only [nsmul_eq_mul] using
      (Finset.sum_le_card_nsmul range
        (fun E => C ^ E * (E : ℝ) ^ (h + s)) M hterm)
  have hcardNat : range.card ≤ 3 * h := by
    simpa only [range] using card_moderate_edge_range_le h hh
  have hcard : (range.card : ℝ) ≤ (3 * h : ℕ) := by
    exact_mod_cast hcardNat
  calc
    (∑ E ∈ range, C ^ E * (E : ℝ) ^ (h + s)) ≤
        (range.card : ℝ) * M := hsum
    _ ≤ (3 * h : ℕ) * M :=
      mul_le_mul_of_nonneg_right hcard (by dsimp [M]; positivity)
    _ = (3 * h : ℕ) * C ^ (3 * h) *
          ((3 * h : ℕ) : ℝ) ^ (h + s) := by dsimp [M]; ring

/-- The edge-count sum has the same defect power as the maximum term, up to
one extra factor `h` and a larger constant raised to `h`. -/
theorem moderate_edge_sum_le_constant_pow (C : ℝ) (h s : ℕ)
    (hC : 1 ≤ C) (hh : 0 < h) :
    (∑ E ∈ Finset.Icc (h + 1) (3 * h),
      C ^ E * (E : ℝ) ^ (h + s)) ≤
      (C ^ 3 * (3 : ℝ) ^ (s + 2)) ^ h *
        (h : ℝ) ^ (h + s + 1) := by
  have hH : 0 ≤ (h : ℝ) := Nat.cast_nonneg _
  have hCnonneg : 0 ≤ C := le_trans (by norm_num) hC
  have hexp : h + s + 1 ≤ (s + 2) * h := by
    have hmul : s + 1 ≤ (s + 1) * h := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (s + 1) hh
    calc
      h + s + 1 = h + (s + 1) := by omega
      _ ≤ h + (s + 1) * h := Nat.add_le_add_left hmul h
      _ = (s + 2) * h := by ring
  have hthree : (3 : ℝ) ^ (h + s + 1) ≤
      (3 : ℝ) ^ ((s + 2) * h) :=
    pow_le_pow_right₀ (by norm_num) hexp
  have hcoefficient :
      C ^ (3 * h) * (3 : ℝ) ^ (h + s + 1) ≤
        (C ^ 3 * (3 : ℝ) ^ (s + 2)) ^ h := by
    calc
      C ^ (3 * h) * (3 : ℝ) ^ (h + s + 1) ≤
          C ^ (3 * h) * (3 : ℝ) ^ ((s + 2) * h) :=
        mul_le_mul_of_nonneg_left hthree (pow_nonneg hCnonneg _)
      _ = (C ^ 3 * (3 : ℝ) ^ (s + 2)) ^ h := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
  have hcoarse := moderate_edge_sum_le_coarse C h s hC hh
  calc
    (∑ E ∈ Finset.Icc (h + 1) (3 * h),
      C ^ E * (E : ℝ) ^ (h + s)) ≤
        (3 * h : ℕ) * C ^ (3 * h) *
          ((3 * h : ℕ) : ℝ) ^ (h + s) := hcoarse
    _ = (C ^ (3 * h) * (3 : ℝ) ^ (h + s + 1)) *
          (h : ℝ) ^ (h + s + 1) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, mul_pow, pow_succ]
      ring
    _ ≤ (C ^ 3 * (3 : ℝ) ^ (s + 2)) ^ h *
          (h : ℝ) ^ (h + s + 1) :=
      mul_le_mul_of_nonneg_right hcoefficient (pow_nonneg hH _)

end
end GinibreProducts.Tails
