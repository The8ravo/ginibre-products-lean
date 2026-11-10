import GinibreProducts.Exceptional.CycleCoefficients
import Mathlib.Algebra.BigOperators.Intervals
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The finite two-face cycle binomial telescope

Taking the complementary index of the first binomial coefficient makes both
indices increase together. Their product vanishes beyond the common support.
-/

set_option autoImplicit false

namespace GinibreProducts

noncomputable section

private theorem choose_succ_factor (a r i : ℕ) (hi : i ≤ r) :
    (↑(a + (i + 1)) : ℚ) * ↑((a + r).choose (a + (i + 1))) =
      ((r : ℚ) - i) * ↑((a + r).choose (a + i)) := by
  have h := congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_succ_right_eq (a + r) (a + i))
  simpa only [Nat.cast_mul, Nat.add_sub_add_left, Nat.cast_sub hi, Nat.add_assoc,
    mul_comm] using h

/-- The exact finite sum in the two-face cycle proposition. -/
theorem twoFaceCycle_binomial_telescope (K n₁ n₂ : ℕ) :
    (((K + 1) * (n₁ + n₂) : ℕ) : ℚ) *
      (∑ ℓ ∈ Finset.Icc 1 (min n₁ (K * n₂)),
        (ℓ : ℚ) *
          (Nat.choose ((K + 1) * n₁) (n₁ - ℓ) : ℚ) *
          (Nat.choose ((K + 1) * n₂) (n₂ + ℓ) : ℚ)) =
      (K : ℚ) * (n₁ : ℚ) * (n₂ : ℚ) *
        (Nat.choose ((K + 1) * n₁) n₁ : ℚ) *
        (Nat.choose ((K + 1) * n₂) n₂ : ℚ) := by
  let L := min n₁ (K * n₂)
  let d : ℚ := ↑((K + 1) * (n₁ + n₂) : ℕ)
  let p (i : ℕ) : ℚ :=
    ↑(((K + 1) * n₁).choose (K * n₁ + i)) * ↑(((K + 1) * n₂).choose (n₂ + i))
  let flux (i : ℕ) : ℚ := (↑(K * n₁ + i) : ℚ) * ↑(n₂ + i) * p i
  have h₁ : (K + 1) * n₁ = K * n₁ + n₁ := by rw [Nat.add_mul, one_mul]
  have h₂ : (K + 1) * n₂ = n₂ + K * n₂ := by rw [Nat.add_mul, one_mul, add_comm]
  have hchoose (i : ℕ) (hi : i ≤ n₁) :
      ((K + 1) * n₁).choose (K * n₁ + i) = ((K + 1) * n₁).choose (n₁ - i) :=
    Nat.choose_symm_of_eq_add (by rw [h₁]; omega)
  have hstep (i : ℕ) (hi : i ≤ L) : d * ((i : ℚ) * p i) = flux i - flux (i + 1) := by
    have hi₁ : i ≤ n₁ := hi.trans (min_le_left _ _)
    have hi₂ : i ≤ K * n₂ := hi.trans (min_le_right _ _)
    have hnext : flux (i + 1) = ((n₁ : ℚ) - i) * ((↑(K * n₂) : ℚ) - i) * p i := by
      dsimp only [flux, p]
      rw [h₁, h₂]
      calc
        _ = ((↑(K * n₁ + (i + 1)) : ℚ) * ↑((K * n₁ + n₁).choose (K * n₁ + (i + 1)))) *
            ((↑(n₂ + (i + 1)) : ℚ) * ↑((n₂ + K * n₂).choose (n₂ + (i + 1)))) := by ring
        _ = _ := by rw [choose_succ_factor _ _ _ hi₁, choose_succ_factor _ _ _ hi₂]; ring
    rw [hnext]
    dsimp only [d, flux]
    push_cast
    ring
  have hlast : flux (L + 1) = 0 := by
    dsimp only [flux, p, L]
    rcases le_total n₁ (K * n₂) with h | h
    · rw [min_eq_left h, Nat.choose_eq_zero_of_lt (by rw [h₁]; omega :
        (K + 1) * n₁ < K * n₁ + (n₁ + 1))]
      simp
    · rw [min_eq_right h, Nat.choose_eq_zero_of_lt (by rw [h₂]; omega :
        (K + 1) * n₂ < n₂ + (K * n₂ + 1))]
      simp
  have htel : d * (∑ i ∈ Finset.range (L + 1), (i : ℚ) * p i) = flux 0 := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ i ∈ Finset.range (L + 1), (flux i - flux (i + 1)) :=
        Finset.sum_congr rfl fun i hi => hstep i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ = _ := by rw [Finset.sum_range_sub', hlast, sub_zero]
  have hrange : Finset.range (L + 1) = insert 0 (Finset.Icc 1 L) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hsum : (∑ i ∈ Finset.range (L + 1), (i : ℚ) * p i) =
      ∑ i ∈ Finset.Icc 1 L,
        (i : ℚ) * ↑(((K + 1) * n₁).choose (n₁ - i)) * ↑(((K + 1) * n₂).choose (n₂ + i)) := by
    rw [hrange, Finset.sum_insert (by simp : 0 ∉ Finset.Icc 1 L)]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only [p]
    rw [hchoose i ((Finset.mem_Icc.mp hi).2.trans (min_le_left _ _)), mul_assoc]
  have hfirst : flux 0 = (K : ℚ) * (n₁ : ℚ) * (n₂ : ℚ) *
      (Nat.choose ((K + 1) * n₁) n₁ : ℚ) * (Nat.choose ((K + 1) * n₂) n₂ : ℚ) := by
    have hzero := hchoose 0 (Nat.zero_le n₁)
    simp only [Nat.add_zero, Nat.sub_zero] at hzero
    simp only [flux, p, Nat.add_zero, Nat.cast_mul, hzero]
    ring
  rw [hsum, hfirst] at htel
  exact htel

/-- The closed form in the manuscript for the exceptional two-face cycle. -/
theorem twoFaceCycleCoefficient_eq_closedForm (K n₁ n₂ : ℕ)
    (hK : 0 < K) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    twoFaceCycleCoefficient K n₁ n₂ =
      twoFaceCycleClosedForm K n₁ n₂ := by
  let d : ℚ := (K + 1 : ℚ) * ((n₁ + n₂ : ℕ) : ℚ)
  let s : ℚ := ∑ ℓ ∈ Finset.Icc 1 (min n₁ (K * n₂)),
    (ℓ : ℚ) *
      (Nat.choose ((K + 1) * n₁) (n₁ - ℓ) : ℚ) *
      (Nat.choose ((K + 1) * n₂) (n₂ + ℓ) : ℚ)
  let a : ℚ := (K : ℚ) * (n₁ : ℚ) * (n₂ : ℚ) *
    (Nat.choose ((K + 1) * n₁) n₁ : ℚ) *
    (Nat.choose ((K + 1) * n₂) n₂ : ℚ)
  have hd : d ≠ 0 := by dsimp [d]; positivity
  have htel : d * s = a := by
    simpa only [d, s, a, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
      twoFaceCycle_binomial_telescope K n₁ n₂
  have hs : s = a / d := by
    apply (eq_div_iff hd).2
    simpa only [mul_comm] using htel
  change 2 * s = 2 * (K : ℚ) * (n₁ : ℚ) * (n₂ : ℚ) /
      d * (Nat.choose ((K + 1) * n₁) n₁ : ℚ) *
        (Nat.choose ((K + 1) * n₂) n₂ : ℚ)
  rw [hs]
  dsimp [a]
  ring

end

end GinibreProducts
