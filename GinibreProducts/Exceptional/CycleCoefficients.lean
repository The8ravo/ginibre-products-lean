import GinibreProducts.Series.CycleLog
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Exact exceptional cycle coefficients

These are the finite binomial expressions in the one- and two-face
propositions.  They are defined independently of the geometric Wick gluing
count, so that arithmetic identities and the signed-map reconstruction can
be checked separately.
-/

set_option autoImplicit false

namespace GinibreProducts

noncomputable section

/-- The single-face cycle count is the convolution over the two sides of a cut. -/
def oneFaceCycleCoefficient (K n : ℕ) : ℚ :=
  (K : ℚ) / (2 * (K + 1 : ℚ)) *
    ∑ j ∈ Finset.Icc 1 (n - 1),
      (Nat.choose ((K + 1) * j) j : ℚ) *
        (Nat.choose ((K + 1) * (n - j)) (n - j) : ℚ)

@[simp] theorem oneFaceCycleCoefficient_zero (K : ℕ) :
    oneFaceCycleCoefficient K 0 = 0 := by
  simp [oneFaceCycleCoefficient]

@[simp] theorem oneFaceCycleCoefficient_one (K : ℕ) :
    oneFaceCycleCoefficient K 1 = 0 := by
  simp [oneFaceCycleCoefficient]

@[simp] theorem oneFaceCycleCoefficient_two (K : ℕ) :
    oneFaceCycleCoefficient K 2 = (K : ℚ) * (K + 1 : ℚ) / 2 := by
  simp [oneFaceCycleCoefficient, Finset.Icc_self]
  field_simp

/-- Each summand is supported on `1≤ℓ≤min(n₁,K n₂)`.
The explicit cutoff is necessary because natural subtraction saturates to zero. -/
def twoFaceCycleCoefficient (K n₁ n₂ : ℕ) : ℚ :=
  2 * ∑ ℓ ∈ Finset.Icc 1 (min n₁ (K * n₂)),
    (ℓ : ℚ) *
      (Nat.choose ((K + 1) * n₁) (n₁ - ℓ) : ℚ) *
      (Nat.choose ((K + 1) * n₂) (n₂ + ℓ) : ℚ)

@[simp] theorem twoFaceCycleCoefficient_zero_left (K n₂ : ℕ) :
    twoFaceCycleCoefficient K 0 n₂ = 0 := by
  simp [twoFaceCycleCoefficient]

@[simp] theorem twoFaceCycleCoefficient_zero_right (K n₁ : ℕ) :
    twoFaceCycleCoefficient K n₁ 0 = 0 := by
  simp [twoFaceCycleCoefficient]

@[simp] theorem twoFaceCycleCoefficient_zero_factors (n₁ n₂ : ℕ) :
    twoFaceCycleCoefficient 0 n₁ n₂ = 0 := by
  simp [twoFaceCycleCoefficient]

/-- The closed form obtained by telescoping the binomial ratio recurrence. -/
def twoFaceCycleClosedForm (K n₁ n₂ : ℕ) : ℚ :=
  2 * (K : ℚ) * (n₁ : ℚ) * (n₂ : ℚ) /
      ((K + 1 : ℚ) * ((n₁ + n₂ : ℕ) : ℚ)) *
    (Nat.choose ((K + 1) * n₁) n₁ : ℚ) *
    (Nat.choose ((K + 1) * n₂) n₂ : ℚ)

/-- For one factor, the first nonzero one-face cycle coefficient is one. -/
example : oneFaceCycleCoefficient 1 2 = 1 := by norm_num [oneFaceCycleCoefficient]

/-- The two orientations give exactly two `K=1` annular gluings at `(1,1)`. -/
example : twoFaceCycleCoefficient 1 1 1 = 2 := by norm_num [twoFaceCycleCoefficient]

/-- The corresponding `K=2` count is six. -/
example : twoFaceCycleCoefficient 2 1 1 = 6 := by norm_num [twoFaceCycleCoefficient]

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
  rw [twoFaceCycleCoefficient, twoFaceCycleClosedForm, Nat.cast_add,
    div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply (eq_div_iff (by positivity)).2
  have h := twoFaceCycle_binomial_telescope K n₁ n₂
  push_cast at h
  linear_combination 2 * h

/-- Removing the factors for the two annular marks and summing over their
split gives the single-face count with its own marking factor. -/
theorem oneFaceCycleCoefficient_eq_annularSum (K n : ℕ) (hK : 0 < K) :
    oneFaceCycleCoefficient K n =
      (n : ℚ) / 4 * ∑ j ∈ Finset.Icc 1 (n - 1),
        twoFaceCycleCoefficient K j (n - j) / ((j : ℚ) * (n - j : ℕ)) := by
  rw [oneFaceCycleCoefficient, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hp : 0 < j := (Finset.mem_Icc.mp hj).1
  have hq : 0 < n - j := by have := (Finset.mem_Icc.mp hj).2; omega
  have hadd : j + (n - j) = n := by omega
  rw [twoFaceCycleCoefficient_eq_closedForm _ _ _ hK hp hq, twoFaceCycleClosedForm, hadd]
  field_simp [Nat.cast_ne_zero.mpr hp.ne', Nat.cast_ne_zero.mpr hq.ne',
    Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
  ring

end
end GinibreProducts
