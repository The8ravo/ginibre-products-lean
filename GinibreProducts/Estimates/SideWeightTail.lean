import GinibreProducts.Estimates.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Explicit tails of the summable side kernel. -/

set_option autoImplicit false
open scoped BigOperators
open MeasureTheory intervalIntegral

namespace GinibreProducts
noncomputable section

/-- Every finite segment beyond `M` satisfies the integral-test tail bound. -/
theorem sideWeight_shift_sum_range_le (M n : ℕ) :
    (∑ i ∈ Finset.range n, sideWeight (M + 1 + i)) ≤
      2 * ((M : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-(3 : ℝ) / 2))
      (Set.Icc ((M : ℝ) + 1) ((M : ℝ) + 1 + (n : ℝ))) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos
      (lt_of_lt_of_le (by positivity : 0 < (M : ℝ) + 1) hx.1)
      hxy (by norm_num)
  have hbase : (M : ℝ) + 1 ≤ (M : ℝ) + 1 + (n : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz : (0 : ℝ) ∉
      Set.uIcc ((M : ℝ) + 1) ((M : ℝ) + 1 + (n : ℝ)) := by
    rw [Set.uIcc_of_le hbase]
    simp only [Set.mem_Icc, not_and]
    intro h
    linarith [Nat.cast_nonneg (α := ℝ) M]
  have hint :
      (∫ x in ((M : ℝ) + 1)..((M : ℝ) + 1 + (n : ℝ)),
        x ^ (-(3 : ℝ) / 2)) =
      2 * (((M : ℝ) + 1) ^ (-(1 : ℝ) / 2) -
        ((M : ℝ) + 1 + (n : ℝ)) ^ (-(1 : ℝ) / 2)) := by
    rw [integral_rpow (Or.inr ⟨by norm_num, hz⟩)]
    norm_num
    ring
  have hsum :
      (∑ i ∈ Finset.range n, sideWeight (M + 1 + i)) ≤
      ∫ x in ((M : ℝ) + 1)..((M : ℝ) + 1 + (n : ℝ)),
        x ^ (-(3 : ℝ) / 2) := by
    simpa only [sideWeight, Nat.cast_add, Nat.cast_one, add_assoc] using
      hanti.sum_le_integral
  rw [hint] at hsum
  have hp : 0 ≤ ((M : ℝ) + 1 + (n : ℝ)) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_nonneg (by positivity) _
  linarith

/-- The exact side kernel has a tail bounded by `2 / sqrt (M + 1)`. -/
theorem sideWeight_shift_tsum_le (M : ℕ) :
    (∑' n : ℕ, sideWeight (M + 1 + n)) ≤
      2 * ((M : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
  have hsum : Summable (fun n : ℕ => sideWeight (M + 1 + n)) := by
    simpa only [add_comm] using
      (summable_nat_add_iff (M + 1)).mpr summable_sideWeight
  exact hsum.tsum_le_of_sum_range_le (sideWeight_shift_sum_range_le M)

/-- Cutting off the first `M + 1` terms is equivalent to shifting the index. -/
theorem sideWeight_tail_eq_shift_tsum (M : ℕ) :
    (∑' n : ℕ, if M < n then sideWeight n else 0) =
      ∑' n : ℕ, sideWeight (M + 1 + n) := by
  let f : ℕ → ℝ := fun n => if M < n then sideWeight n else 0
  have hf : Summable f := Summable.of_nonneg_of_le
    (fun n => by dsimp [f]; split <;> simp [sideWeight_nonneg])
    (fun n => by dsimp [f]; split <;> simp [sideWeight_nonneg])
    summable_sideWeight
  have hzero : (∑ n ∈ Finset.range (M + 1), f n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have h : ¬ M < n := by have := Finset.mem_range.mp hn; omega
    simp only [f, if_neg h]
  have hshift : (fun n => f (n + (M + 1))) =
      (fun n => sideWeight (M + 1 + n)) := by
    funext n
    have h : M < M + 1 + n := by omega
    simp only [f, if_pos h, Nat.add_comm n (M + 1)]
  have h := hf.sum_add_tsum_nat_add (M + 1)
  rw [hzero, zero_add, hshift] at h
  exact h.symm

/-- The side-kernel tail, expressed by an indicator, decays like `M^(-1/2)`. -/
theorem sideWeight_tail_le (M : ℕ) :
    (∑' n : ℕ, if M < n then sideWeight n else 0) ≤
      2 * ((M : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
  rw [sideWeight_tail_eq_shift_tsum]
  exact sideWeight_shift_tsum_le M

end
end GinibreProducts

