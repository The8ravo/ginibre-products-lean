import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The summable side kernel and a convolution estimate uniform in the number
of factors. These are the regular-factor part of the face convolution estimate
in the manuscript. The constant is an explicitly defined absolute real number;
no constant is chosen separately for each number of factors. -/

set_option autoImplicit false
open scoped BigOperators
open MeasureTheory intervalIntegral

namespace GinibreProducts
noncomputable section

/-- The summable kernel `(n+1)^(-3/2)` used in coefficient bounds. -/
def sideWeight (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-(3 : ℝ) / 2)

lemma sideWeight_pos (n : ℕ) : 0 < sideWeight n := by
  unfold sideWeight
  positivity

lemma sideWeight_nonneg (n : ℕ) : 0 ≤ sideWeight n := (sideWeight_pos n).le

@[simp] lemma sideWeight_zero : sideWeight 0 = 1 := by
  simp [sideWeight]

lemma summable_sideWeight : Summable sideWeight := by
  unfold sideWeight
  have h : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 : ℝ) / 2)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr h

lemma sideWeight_antitone : Antitone sideWeight := by
  intro i j hij
  unfold sideWeight
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hij 1) (by norm_num)

/-- The integrable one-side singularity used to separate the edge kernels. -/
def singularSideWeight (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-(3 : ℝ) / 4)

lemma singularSideWeight_pos (n : ℕ) : 0 < singularSideWeight n := by
  unfold singularSideWeight
  positivity

/-- The one-coordinate boundary estimate has an absolute constant. -/
theorem sum_singularSideWeight_le (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), singularSideWeight i) ≤
      4 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 4) := by
  unfold singularSideWeight
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-(3 : ℝ) / 4))
      (Set.Icc (1 : ℝ) (1 + (n : ℝ))) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos
      (lt_of_lt_of_le zero_lt_one hx.1) hxy (by norm_num)
  have hint : (∫ x in (1 : ℝ)..((n : ℝ) + 1), x ^ (-(3 : ℝ) / 4)) =
      4 * (((n : ℝ) + 1) ^ ((1 : ℝ) / 4) - 1) := by
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(3 : ℝ) / 4))]
    norm_num; ring
  have htail :
      (∑ i ∈ Finset.range n, (((i + 1 : ℕ) : ℝ) + 1) ^ (-(3 : ℝ) / 4)) ≤
        ∫ x in (1 : ℝ)..((n : ℝ) + 1), x ^ (-(3 : ℝ) / 4) := by
    simpa only [add_comm] using hanti.sum_le_integral
  rw [hint] at htail
  rw [Finset.sum_range_succ']
  norm_num only [Nat.cast_zero, zero_add, Real.one_rpow]
  linarith

/-- Splitting an edge produces one exponent `-3/4` on each of its two sides. -/
lemma sideWeight_add_le (a b : ℕ) :
    sideWeight (a + b) ≤ singularSideWeight a * singularSideWeight b := by
  have ha : 0 ≤ (a : ℝ) := Nat.cast_nonneg a
  have hb : 0 ≤ (b : ℝ) := Nat.cast_nonneg b
  have hprod : ((a : ℝ) + 1) * ((b : ℝ) + 1) ≤
      ((a : ℝ) + (b : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg (a : ℝ), sq_nonneg (b : ℝ)]
  have hp := Real.rpow_le_rpow_of_nonpos
    (by positivity : 0 < ((a : ℝ) + 1) * ((b : ℝ) + 1)) hprod
    (by norm_num : -(3 : ℝ) / 4 ≤ 0)
  rw [Real.mul_rpow (by positivity) (by positivity)] at hp
  have hexp :
      (((a : ℝ) + (b : ℝ) + 1) ^ 2) ^ (-(3 : ℝ) / 4) =
        ((a : ℝ) + (b : ℝ) + 1) ^ (-(3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hexp] at hp
  simpa only [sideWeight, singularSideWeight, Nat.cast_add] using hp

/-- A single absolute constant, shared by all convolution lengths. -/
def sideConvolutionConstant : ℝ := 8 * ∑' n : ℕ, sideWeight n

lemma sum_sideWeight_le_tsum (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), sideWeight i) ≤ ∑' i : ℕ, sideWeight i :=
  summable_sideWeight.sum_le_tsum _ (fun i _ => sideWeight_nonneg i)

lemma sum_sideWeight_le_three (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), sideWeight i) ≤ 3 := by
  unfold sideWeight
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-(3 : ℝ) / 2))
      (Set.Icc (1 : ℝ) (1 + (n : ℝ))) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos
      (lt_of_lt_of_le zero_lt_one hx.1) hxy (by norm_num)
  have hbase : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz : (0 : ℝ) ∉ Set.uIcc 1 ((n : ℝ) + 1) := by
    rw [Set.uIcc_of_le hbase]
    simp
  have hint : (∫ x in (1 : ℝ)..((n : ℝ) + 1), x ^ (-(3 : ℝ) / 2)) =
      2 * (1 - ((n : ℝ) + 1) ^ (-(1 : ℝ) / 2)) := by
    rw [integral_rpow (Or.inr ⟨by norm_num, hz⟩)]
    norm_num; ring
  have htail :
      (∑ i ∈ Finset.range n, (((i + 1 : ℕ) : ℝ) + 1) ^ (-(3 : ℝ) / 2)) ≤
        ∫ x in (1 : ℝ)..((n : ℝ) + 1), x ^ (-(3 : ℝ) / 2) := by
    simpa only [add_comm] using hanti.sum_le_integral
  rw [hint] at htail
  rw [Finset.sum_range_succ']
  norm_num only [Nat.cast_zero, zero_add, Real.one_rpow]
  have hp : 0 ≤ ((n : ℝ) + 1) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  linarith

lemma sideWeight_tsum_le_three : (∑' n : ℕ, sideWeight n) ≤ 3 := by
  apply summable_sideWeight.tsum_le_of_sum_range_le
  intro n
  cases n with
  | zero => simp
  | succ n => exact sum_sideWeight_le_three n

/-- In particular the shared convolution constant is bounded by `24`. -/
lemma sideConvolutionConstant_le_twenty_four : sideConvolutionConstant ≤ 24 := by
  unfold sideConvolutionConstant
  linarith [sideWeight_tsum_le_three]

/-- At least half the total length gives the required decay, with a factor four. -/
lemma sideWeight_le_four_mul {i n : ℕ} (h : n + 1 ≤ 2 * (i + 1)) :
    sideWeight i ≤ 4 * sideWeight n := by
  have hreal : (n : ℝ) + 1 ≤ 2 * ((i : ℝ) + 1) := by exact_mod_cast h
  have hpow := Real.rpow_le_rpow_of_nonpos
    (by positivity : 0 < (n : ℝ) + 1) hreal (by norm_num : -(3 : ℝ) / 2 ≤ 0)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow
  have htwo : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_two]
    norm_num
  have hquarter : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(3 : ℝ) / 2) := by
    rw [← htwo]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right hquarter (sideWeight_nonneg i)
  change (2 : ℝ) ^ (-(3 : ℝ) / 2) * sideWeight i ≤ sideWeight n at hpow
  nlinarith

lemma sideWeight_mul_le (n i : ℕ) (hi : i ≤ n) :
    sideWeight i * sideWeight (n - i) ≤
      4 * sideWeight n * (sideWeight i + sideWeight (n - i)) := by
  have hwi := sideWeight_nonneg i
  have hwj := sideWeight_nonneg (n - i)
  have hwn := sideWeight_nonneg n
  by_cases h : n + 1 ≤ 2 * (i + 1)
  · have hb := sideWeight_le_four_mul h
    have hm := mul_le_mul_of_nonneg_right hb hwj
    nlinarith [mul_nonneg hwn hwi]
  · have hj : n + 1 ≤ 2 * (n - i + 1) := by omega
    have hb := sideWeight_le_four_mul hj
    have hm := mul_le_mul_of_nonneg_left hb hwi
    nlinarith [mul_nonneg hwn hwj]

/-- The two-factor estimate has an absolute constant, independent of `n`. -/
theorem sideWeight_convolution_le (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), sideWeight i * sideWeight (n - i)) ≤
      sideConvolutionConstant * sideWeight n := by
  have hreflect :
      (∑ i ∈ Finset.range (n + 1), sideWeight (n - i)) =
        ∑ i ∈ Finset.range (n + 1), sideWeight i := by
    simpa using Finset.sum_range_reflect sideWeight (n + 1)
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1),
        4 * sideWeight n * (sideWeight i + sideWeight (n - i)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact sideWeight_mul_le n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ = 8 * sideWeight n * (∑ i ∈ Finset.range (n + 1), sideWeight i) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hreflect]
      ring
    _ ≤ 8 * sideWeight n * (∑' i : ℕ, sideWeight i) := by
      exact mul_le_mul_of_nonneg_left (sum_sideWeight_le_tsum n)
        (mul_nonneg (by norm_num) (sideWeight_nonneg n))
    _ = sideConvolutionConstant * sideWeight n := by
      unfold sideConvolutionConstant
      ring

theorem sideWeight_convolution_le_twenty_four (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), sideWeight i * sideWeight (n - i)) ≤
      24 * sideWeight n :=
  (sideWeight_convolution_le n).trans
    (mul_le_mul_of_nonneg_right sideConvolutionConstant_le_twenty_four (sideWeight_nonneg n))

end
end GinibreProducts
