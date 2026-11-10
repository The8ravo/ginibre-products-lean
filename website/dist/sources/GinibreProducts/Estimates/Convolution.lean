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

/-- The integrable one-side singularity used to separate the edge kernels. -/
def singularSideWeight (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-(3 : ℝ) / 4)

lemma singularSideWeight_pos (n : ℕ) : 0 < singularSideWeight n := by
  unfold singularSideWeight
  positivity

private theorem sum_rpow_succ_shift_le (n : ℕ) {a p : ℝ}
    (ha : 0 < a) (hp : p ≤ 0) (hp1 : p ≠ -1) :
    (∑ i ∈ Finset.range n, (a + ((i + 1 : ℕ) : ℝ)) ^ p) ≤
      ((a + (n : ℝ)) ^ (p + 1) - a ^ (p + 1)) / (p + 1) := by
  have hanti : AntitoneOn (fun x : ℝ => x ^ p) (Set.Icc a (a + (n : ℝ))) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (ha.trans_le hx.1) hxy hp
  have hz : (0 : ℝ) ∉ Set.uIcc a (a + (n : ℝ)) := by
    rw [Set.uIcc_of_le (le_add_of_nonneg_right (Nat.cast_nonneg n))]
    exact fun h => ha.not_ge h.1
  rw [← integral_rpow (Or.inr ⟨hp1, hz⟩)]
  exact hanti.sum_le_integral

private theorem sum_shifted_rpow_le (n : ℕ) {p : ℝ} (hp : p ≤ 0) (hp1 : p ≠ -1) :
    (∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1) ^ p) ≤
      1 + (((n : ℝ) + 1) ^ (p + 1) - 1) / (p + 1) := by
  have htail :
      (∑ i ∈ Finset.range n, (((i + 1 : ℕ) : ℝ) + 1) ^ p) ≤
        (((n : ℝ) + 1) ^ (p + 1) - 1) / (p + 1) := by
    simpa only [Real.one_rpow, add_comm] using sum_rpow_succ_shift_le n one_pos hp hp1
  rw [Finset.sum_range_succ']
  norm_num only [Nat.cast_zero, zero_add, Real.one_rpow]
  linarith

/-- The one-coordinate boundary estimate has an absolute constant. -/
theorem sum_singularSideWeight_le (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), singularSideWeight i) ≤
      4 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 4) := by
  have h := sum_shifted_rpow_le n (p := -(3 : ℝ) / 4) (by norm_num) (by norm_num)
  norm_num at h
  unfold singularSideWeight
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
  have h := sum_shifted_rpow_le n (p := -(3 : ℝ) / 2) (by norm_num) (by norm_num)
  norm_num at h
  unfold sideWeight
  have hp : 0 ≤ ((n : ℝ) + 1) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  linarith

lemma sideWeight_tsum_le_three : (∑' n : ℕ, sideWeight n) ≤ 3 := by
  apply summable_sideWeight.tsum_le_of_sum_range_le
  intro n
  cases n with
  | zero => simp
  | succ n => exact sum_sideWeight_le_three n

/-- Every finite segment beyond M satisfies the integral-test tail bound. -/
theorem sideWeight_shift_sum_range_le (M n : ℕ) :
    (∑ i ∈ Finset.range n, sideWeight (M + 1 + i)) ≤
      2 * ((M : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
  have h :
      (∑ i ∈ Finset.range n, sideWeight (M + 1 + i)) ≤
        (((M : ℝ) + 1 + (n : ℝ)) ^ (-(3 : ℝ) / 2 + 1) -
          ((M : ℝ) + 1) ^ (-(3 : ℝ) / 2 + 1)) / (-(3 : ℝ) / 2 + 1) := by
    simpa only [sideWeight, Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm]
      using sum_rpow_succ_shift_le n (a := (M : ℝ) + 1) (p := -(3 : ℝ) / 2)
        (by positivity) (by norm_num) (by norm_num)
  norm_num at h
  linarith [Real.rpow_nonneg (by positivity : 0 ≤ (M : ℝ) + 1 + n) (-(1 : ℝ) / 2)]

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

/-- In particular the shared convolution constant is bounded by `24`. -/
lemma sideConvolutionConstant_le_twenty_four : sideConvolutionConstant ≤ 24 := by
  unfold sideConvolutionConstant
  linarith [sideWeight_tsum_le_three]

/-- A lower bound for a coordinate gives an upper bound for its decay weight. -/
theorem Estimates.rpow_le_scaled_of_mul_bound {q n : ℕ} {K p : ℝ}
    (hK : 0 < K) (hp : p ≤ 0) (h : (n : ℝ) + 1 ≤ K * ((q : ℝ) + 1)) :
    ((q : ℝ) + 1) ^ p ≤ K ^ (-p) * ((n : ℝ) + 1) ^ p := by
  have hb := Real.rpow_le_rpow_of_nonpos (by positivity) h hp
  rw [Real.mul_rpow hK.le (by positivity)] at hb
  have hmul := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hK.le (-p))
  rwa [← mul_assoc, ← Real.rpow_add hK, neg_add_cancel, Real.rpow_zero, one_mul] at hmul

/-- At least half the total length gives the required decay, with a factor four. -/
lemma sideWeight_le_four_mul {i n : ℕ} (h : n + 1 ≤ 2 * (i + 1)) :
    sideWeight i ≤ 4 * sideWeight n := by
  have hreal : (n : ℝ) + 1 ≤ 2 * ((i : ℝ) + 1) := by exact_mod_cast h
  have hpow : (2 : ℝ) ^ (-(-(3 : ℝ) / 2)) ≤ 4 := by
    calc
      _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num [Real.rpow_two]
  exact (Estimates.rpow_le_scaled_of_mul_bound (p := -(3 : ℝ) / 2)
    (by norm_num) (by norm_num) hreal).trans
    (mul_le_mul_of_nonneg_right hpow (sideWeight_nonneg n))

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
