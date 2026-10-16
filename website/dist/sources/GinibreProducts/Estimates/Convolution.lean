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

/-- The manuscript's summable kernel `w_m = (m+1)^(-3/2)`. -/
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

lemma one_le_sideWeight_tsum : 1 ≤ ∑' n : ℕ, sideWeight n := by
  simpa using summable_sideWeight.sum_le_tsum {0} (fun i _ => sideWeight_nonneg i)

lemma one_le_sideConvolutionConstant : 1 ≤ sideConvolutionConstant := by
  unfold sideConvolutionConstant
  have := one_le_sideWeight_tsum
  linarith

lemma sideConvolutionConstant_pos : 0 < sideConvolutionConstant :=
  lt_of_lt_of_le zero_lt_one one_le_sideConvolutionConstant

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

/-- The coefficient of the `k`-fold product of the regular kernel series.
The zeroth convolution is the constant series one. -/
def regularFaceConvolution : ℕ → ℕ → ℝ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n => ∑ i ∈ Finset.range (n + 1),
      sideWeight i * regularFaceConvolution k (n - i)

lemma regularFaceConvolution_nonneg (k n : ℕ) : 0 ≤ regularFaceConvolution k n := by
  induction k generalizing n with
  | zero => simp only [regularFaceConvolution]; split <;> norm_num
  | succ k ih =>
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (sideWeight_nonneg i) (ih _))

/-- A bound valid for every number of factors, including numbers depending on
the asymptotic parameters. Its sole constant is `sideConvolutionConstant`. -/
theorem regularFaceConvolution_le (k n : ℕ) :
    regularFaceConvolution k n ≤ sideConvolutionConstant ^ k * sideWeight n := by
  induction k generalizing n with
  | zero =>
    by_cases hn : n = 0
    · simp [regularFaceConvolution, hn]
    · simpa [regularFaceConvolution, hn] using sideWeight_nonneg n
  | succ k ih =>
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 1),
          sideWeight i * (sideConvolutionConstant ^ k * sideWeight (n - i)) := by
        exact Finset.sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_left (ih _) (sideWeight_nonneg i))
      _ = sideConvolutionConstant ^ k *
          (∑ i ∈ Finset.range (n + 1), sideWeight i * sideWeight (n - i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ sideConvolutionConstant ^ k * (sideConvolutionConstant * sideWeight n) :=
        mul_le_mul_of_nonneg_left (sideWeight_convolution_le n)
          (pow_nonneg sideConvolutionConstant_pos.le _)
      _ = sideConvolutionConstant ^ (k + 1) * sideWeight n := by
        rw [pow_succ]
        ring

lemma nat_mul_sideWeight_le_one (n : ℕ) : (n : ℝ) * sideWeight n ≤ 1 := by
  have hbase : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp : sideWeight n ≤ ((n : ℝ) + 1)⁻¹ := by
    unfold sideWeight
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hbase (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (n : ℝ) + 1)
  have hinv : ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = 1 :=
    mul_inv_cancel₀ (by positivity)
  have hw := sideWeight_nonneg n
  nlinarith

/-- The `ℓ₁ = 0` case of the manuscript's face convolution estimate, with a
constant uniform in the growing number `k` of regular factors. -/
theorem nat_mul_regularFaceConvolution_le (k n : ℕ) :
    (n : ℝ) * regularFaceConvolution k n ≤ sideConvolutionConstant ^ k := by
  calc
    _ ≤ (n : ℝ) * (sideConvolutionConstant ^ k * sideWeight n) :=
      mul_le_mul_of_nonneg_left (regularFaceConvolution_le k n) (Nat.cast_nonneg n)
    _ = sideConvolutionConstant ^ k * ((n : ℝ) * sideWeight n) := by ring
    _ ≤ sideConvolutionConstant ^ k * 1 :=
      mul_le_mul_of_nonneg_left (nat_mul_sideWeight_le_one n)
        (pow_nonneg sideConvolutionConstant_pos.le _)
    _ = sideConvolutionConstant ^ k := mul_one _

private lemma tuple_sum_map_flatMap {A B : Type*}
    (l : List A) (f : A → List B) (g : B → ℝ) :
    ((l.flatMap f).map g).sum =
      (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

private lemma tuple_sum_map_range (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton, Finset.sum_range_succ, ih]

/-- The recursive coefficient is the literal weighted sum over all `k`-tuples
of nonnegative integers with total `n`. No restriction on `k` is used. -/
theorem regularFaceConvolution_eq_tuple_sum (k n : ℕ) :
    regularFaceConvolution k n =
      ∑ x ∈ Finset.Nat.antidiagonalTuple k n, ∏ i : Fin k, sideWeight (x i) := by
  change regularFaceConvolution k n =
    ((List.Nat.antidiagonalTuple k n).map
      (fun x => ∏ i : Fin k, sideWeight (x i))).sum
  induction k generalizing n with
  | zero => cases n <;> simp [regularFaceConvolution, List.Nat.antidiagonalTuple]
  | succ k ih =>
    rw [regularFaceConvolution]
    change _ =
      (((List.Nat.antidiagonal n).flatMap fun ni =>
        (List.Nat.antidiagonalTuple k ni.2).map
          (fun x => Fin.cons ni.1 x)).map
        (fun x : Fin (k + 1) → ℕ =>
          ∏ i : Fin (k + 1), sideWeight (x i))).sum
    rw [tuple_sum_map_flatMap]
    simp only [List.map_map, Function.comp_def, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    simp_rw [List.sum_map_mul_left, ← ih]
    simpa only [List.Nat.antidiagonal, List.map_map, Function.comp_def] using
      (tuple_sum_map_range
        (fun i => sideWeight i * regularFaceConvolution k (n - i)) (n + 1)).symm

/-- A numerical bound for the unmarked constrained convolution coefficient. -/
theorem regular_tuple_sum_le_twenty_four_pow (k n : ℕ) :
    (∑ x ∈ Finset.Nat.antidiagonalTuple k n, ∏ i : Fin k, sideWeight (x i)) ≤
      (24 : ℝ) ^ k * sideWeight n := by
  rw [← regularFaceConvolution_eq_tuple_sum]
  exact (regularFaceConvolution_le k n).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ sideConvolutionConstant_pos.le sideConvolutionConstant_le_twenty_four k)
      (sideWeight_nonneg n))

/-- The all-regular face bound written in the manuscript's constrained-sum
form, with the same absolute constant for every number of factors. -/
theorem nat_mul_regular_tuple_sum_le (k n : ℕ) :
    (n : ℝ) *
      (∑ x ∈ Finset.Nat.antidiagonalTuple k n, ∏ i : Fin k, sideWeight (x i)) ≤
        sideConvolutionConstant ^ k := by
  rw [← regularFaceConvolution_eq_tuple_sum]
  exact nat_mul_regularFaceConvolution_le k n

/-- A numerical version of the same all-factor bound. -/
theorem nat_mul_regular_tuple_sum_le_twenty_four_pow (k n : ℕ) :
    (n : ℝ) *
      (∑ x ∈ Finset.Nat.antidiagonalTuple k n, ∏ i : Fin k, sideWeight (x i)) ≤
        (24 : ℝ) ^ k := by
  exact (nat_mul_regular_tuple_sum_le k n).trans
    (pow_le_pow_left₀ sideConvolutionConstant_pos.le sideConvolutionConstant_le_twenty_four k)

/-- An equivalent finite-box representation, useful for explicit lattice sums. -/
theorem regular_tuple_sum_eq_bounded_box (k n : ℕ) :
    (∑ x ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
        (fun x => ∑ i : Fin k, (x i).val = n),
      ∏ i : Fin k, sideWeight (x i).val) =
    ∑ x ∈ Finset.Nat.antidiagonalTuple k n,
      ∏ i : Fin k, sideWeight (x i) := by
  classical
  refine Finset.sum_bij (fun x _ i => (x i).val) ?_ ?_ ?_ ?_
  · intro x hx
    exact Finset.Nat.mem_antidiagonalTuple.mpr (Finset.mem_filter.mp hx).2
  · intro x hx y hy hxy
    funext i
    apply Fin.ext
    exact congrFun hxy i
  · intro y hy
    have hsum : ∑ i : Fin k, y i = n := Finset.Nat.mem_antidiagonalTuple.mp hy
    have hb : ∀ i : Fin k, y i < n + 1 := by
      intro i
      apply Nat.lt_succ_of_le
      rw [← hsum]
      exact Finset.single_le_sum
        (fun j _ => Nat.zero_le (y j)) (Finset.mem_univ i)
    refine ⟨(fun i => ⟨y i, hb i⟩), ?_, rfl⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hsum
  · intro x hx
    rfl

end
end GinibreProducts
