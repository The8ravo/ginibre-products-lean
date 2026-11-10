import Mathlib.Analysis.Analytic.Binomial
import GinibreProducts.Estimates.SingularBinomial
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Coefficient bounds from positive evaluations of the binomial series. -/

set_option autoImplicit false

namespace GinibreProducts.Estimates

private theorem multichoose_recurrence (c : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * Ring.multichoose c (n + 1) =
      ((n : ℝ) + c) * Ring.multichoose c n := by
  have h := Ring.choose_smul_choose (r := c + (n : ℝ))
    (n := n + 1) (k := 1) (Nat.succ_pos n)
  have harg : c + ((n + 1 : ℕ) : ℝ) - 1 = c + (n : ℝ) := by
    push_cast
    ring
  rw [Ring.multichoose_eq c (n + 1), Ring.multichoose_eq c n, harg, add_comm (n : ℝ) c]
  simpa [Nat.choose_one_right, Ring.choose_one_right, nsmul_eq_mul, Nat.cast_add] using h

theorem multichoose_nonneg {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    0 ≤ Ring.multichoose c n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 0 < (n : ℝ) + 1 := by positivity
    apply nonneg_of_mul_nonneg_right _ hn
    rw [multichoose_recurrence]
    exact mul_nonneg (add_nonneg (Nat.cast_nonneg _) hc) ih

private theorem mul_multichoose_eq_sum_range (c : ℝ) (n : ℕ) :
    (n : ℝ) * Ring.multichoose c n = c * ∑ j ∈ Finset.range n, Ring.multichoose c j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, multichoose_recurrence, Finset.sum_range_succ, add_mul, ih, mul_add]

/-- The binomial series evaluates to the negative real power on (0, 1). -/
theorem hasSum_multichoose_mul_pow (c : ℝ) {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    HasSum (fun n : ℕ => Ring.multichoose c n * t ^ n) ((1 - t) ^ (-c)) := by
  have hball : t ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht] using ht₁
  simpa only [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq, ← Ring.multichoose_eq,
    smul_eq_mul, Real.rpow_neg (sub_nonneg.mpr ht₁.le), one_div] using
    (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero c).hasSum_sub hball

/-- The cumulative binomial identity supplies the factor c / n in the
coefficient estimate used in the moderate-defect range. -/
theorem multichoose_le_eval {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (ht₁ : t < 1)
    {n : ℕ} (hn : 0 < n) :
    Ring.multichoose c n ≤ c / (n : ℝ) * (t ^ n)⁻¹ * (1 - t) ^ (-c) := by
  have hsum := hasSum_multichoose_mul_pow c ht ht₁
  have hweighted :
      t ^ n * (∑ j ∈ Finset.range n, Ring.multichoose c j) ≤ (1 - t) ^ (-c) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ j ∈ Finset.range n, Ring.multichoose c j * t ^ j := by
        apply Finset.sum_le_sum
        intro j hj
        rw [mul_comm (t ^ n)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one ht.le ht₁.le (Finset.mem_range.mp hj).le)
          (multichoose_nonneg hc.le j)
      _ ≤ _ := sum_le_hasSum _ (fun j _ => mul_nonneg (multichoose_nonneg hc.le j)
        (pow_nonneg ht.le _)) hsum
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hprod : 0 < (n : ℝ) * t ^ n := mul_pos hn' (pow_pos ht _)
  have hle : Ring.multichoose c n ≤ (c * (1 - t) ^ (-c)) / ((n : ℝ) * t ^ n) := by
    apply (le_div_iff₀ hprod).2
    calc
      _ = c * (t ^ n * (∑ j ∈ Finset.range n, Ring.multichoose c j)) := by
        rw [mul_left_comm c (t ^ n), ← mul_multichoose_eq_sum_range]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hweighted hc.le
  convert hle using 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem multichoose_sq_mono {c : ℝ} (hc : (1 / 2 : ℝ) ≤ c) :
    Monotone (fun n : ℕ => (4 * (n : ℝ) + 1) * Ring.multichoose c n ^ 2) := by
  apply monotone_nat_of_le_succ
  intro n
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hnext : Ring.multichoose c (n + 1) =
      (((n : ℝ) + c) * Ring.multichoose c n) / ((n : ℝ) + 1) := by
    apply (eq_div_iff hn.ne').2
    rw [mul_comm]
    exact multichoose_recurrence c n
  rw [Nat.cast_succ, hnext, div_pow, ← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos hn 2)).2
  have hpoly : ((n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 1) ≤
      (4 * ((n : ℝ) + 1) + 1) * ((n : ℝ) + c) ^ 2 := by
    calc
      _ ≤ (4 * ((n : ℝ) + 1) + 1) * ((n : ℝ) + 1 / 2) ^ 2 := by
        ring_nf
        linarith
      _ ≤ _ := by
        have harg : (n : ℝ) + 1 / 2 ≤ (n : ℝ) + c := by linarith
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) harg 2) (by positivity)
  calc
    _ = (((n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 1)) *
        Ring.multichoose c n ^ 2 := by ring
    _ ≤ ((4 * ((n : ℝ) + 1) + 1) * ((n : ℝ) + c) ^ 2) *
        Ring.multichoose c n ^ 2 := mul_le_mul_of_nonneg_right hpoly (sq_nonneg _)
    _ = _ := by ring

private theorem half_multichoose_sq_bound (n : ℕ) :
    (1 : ℝ) ≤ (4 * (n : ℝ) + 1) * Ring.multichoose (1 / 2 : ℝ) n ^ 2 := by
  simpa using (multichoose_sq_mono (c := 1 / 2) le_rfl) (Nat.zero_le n)

private theorem multichoose_mul_sqrt_le {c : ℝ} (hc : (1 / 2 : ℝ) ≤ c)
    {m n : ℕ} (hmn : m ≤ n) :
    Ring.multichoose c m * Real.sqrt ((m : ℝ) + 1) ≤
      2 * Ring.multichoose c n * Real.sqrt ((n : ℝ) + 1) := by
  have hc₀ : 0 ≤ c := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hc
  apply (sq_le_sq₀
    (mul_nonneg (multichoose_nonneg hc₀ m) (Real.sqrt_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) (multichoose_nonneg hc₀ n))
      (Real.sqrt_nonneg _))).1
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), mul_pow]
  calc
    _ ≤ (4 * (m : ℝ) + 1) * Ring.multichoose c m ^ 2 := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) m]) (sq_nonneg _)
    _ ≤ (4 * (n : ℝ) + 1) * Ring.multichoose c n ^ 2 := multichoose_sq_mono hc hmn
    _ ≤ _ := by
      calc
        _ ≤ (4 * ((n : ℝ) + 1)) * Ring.multichoose c n ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = _ := by ring

/-- A regular side changes a binomial coefficient bound by an absolute
factor, while preserving its exponent. -/
theorem sideWeight_multichoose_convolution_le {c : ℝ} (hc : (1 / 2 : ℝ) ≤ c)
    (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), sideWeight i * Ring.multichoose c (n - i)) ≤
      44 * Ring.multichoose c n := by
  let A : ℝ := 2 * Ring.multichoose c n * Real.sqrt ((n : ℝ) + 1)
  have hc₀ : 0 ≤ c := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hc
  have hA : 0 ≤ A :=
    mul_nonneg (mul_nonneg (by norm_num) (multichoose_nonneg hc₀ n)) (Real.sqrt_nonneg _)
  have hratio (m : ℕ) (hm : m ≤ n) :
      Ring.multichoose c m ≤ A * fractionalWeight (-(1 / 2 : ℝ)) m := by
    rw [fractionalWeight, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.sqrt_pos.2 (by positivity))).2 (multichoose_mul_sqrt_le hc hm)
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), sideWeight i * (A * fractionalWeight (-(1 / 2 : ℝ)) (n - i)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (hratio (n - i) (Nat.sub_le _ _)) (sideWeight_nonneg i)
    _ = A * ∑ i ∈ Finset.range (n + 1), sideWeight i * fractionalWeight (-(1 / 2 : ℝ)) (n - i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ ≤ A * (22 * fractionalWeight (-(1 / 2 : ℝ)) n) :=
      mul_le_mul_of_nonneg_left (sideWeight_fractionalWeight_convolution_le _ (by norm_num) n) hA
    _ = _ := by
      dsimp [A]
      rw [fractionalWeight, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
      have hs : Real.sqrt ((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      calc
        _ = (44 * Ring.multichoose c n) * (Real.sqrt ((n : ℝ) + 1) *
            (Real.sqrt ((n : ℝ) + 1))⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hs, mul_one]

/-- The generalized-binomial envelope for singular and regular sides.
The parameter counts the marked half factor as two quarter factors. -/
theorem mixedFaceConvolution_le_multichoose
    (singular regular n : ℕ) (hs : 2 ≤ singular) :
    mixedFaceConvolution singular regular n ≤
      (4 : ℝ) ^ singular * 44 ^ regular * Ring.multichoose ((singular : ℝ) / 4) n := by
  have hc : (1 / 2 : ℝ) ≤ (singular : ℝ) / 4 := by
    have hs' : (2 : ℝ) ≤ singular := by exact_mod_cast hs
    linarith
  induction regular generalizing n with
  | zero =>
    simpa [generalizedQuarterCoeff] using singularFaceConvolution_le_generalizedQuarterCoeff singular n
  | succ regular ih =>
    rw [mixedFaceConvolution_succ_regular]
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 1), sideWeight i *
          (4 ^ singular * 44 ^ regular * Ring.multichoose ((singular : ℝ) / 4) (n - i)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih (n - i)) (sideWeight_nonneg i)
      _ = (4 ^ singular * 44 ^ regular) * ∑ i ∈ Finset.range (n + 1),
          sideWeight i * Ring.multichoose ((singular : ℝ) / 4) (n - i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      _ ≤ (4 ^ singular * 44 ^ regular) * (44 * Ring.multichoose ((singular : ℝ) / 4) n) :=
        mul_le_mul_of_nonneg_left (sideWeight_multichoose_convolution_le hc n) (by positivity)
      _ = _ := by
        rw [pow_succ (44 : ℝ) regular]
        ring

/-- A half-power weight at a marked corner is bounded by a fixed multiple
of the corresponding positive binomial coefficient. -/
theorem halfPower_le_two_multichoose (n : ℕ) :
    ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ 2 * Ring.multichoose (1 / 2 : ℝ) n := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hb := multichoose_nonneg (c := (1 / 2 : ℝ)) (by norm_num) n
  have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 hn
  have hbase : 4 * (n : ℝ) + 1 ≤ (2 * Real.sqrt ((n : ℝ) + 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hn.le]
    linarith
  have hsq : (1 : ℝ) ^ 2 ≤
      (2 * Ring.multichoose (1 / 2 : ℝ) n * Real.sqrt ((n : ℝ) + 1)) ^ 2 := by
    calc
      _ ≤ (4 * (n : ℝ) + 1) * Ring.multichoose (1 / 2 : ℝ) n ^ 2 := by
        simpa using half_multichoose_sq_bound n
      _ ≤ (2 * Real.sqrt ((n : ℝ) + 1)) ^ 2 * Ring.multichoose (1 / 2 : ℝ) n ^ 2 :=
        mul_le_mul_of_nonneg_right hbase (sq_nonneg _)
      _ = _ := by rw [← mul_pow]; ring
  have hone : 1 ≤ 2 * Ring.multichoose (1 / 2 : ℝ) n * Real.sqrt ((n : ℝ) + 1) :=
    (sq_le_sq₀ zero_le_one (by positivity)).1 hsq
  rw [Real.rpow_neg hn.le, ← Real.sqrt_eq_rpow, ← one_div]
  exact (div_le_iff₀ hs).2 hone

end GinibreProducts.Estimates
