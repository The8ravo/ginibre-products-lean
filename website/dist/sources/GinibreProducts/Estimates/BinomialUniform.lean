import GinibreProducts.Estimates.BinomialPairing
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.BigOperators.Intervals
import GinibreProducts.Estimates.Stirling
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Omega

/-! The factor-uniform central binomial limit for the one-face cycle term.
The two halves are paired around the equal central atoms.  Bounding each
cubic pairing error also by the right mass reduces the sum to a second moment. -/

set_option autoImplicit false

open Filter Topology

namespace GinibreProducts

noncomputable section

open Finset

private def binomialWeight (t : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (t.choose j : ℝ) * p ^ j * (1 - p) ^ (t - j)

/-- Binomial moments in the basis of binomial coefficients. -/
private lemma binomialWeight_choose_moment (t k : ℕ) (p : ℝ) :
    (∑ j ∈ range (t + 1), binomialWeight t p j * (j.choose k : ℝ)) =
      (t.choose k : ℝ) * p ^ k := by
  let f j := binomialWeight t p j * (j.choose k : ℝ)
  have hzero (j : ℕ) (hj : j < k) : f j = 0 := by
    simp [f, Nat.choose_eq_zero_of_lt hj]
  change (∑ j ∈ range (t + 1), f j) = _
  by_cases hkt : k ≤ t
  · have hsum : (∑ j ∈ range k, f j) = 0 :=
      sum_eq_zero fun j hj => hzero j (mem_range.mp hj)
    rw [← sum_range_add_sum_Ico f (by omega : k ≤ t + 1), hsum, zero_add,
      sum_Ico_eq_sum_range, show t + 1 - k = t - k + 1 by omega]
    calc
      _ = ∑ j ∈ range (t - k + 1),
          ((t.choose k : ℝ) * p ^ k) *
            (p ^ j * (1 - p) ^ (t - k - j) * ((t - k).choose j : ℝ)) := by
        refine sum_congr rfl fun j _ => ?_
        have hchoose : (t.choose (k + j) : ℝ) * ((k + j).choose k : ℝ) =
            (t.choose k : ℝ) * ((t - k).choose j : ℝ) := by
          exact_mod_cast (by simpa using Nat.choose_mul (n := t) (Nat.le_add_right k j))
        change (t.choose (k + j) : ℝ) * p ^ (k + j) * (1 - p) ^ (t - (k + j)) *
          ((k + j).choose k : ℝ) = _
        rw [← Nat.sub_sub, pow_add]
        linear_combination (p ^ k * p ^ j * (1 - p) ^ (t - k - j)) * hchoose
      _ = _ := by rw [← mul_sum, ← add_pow, add_sub_cancel, one_pow, mul_one]
  · rw [sum_eq_zero (fun j hj => hzero j (by have := mem_range.mp hj; omega))]
    simp [Nat.choose_eq_zero_of_lt (by omega : t < k)]

private lemma binomialWeight_centered_second (t : ℕ) (p c : ℝ) :
    (∑ j ∈ range (t + 1), ((j : ℝ) - c) ^ 2 * binomialWeight t p j) =
      ((t : ℝ) * p - c) ^ 2 + (t : ℝ) * p * (1 - p) := by
  calc
    _ = ∑ j ∈ range (t + 1),
        (2 * (binomialWeight t p j * (j.choose 2 : ℝ)) +
          (1 - 2 * c) * (binomialWeight t p j * (j.choose 1 : ℝ)) +
          c ^ 2 * (binomialWeight t p j * (j.choose 0 : ℝ))) := by
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.cast_choose_two ℝ, Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one]
      ring
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, binomialWeight_choose_moment]
      simp only [Nat.cast_choose_two ℝ, Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one,
        pow_one, pow_zero, mul_one]
      ring

private lemma cycleBinomialMass_centered_at_n_le (K n : ℕ)
    (hK : 0 < K) (hn : 0 < n) :
    (∑ j ∈ range (cycleTrials K n + 1),
      ((j : ℝ) - (n : ℝ)) ^ 2 * cycleBinomialMass K n j) ≤ (n : ℝ) := by
  let p : ℝ := (cycleSuccessProb K : unitInterval)
  have hp : p = 1 / (K + 1 : ℝ) := cycleSuccessProb_coe K
  have hp0 : 0 ≤ p := (cycleSuccessProb K).2.1
  have hphalf : 2 * p ≤ 1 := by
    have hKreal : (1 : ℝ) ≤ K := by exact_mod_cast hK
    rw [hp, mul_one_div]
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  have hT : 1 ≤ (K + 1) * n := Nat.mul_pos (by omega) hn
  have hpmean : (cycleTrials K n : ℝ) * p = (n : ℝ) - p := by
    rw [cycleTrials, Nat.cast_sub hT, hp]
    push_cast
    field_simp
  change (∑ j ∈ range (cycleTrials K n + 1),
    ((j : ℝ) - (n : ℝ)) ^ 2 * binomialWeight (cycleTrials K n) p j) ≤ _
  rw [binomialWeight_centered_second, hpmean]
  nlinarith [mul_nonneg hp0 (by linarith : 0 ≤ 1 - 2 * p),
    mul_nonneg (Nat.cast_nonneg n) hp0]

/-- Summing all pairs converts the cubic local estimate into a second-moment bound. -/
private lemma cycleBinomialCDF_half_error_bound {K n : ℕ} (hK : 0 < K) (hn : 0 < n) :
    |cycleBinomialCDF K n - 1 / 2| ≤
      cycleBinomialMass K n (n - 1) + 2 * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
  let f := cycleBinomialMass K n
  let T := cycleTrials K n + 1
  let L (r : ℕ) := if r < n then f (n - 1 - r) else 0
  let U (r : ℕ) := f (n + r)
  have hT : n ≤ T - n := by
    have h := Nat.mul_le_mul_right n (show 2 ≤ K + 1 by omega)
    dsimp [T, cycleTrials]
    omega
  have hleft : (∑ j ∈ range n, f j) = cycleBinomialCDF K n + f (n - 1) := by
    rw [cycleBinomialCDF_eq_sum, ← sum_range_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hL : (∑ r ∈ range (T - n), L r) = cycleBinomialCDF K n + f (n - 1) := by
    have hzero : (∑ r ∈ Ico n (T - n), L r) = 0 :=
      sum_eq_zero fun r hr => if_neg (not_lt_of_ge (mem_Ico.mp hr).1)
    rw [← sum_range_add_sum_Ico L hT, hzero, add_zero, ← hleft,
      ← sum_range_reflect f n]
    exact sum_congr rfl fun r hr => if_pos (mem_range.mp hr)
  have hU : (∑ r ∈ range (T - n), U r) + (∑ r ∈ range (T - n), L r) = 1 := by
    rw [show (∑ r ∈ range (T - n), U r) = ∑ j ∈ Ico n T, f j from
      (sum_Ico_eq_sum_range f n T).symm, hL, ← hleft, add_comm,
      sum_range_add_sum_Ico f (by omega)]
    exact cycleBinomialMass_sum K n
  have hmoment : (∑ r ∈ range (T - n), (r : ℝ) ^ 2 * U r) ≤ (n : ℝ) := by
    calc
      _ = ∑ j ∈ Ico n T, ((j : ℝ) - n) ^ 2 * f j := by
        rw [sum_Ico_eq_sum_range]
        exact sum_congr rfl fun r _ => by simp [U, Nat.cast_add]
      _ ≤ ∑ j ∈ range T, ((j : ℝ) - n) ^ 2 * f j :=
        sum_le_sum_of_subset_of_nonneg (fun _ hj => mem_range.mpr (mem_Ico.mp hj).2)
          (fun j _ _ => mul_nonneg (sq_nonneg _) (cycleBinomialMass_nonneg K n j))
      _ ≤ _ := cycleBinomialMass_centered_at_n_le K n hK hn
  let b := (n : ℝ) ^ ((2 : ℝ) / 3)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hb : 0 < b := Real.rpow_pos_of_pos hnR _
  have hbn : b ≤ n := by
    have h := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1 : ℝ) ≤ n)
      (show (2 : ℝ) / 3 ≤ 1 by norm_num)
    simpa [b] using h
  have hb3 : b ^ 3 = (n : ℝ) ^ 2 := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
    norm_num
  have hnonneg (r : ℕ) : 0 ≤ U r - L r := by
    by_cases hr : r < n
    · exact sub_nonneg.mpr (by
        simpa [L, U, f, hr] using cycleBinomialMass_paired_le K n r hK hn hr)
    · simpa [L, U, f, hr] using cycleBinomialMass_nonneg K n (n + r)
  have hbound (r : ℕ) : U r - L r ≤ (4 / b ^ 2) * ((r : ℝ) ^ 2 * U r) := by
    have hUr : 0 ≤ U r := cycleBinomialMass_nonneg K n (n + r)
    let q := (r : ℝ) / b
    have hq0 : 0 ≤ q := by positivity
    have hrewrite : (4 / b ^ 2) * ((r : ℝ) ^ 2 * U r) = 4 * q ^ 2 * U r := by
      dsimp [q]
      rw [div_pow]
      ring
    rw [hrewrite]
    by_cases hr : (r : ℝ) < b
    · have hrn : r < n := by exact_mod_cast hr.trans_le hbn
      have h := cycleBinomialMass_paired_deficit_bound K n r hK hn hrn
      have hc : cyclePairedCubicAllowance n r = 4 * q ^ 3 := by
        simp only [cyclePairedCubicAllowance, q, div_pow, hb3]
        ring
      rw [hc] at h
      have hq : q ≤ 1 := (div_le_one hb).mpr hr.le
      have hsq : q ^ 3 ≤ q ^ 2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg q)]
      exact (show U r - L r ≤ 4 * q ^ 3 * U r by simpa [U, L, f, hrn] using h).trans
        (by gcongr)
    · have hq : 1 ≤ q := (one_le_div hb).mpr (le_of_not_gt hr)
      have hLr : 0 ≤ L r := by
        dsimp [L]
        split_ifs
        · exact cycleBinomialMass_nonneg K n _
        · exact le_rfl
      have hq2 : 1 ≤ q ^ 2 := one_le_pow₀ hq
      have hcoef : 1 ≤ 4 * q ^ 2 := by linarith
      have hmass : 1 * U r ≤ (4 * q ^ 2) * U r := mul_le_mul_of_nonneg_right hcoef hUr
      exact (sub_le_self (U r) hLr).trans (by simpa only [one_mul] using hmass)
  have hdiff : (∑ r ∈ range (T - n), (U r - L r)) ≤ (4 / b ^ 2) * (n : ℝ) := by
    exact (sum_le_sum fun r _ => hbound r).trans
      (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hmoment (by positivity))
  have hpositive : 0 ≤ ∑ r ∈ range (T - n), (U r - L r) :=
    sum_nonneg fun r _ => hnonneg r
  have hscale : (4 / b ^ 2) * (n : ℝ) = 4 * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
    calc
      _ = 4 * ((n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ ((2 : ℝ) / 3 * (2 : ℕ))) := by
        rw [Real.rpow_one]
        ring
      _ = _ := by rw [← Real.rpow_sub hnR]; norm_num
  rw [sum_sub_distrib, hscale, hL] at hdiff
  rw [sum_sub_distrib, hL] at hpositive
  rw [hL] at hU
  have hf : 0 ≤ f (n - 1) := cycleBinomialMass_nonneg K n _
  rw [abs_of_nonpos (by linarith : cycleBinomialCDF K n - 1 / 2 ≤ 0)]
  linarith

private lemma cycleBinomialMass_left_center_eq {K n : ℕ} (hK : 0 < K) (hn : 0 < n) :
    cycleBinomialMass K n (n - 1) = (((K + 1) * n).choose n : ℝ) / lambda K ^ n := by
  have hk : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hchoose : (((K + 1) * n).choose n : ℝ) =
      ((K : ℝ) + 1) * ((cycleTrials K n).choose (n - 1) : ℝ) := by
    simpa only [cycleTrials, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
      congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_mul_right (m := K + 1) (Nat.ne_of_gt hn))
  have hcomp : (1 : ℝ) - 1 / ((K : ℝ) + 1) = (K : ℝ) / ((K : ℝ) + 1) := by
    field_simp
    ring
  have hsub : cycleTrials K n - (n - 1) = K * n := by
    simp only [cycleTrials, Nat.add_mul, one_mul]
    omega
  have hexp : (K + 1) * n = (n - 1) + K * n + 1 := by
    simp only [Nat.add_mul, one_mul]
    omega
  simp only [cycleBinomialMass, cycleSuccessProb_coe, hsub, hcomp, lambda,
    div_pow, one_pow, ← pow_mul, hchoose]
  rw [hexp, pow_succ, pow_add]
  field_simp

theorem uniform_cycle_binomial_half : UniformCycleBinomialHalf := by
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have hpower : Tendsto (fun n : ℕ => 2 * (n : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
    simpa [neg_div] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        tendsto_natCast_atTop_atTop).const_mul (2 : ℝ)
  have hcenter : Tendsto (fun n : ℕ =>
      (Real.exp 1 * Real.sqrt (2 / Real.pi)) * ((n : ℝ) + 1) ^ (-(1 : ℝ) / 2))
      atTop (𝓝 0) := by
    simpa [neg_div] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)).const_mul
        (Real.exp 1 * Real.sqrt (2 / Real.pi))
  filter_upwards [hcenter.eventually_lt_const hhalf,
    hpower.eventually_lt_const hhalf, eventually_gt_atTop 0] with n hc hp hn
  intro K hK
  exact (cycleBinomialCDF_half_error_bound hK hn).trans_lt
    (by
      rw [cycleBinomialMass_left_center_eq hK hn]
      linarith [choose_normalized_upper hK hn])

end

end GinibreProducts
