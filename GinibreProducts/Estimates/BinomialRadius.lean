import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
A deterministic central radius for binomial estimates.  Its exponent lies
strictly between `1/2` (variance-tail control) and `2/3` (the cubic error in
the central ratio expansion).  The floor is counted in the natural numbers;
all limiting estimates concern its real cast.
-/

set_option autoImplicit false
open Filter Topology

namespace GinibreProducts
noncomputable section

/-- The central cutoff `⌊n^(3/5)⌋`. -/
def binomialRadius (n : ℕ) : ℕ := Nat.floor ((n : ℝ) ^ ((3 : ℝ) / 5))

private lemma radiusScale_tendsto_atTop :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ) / 5)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5)).comp
    tendsto_natCast_atTop_atTop

theorem binomialRadius_tendsto_atTop : Tendsto binomialRadius atTop atTop :=
  tendsto_nat_floor_atTop.comp radiusScale_tendsto_atTop

lemma binomialRadius_le_scale (n : ℕ) :
    (binomialRadius n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5) := by
  exact Nat.floor_le (by positivity)

lemma binomialRadius_scale_lt_add_one (n : ℕ) :
    (n : ℝ) ^ ((3 : ℝ) / 5) < (binomialRadius n : ℝ) + 1 := by
  exact Nat.lt_floor_add_one _

lemma binomialRadius_eventually_pos : ∀ᶠ n : ℕ in atTop, 0 < binomialRadius n :=
  binomialRadius_tendsto_atTop.eventually_gt_atTop 0

private lemma rpow_radius_cubic_ratio (x : ℝ) (hx : 0 < x) :
    (x ^ ((3 : ℝ) / 5)) ^ 3 / x ^ 2 = x ^ (-(1 : ℝ) / 5) := by
  rw [← Real.rpow_mul_natCast hx.le ((3 : ℝ) / 5) 3,
    ← Real.rpow_natCast, ← Real.rpow_sub hx]
  congr 1
  norm_num

private lemma rpow_radius_square_ratio (x : ℝ) (hx : 0 < x) :
    x / (x ^ ((3 : ℝ) / 5)) ^ 2 = x ^ (-(1 : ℝ) / 5) := by
  calc
    x / (x ^ ((3 : ℝ) / 5)) ^ 2 =
        x ^ (1 : ℝ) / x ^ (((3 : ℝ) / 5) * 2) := by
          rw [Real.rpow_one, ← Real.rpow_mul_natCast hx.le ((3 : ℝ) / 5) 2]
          norm_num
    _ = x ^ ((1 : ℝ) - ((3 : ℝ) / 5) * 2) :=
      (Real.rpow_sub hx 1 (((3 : ℝ) / 5) * 2)).symm
    _ = x ^ (-(1 : ℝ) / 5) := by congr 1 <;> norm_num

private lemma rpow_radius_linear_ratio (x : ℝ) (hx : 0 < x) :
    x ^ ((3 : ℝ) / 5) / x = x ^ (-(2 : ℝ) / 5) := by
  rw [← Real.rpow_sub_one hx.ne' ((3 : ℝ) / 5)]
  congr 1
  norm_num

private lemma rpow_radius_cubic_ratio_tendsto_zero :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 5)) atTop (𝓝 0) :=
  by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
        tendsto_natCast_atTop_atTop

private lemma rpow_radius_linear_ratio_tendsto_zero :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ) / 5)) atTop (𝓝 0) :=
  by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp
        tendsto_natCast_atTop_atTop

/-- The cubic central ratio error vanishes at the chosen radius. -/
theorem binomialRadius_cube_div_sq_tendsto_zero :
    Tendsto (fun n : ℕ => (binomialRadius n : ℝ) ^ 3 / (n : ℝ) ^ 2)
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds rpow_radius_cubic_ratio_tendsto_zero
  · exact Filter.Eventually.of_forall fun n => div_nonneg (by positivity) (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    calc
      (binomialRadius n : ℝ) ^ 3 / (n : ℝ) ^ 2
          ≤ ((n : ℝ) ^ ((3 : ℝ) / 5)) ^ 3 / (n : ℝ) ^ 2 := by
            gcongr
            exact binomialRadius_le_scale n
      _ = (n : ℝ) ^ (-(1 : ℝ) / 5) := rpow_radius_cubic_ratio _ hx

/-- The inclusive central window also has vanishing cubic ratio error. -/
theorem binomialRadius_add_one_cube_div_sq_tendsto_zero :
    Tendsto (fun n : ℕ => ((binomialRadius n : ℝ) + 1) ^ 3 /
      (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have hbound :
      Tendsto (fun n : ℕ => 8 * (n : ℝ) ^ (-(1 : ℝ) / 5))
        atTop (𝓝 0) := by
    simpa using rpow_radius_cubic_ratio_tendsto_zero.const_mul (8 : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hbound
  · exact Filter.Eventually.of_forall fun n => div_nonneg (by positivity) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hx : 0 < (n : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hone : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    have hcut : (binomialRadius n : ℝ) + 1 ≤
        2 * (n : ℝ) ^ ((3 : ℝ) / 5) := by
      linarith [binomialRadius_le_scale n]
    calc
      ((binomialRadius n : ℝ) + 1) ^ 3 / (n : ℝ) ^ 2
          ≤ (2 * (n : ℝ) ^ ((3 : ℝ) / 5)) ^ 3 / (n : ℝ) ^ 2 := by
            gcongr
      _ = 8 * (n : ℝ) ^ (-(1 : ℝ) / 5) := by
        calc
          (2 * (n : ℝ) ^ ((3 : ℝ) / 5)) ^ 3 / (n : ℝ) ^ 2 =
              8 * (((n : ℝ) ^ ((3 : ℝ) / 5)) ^ 3 / (n : ℝ) ^ 2) := by ring
          _ = 8 * (n : ℝ) ^ (-(1 : ℝ) / 5) := by
                rw [rpow_radius_cubic_ratio _ hx]

/-- The inverse-square variance tail vanishes at the same radius. -/
theorem binomialRadius_variance_tail_tendsto_zero :
    Tendsto (fun n : ℕ => (n : ℝ) / ((binomialRadius n : ℝ) + 1) ^ 2)
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds rpow_radius_cubic_ratio_tendsto_zero
  · exact Filter.Eventually.of_forall fun n => div_nonneg (by positivity) (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    calc
      (n : ℝ) / ((binomialRadius n : ℝ) + 1) ^ 2
          ≤ (n : ℝ) / ((n : ℝ) ^ ((3 : ℝ) / 5)) ^ 2 := by
            gcongr
            exact (binomialRadius_scale_lt_add_one n).le
      _ = (n : ℝ) ^ (-(1 : ℝ) / 5) := rpow_radius_square_ratio _ hx

/-- The reciprocal of the cutoff tends to zero. -/
theorem binomialRadius_inv_add_one_tendsto_zero :
    Tendsto (fun n : ℕ => (1 : ℝ) / ((binomialRadius n : ℝ) + 1))
      atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (binomialRadius n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1
      (tendsto_natCast_atTop_atTop.comp binomialRadius_tendsto_atTop)
  exact tendsto_const_nhds.div_atTop h

/-- The radius is negligible compared with the sample size. -/
theorem binomialRadius_div_n_tendsto_zero :
    Tendsto (fun n : ℕ => (binomialRadius n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds rpow_radius_linear_ratio_tendsto_zero
  · exact Filter.Eventually.of_forall fun n => div_nonneg (by positivity) (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    calc
      (binomialRadius n : ℝ) / (n : ℝ)
          ≤ (n : ℝ) ^ ((3 : ℝ) / 5) / (n : ℝ) := by
            gcongr
            exact binomialRadius_le_scale n
      _ = (n : ℝ) ^ (-(2 : ℝ) / 5) := rpow_radius_linear_ratio _ hx

/-- The radius grows while remaining at most half the sample size. -/
theorem binomialRadius_eventually_le_half :
    ∀ᶠ n : ℕ in atTop, 2 * binomialRadius n ≤ n := by
  filter_upwards [binomialRadius_div_n_tendsto_zero.eventually_lt_const
      (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_gt_atTop 0] with n hsmall hn
  have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hreal : 2 * (binomialRadius n : ℝ) ≤ (n : ℝ) := by
    rw [div_lt_iff₀ hx] at hsmall
    nlinarith
  exact_mod_cast hreal

theorem binomialRadius_eventually_in_central_range :
    ∀ᶠ n : ℕ in atTop, 1 ≤ binomialRadius n ∧
      2 * binomialRadius n ≤ n := by
  filter_upwards [binomialRadius_eventually_pos,
    binomialRadius_eventually_le_half] with n hpos hhalf
  exact ⟨hpos, hhalf⟩

end
end GinibreProducts
