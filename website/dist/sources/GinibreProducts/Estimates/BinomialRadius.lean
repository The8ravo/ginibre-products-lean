import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic

/-! The cutoff for pairing binomial atoms is large enough for the variance
bound and small enough for the cubic pairing error. -/

set_option autoImplicit false
open Filter Topology

namespace GinibreProducts
noncomputable section

def binomialRadius (n : ℕ) : ℕ := Nat.floor ((n : ℝ) ^ ((3 : ℝ) / 5))

private lemma radius_le_scale (n : ℕ) :
    (binomialRadius n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5) :=
  Nat.floor_le (by positivity)

private lemma nat_rpow_neg_div_tendsto_zero (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-a / 5)) atTop (𝓝 0) := by
  simpa only [neg_div, Function.comp_def] using
    (tendsto_rpow_neg_atTop (div_pos ha (by norm_num : (0 : ℝ) < 5))).comp
      tendsto_natCast_atTop_atTop

theorem binomialRadius_add_one_cube_div_sq_tendsto_zero :
    Tendsto (fun n : ℕ => ((binomialRadius n : ℝ) + 1) ^ 3 /
      (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have hbound : Tendsto (fun n : ℕ => 8 * (n : ℝ) ^ (-(1 : ℝ) / 5)) atTop (𝓝 0) := by
    simpa using (nat_rpow_neg_div_tendsto_zero 1 (by norm_num)).const_mul (8 : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
  · exact Eventually.of_forall fun n => by positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hone : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    have hcut : (binomialRadius n : ℝ) + 1 ≤ 2 * (n : ℝ) ^ ((3 : ℝ) / 5) := by
      linarith [radius_le_scale n]
    calc
      _ ≤ (2 * (n : ℝ) ^ ((3 : ℝ) / 5)) ^ 3 / (n : ℝ) ^ 2 := by gcongr
      _ = _ := by
        rw [mul_pow, mul_div_assoc, ← Real.rpow_mul_natCast hx.le ((3 : ℝ) / 5) 3,
          ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hx]
        norm_num

theorem binomialRadius_variance_tail_tendsto_zero :
    Tendsto (fun n : ℕ => (n : ℝ) / ((binomialRadius n : ℝ) + 1) ^ 2)
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (nat_rpow_neg_div_tendsto_zero 1 (by norm_num))
  · exact Eventually.of_forall fun n => by positivity
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hcut : (n : ℝ) ^ ((3 : ℝ) / 5) ≤ (binomialRadius n : ℝ) + 1 :=
      (Nat.lt_floor_add_one _).le
    calc
      _ ≤ (n : ℝ) / ((n : ℝ) ^ ((3 : ℝ) / 5)) ^ 2 := by gcongr
      _ = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (((3 : ℝ) / 5) * 2) := by
        rw [Real.rpow_one, ← Real.rpow_mul_natCast hx.le ((3 : ℝ) / 5) 2]
        norm_num
      _ = _ := by
        rw [← Real.rpow_sub hx]
        norm_num

theorem binomialRadius_eventually_le_half :
    ∀ᶠ n : ℕ in atTop, 2 * binomialRadius n ≤ n := by
  filter_upwards [(nat_rpow_neg_div_tendsto_zero 2 (by norm_num)).eventually_lt_const
      (by norm_num : (0 : ℝ) < 1 / 2), eventually_gt_atTop 0] with n hsmall hn
  have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hratio : (n : ℝ) ^ ((3 : ℝ) / 5) / (n : ℝ) = (n : ℝ) ^ (-(2 : ℝ) / 5) := by
    rw [← Real.rpow_sub_one hx.ne']
    congr 1
    norm_num
  rw [← hratio, div_lt_iff₀ hx] at hsmall
  have hle : 2 * (binomialRadius n : ℝ) ≤ (n : ℝ) := by
    linarith [radius_le_scale n]
  exact_mod_cast hle

end
end GinibreProducts
