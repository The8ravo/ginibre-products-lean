import GinibreProducts.Model.Definitions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! Positive scales, exact Wishart normalizations, and deterministic floor matching.
These estimates do not assert the probabilistic comparison theorem. -/

set_option autoImplicit false
open scoped BigOperators
open Filter
namespace GinibreProducts
noncomputable section

lemma lambda_pos {K : ℕ} (hK : 0 < K) : 0 < lambda K := by
  unfold lambda
  positivity

lemma rho_pos {K : ℕ} (hK : 0 < K) : 0 < rho K := inv_pos.mpr (lambda_pos hK)

lemma tau_pos {K : ℕ} (hK : 0 < K) : 0 < tau K := by
  unfold tau
  positivity

lemma alpha_pos {K : ℕ} (hK : 0 < K) : 0 < alpha K := by
  unfold alpha
  positivity

lemma edgeScale_pos {N K : ℕ} (hN : 0 < N) (hK : 0 < K) : 0 < edgeScale N K := by
  unfold edgeScale
  exact mul_pos (alpha_pos hK) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)

@[simp] lemma lambda_one : lambda 1 = 4 := by norm_num [lambda]
@[simp] lemma rho_one : rho 1 = 1 / 4 := by norm_num [rho]
@[simp] lemma tau_one : tau 1 = 2 := by norm_num [tau]
@[simp] lemma alpha_one : alpha 1 = (4 : ℝ) ^ (1 / 3 : ℝ) := by norm_num [alpha]
@[simp] lemma matchRatio_one : matchRatio 1 = 1 := by
  unfold matchRatio
  exact div_self (ne_of_gt (alpha_pos (by decide : 0 < (1 : ℕ))))
@[simp] lemma matchedPower_one (n : ℕ) : matchedPower 1 n = n := by
  simp [matchedPower]
@[simp] lemma matchedPowers_one {s : ℕ} (n : Fin s → ℕ) : matchedPowers 1 n = n := by
  funext j
  exact matchedPower_one (n j)

lemma alpha_cube {K : ℕ} (hK : 0 < K) :
    (alpha K) ^ 3 = 2 * ((K : ℝ) + 1) / (K : ℝ) ^ 3 := by
  unfold alpha
  rw [div_pow]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

lemma alpha_le_alpha_one {K : ℕ} (hK : 0 < K) : alpha K ≤ alpha 1 := by
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hkpos : (0 : ℝ) < K := by positivity
  have hcube : alpha K ^ 3 ≤ alpha 1 ^ 3 := by
    rw [alpha_cube hK, alpha_cube (by decide : 0 < (1 : ℕ))]
    norm_num
    apply (div_le_iff₀ (pow_pos hkpos 3)).mpr
    have hp : (K : ℝ) ≤ (K : ℝ) ^ 3 := by
      simpa using pow_le_pow_right₀ hk (by decide : (1 : ℕ) ≤ 3)
    linarith
  exact le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0)
    (alpha_pos (by decide : 0 < (1 : ℕ))).le hcube

lemma one_le_matchRatio {K : ℕ} (hK : 0 < K) : 1 ≤ matchRatio K := by
  unfold matchRatio
  exact (one_le_div (alpha_pos hK)).mpr (alpha_le_alpha_one hK)

lemma matchRatio_pos {K : ℕ} (hK : 0 < K) : 0 < matchRatio K :=
  lt_of_lt_of_le zero_lt_one (one_le_matchRatio hK)

lemma matchedPower_le {K n : ℕ} (hK : 0 < K) :
    (matchedPower K n : ℝ) ≤ matchRatio K * n := by
  exact Nat.floor_le (mul_nonneg (matchRatio_pos hK).le (Nat.cast_nonneg n))

/-- Natural floor agrees with the manuscript's integer floor on the matching input. -/
lemma matchedPower_eq_int_floor {K n : ℕ} (hK : 0 < K) :
    (matchedPower K n : ℤ) = ⌊matchRatio K * (n : ℝ)⌋ := by
  exact Int.natCast_floor_eq_floor
    (mul_nonneg (matchRatio_pos hK).le (Nat.cast_nonneg n))

lemma matchedPower_error {K n : ℕ} (hK : 0 < K) :
    |(matchedPower K n : ℝ) - matchRatio K * n| < 1 := by
  unfold matchedPower
  have hnonneg := mul_nonneg (matchRatio_pos hK).le (Nat.cast_nonneg n)
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hnonneg))]
  have h := Nat.self_sub_floor_lt_one (matchRatio K * (n : ℝ))
  linarith

lemma le_matchedPower {K n : ℕ} (hK : 0 < K) : n ≤ matchedPower K n := by
  unfold matchedPower
  apply Nat.le_floor
  exact le_mul_of_one_le_left (Nat.cast_nonneg n) (one_le_matchRatio hK)

lemma matchedPower_pos {K n : ℕ} (hK : 0 < K) (hn : 0 < n) : 0 < matchedPower K n :=
  lt_of_lt_of_le hn (le_matchedPower hK)

lemma edgeScale_matchRatio {N K : ℕ} (hK : 0 < K) :
    matchRatio K * edgeScale N K = edgeScale N 1 := by
  unfold matchRatio edgeScale
  field_simp [(alpha_pos hK).ne']

/-- The normalized times differ by less than one unit of the Wishart scale. -/
lemma matchedPower_normalized_error {N K n : ℕ} (hN : 0 < N) (hK : 0 < K) :
    |(matchedPower K n : ℝ) / edgeScale N 1 - (n : ℝ) / edgeScale N K| <
      1 / edgeScale N 1 := by
  have hsK := edgeScale_pos hN hK
  have hs1 := edgeScale_pos hN (by decide : 0 < (1 : ℕ))
  have hid : (matchRatio K * (n : ℝ)) / edgeScale N 1 =
      (n : ℝ) / edgeScale N K := by
    apply (div_eq_div_iff hs1.ne' hsK.ne').mpr
    calc
      matchRatio K * (n : ℝ) * edgeScale N K =
          (n : ℝ) * (matchRatio K * edgeScale N K) := by ring
      _ = (n : ℝ) * edgeScale N 1 := by rw [edgeScale_matchRatio hK]
  calc
    _ = |(matchedPower K n : ℝ) - matchRatio K * (n : ℝ)| / edgeScale N 1 := by
      rw [← hid, ← sub_div, abs_div, abs_of_pos hs1]
    _ < 1 / edgeScale N 1 := div_lt_div_of_pos_right (matchedPower_error hK) hs1

lemma powerWindow_sum_bounds {s N K : ℕ} {ε M : ℝ} {n : Fin s → ℕ}
    (hN : 0 < N) (hK : 0 < K) (hw : powerWindow N K ε M n) :
    (s : ℝ) * ε * edgeScale N K ≤ ∑ j, (n j : ℝ) ∧
    (∑ j, (n j : ℝ)) ≤ (s : ℝ) * M * edgeScale N K := by
  have hscale := edgeScale_pos hN hK
  constructor
  · calc
      _ = ∑ _j : Fin s, ε * edgeScale N K := by simp [mul_assoc]
      _ ≤ ∑ j, (n j : ℝ) := Finset.sum_le_sum (fun j _ => (le_div_iff₀ hscale).mp (hw j).2.1)
  · calc
      _ ≤ ∑ _j : Fin s, M * edgeScale N K := Finset.sum_le_sum (fun j _ => (div_le_iff₀ hscale).mp (hw j).2.2)
      _ = _ := by simp [mul_assoc]

end
end GinibreProducts


