import GinibreProducts.Model.Scales
import GinibreProducts.Decorations.CubicMass
import GinibreProducts.Estimates.BCoefficientAsymptotic

/-!
# Exact trivalent normalization

This file proves the algebraic cancellation of the chain asymptotic prefactor,
local cubic color mass, and edge scale. The color-sum corollary concerns the
independent local choices proved in `Decorations.CubicMass`; identifying graph
decorations with those choices remains a separate combinatorial theorem.
-/

set_option autoImplicit false
open scoped BigOperators
namespace GinibreProducts
noncomputable section

/-- The scalar `b_K` in the singular chain coefficient asymptotic. -/
def bCoefficientPrefactor (K : ℕ) : ℝ :=
  Real.sqrt (K : ℝ) /
    (Real.sqrt (2 * Real.pi) * ((K : ℝ) + 1) ^ (3 / 2 : ℝ))

lemma bCoefficientPrefactor_pos {K : ℕ} (hK : 0 < K) :
    0 < bCoefficientPrefactor K := by
  unfold bCoefficientPrefactor
  positivity

lemma rpow_threeHalves_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

lemma bCoefficientPrefactor_sq {K : ℕ} (hK : 0 < K) :
    bCoefficientPrefactor K ^ 2 =
      (K : ℝ) / (2 * Real.pi * ((K : ℝ) + 1) ^ 3) := by
  unfold bCoefficientPrefactor
  rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K),
    Real.sq_sqrt (by positivity), rpow_threeHalves_sq (by positivity)]

/-- The coefficient asymptotic's verified leading term is exactly `b_K m^-3/2`.
Thus the scalar used below is connected to the actual singular-chain coefficient
interface, rather than introduced as a separate analytic assumption. -/
lemma bCoefficientLeading_eq_prefactor {K m : ℕ} (hK : 0 < K) (hm : 0 < m) :
    bCoefficientLeading K m = bCoefficientPrefactor K * (m : ℝ) ^ (-3 / 2 : ℝ) := by
  have hk : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hleft : 0 ≤ bCoefficientLeading K m := (bCoefficientLeading_pos hK hm).le
  have hright : 0 ≤ bCoefficientPrefactor K * (m : ℝ) ^ (-3 / 2 : ℝ) :=
    mul_nonneg (bCoefficientPrefactor_pos hK).le (Real.rpow_nonneg hmR.le _)
  apply (sq_eq_sq₀ hleft hright).mp
  have hleadSq : bCoefficientLeading K m ^ 2 =
      (K : ℝ) / (2 * Real.pi * ((K : ℝ) + 1) ^ 3 * (m : ℝ) ^ 3) := by
    unfold bCoefficientLeading
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    push_cast
    field_simp [hk.ne', hmR.ne', hk1.ne', Real.pi_ne_zero]
    <;> ring
  have hmPow : ((m : ℝ) ^ (-3 / 2 : ℝ)) ^ 2 = ((m : ℝ) ^ 3)⁻¹ := by
    rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring,
      Real.rpow_neg hmR.le, inv_pow, rpow_threeHalves_sq hmR.le]
  have hrightSq : (bCoefficientPrefactor K * (m : ℝ) ^ (-3 / 2 : ℝ)) ^ 2 =
      (K : ℝ) / (2 * Real.pi * ((K : ℝ) + 1) ^ 3 * (m : ℝ) ^ 3) := by
    rw [mul_pow, bCoefficientPrefactor_sq hK, hmPow]
    field_simp [hk.ne', hmR.ne', hk1.ne', Real.pi_ne_zero]
    <;> ring
  rw [hleadSq, hrightSq]

lemma bCoefficientPrefactor_eq_leading_one {K : ℕ} (hK : 0 < K) :
    bCoefficientPrefactor K = bCoefficientLeading K 1 := by
  rw [bCoefficientLeading_eq_prefactor hK (by decide : 0 < (1 : ℕ))]
  simp

/-- Cancellation for one unit of positive defect. -/
lemma trivalent_cancellation_one {K : ℕ} (hK : 0 < K) :
    bCoefficientPrefactor K ^ 3 * (((K : ℝ) + 1) ^ 2 / 2) ^ 2 *
      alpha K ^ (3 / 2 : ℝ) = (8 * Real.pi ^ (3 / 2 : ℝ))⁻¹ := by
  have hleft : 0 ≤ bCoefficientPrefactor K ^ 3 * (((K : ℝ) + 1) ^ 2 / 2) ^ 2 *
      alpha K ^ (3 / 2 : ℝ) := by
    exact (mul_pos (mul_pos (pow_pos (bCoefficientPrefactor_pos hK) 3)
      (pow_pos (by positivity) 2)) (Real.rpow_pos_of_pos (alpha_pos hK) _)).le
  have hright : 0 ≤ (8 * Real.pi ^ (3 / 2 : ℝ))⁻¹ := by positivity
  apply (sq_eq_sq₀ hleft hright).mp
  have hb6 : bCoefficientPrefactor K ^ 6 =
      ((K : ℝ) / (2 * Real.pi * ((K : ℝ) + 1) ^ 3)) ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, bCoefficientPrefactor_sq hK]
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  norm_num only [Nat.reduceMul]
  rw [hb6, rpow_threeHalves_sq (alpha_pos hK).le, alpha_cube hK,
    inv_pow, mul_pow, rpow_threeHalves_sq Real.pi_pos.le]
  have hk : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  have hk1 : (K : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk, hk1, Real.pi_ne_zero]
  <;> ring

/-- The manuscript's exact trivalent cancellation for every natural defect. -/
theorem trivalent_cancellation {K : ℕ} (hK : 0 < K) (h : ℕ) :
    bCoefficientPrefactor K ^ (3 * h) * (((K : ℝ) + 1) ^ 2 / 2) ^ (2 * h) *
      alpha K ^ (3 * (h : ℝ) / 2) =
        ((8 * Real.pi ^ (3 / 2 : ℝ))⁻¹) ^ h := by
  have halpha : alpha K ^ (3 * (h : ℝ) / 2) = (alpha K ^ (3 / 2 : ℝ)) ^ h := by
    rw [← Real.rpow_mul_natCast (alpha_pos hK).le]
    congr 1
    ring
  rw [halpha, pow_mul, pow_mul, ← mul_pow, ← mul_pow, trivalent_cancellation_one hK]

/-- Equivalent notation with the real negative power used in the paper. -/
theorem trivalent_cancellation_rpow {K : ℕ} (hK : 0 < K) (h : ℕ) :
    bCoefficientPrefactor K ^ (3 * h) * (((K : ℝ) + 1) ^ 2 / 2) ^ (2 * h) *
      alpha K ^ (3 * (h : ℝ) / 2) =
        (8 * Real.pi ^ (3 / 2 : ℝ)) ^ (-(h : ℝ)) := by
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow]
  exact trivalent_cancellation hK h

lemma edgeScale_threeHalves {N K : ℕ} (hN : 0 < N) (hK : 0 < K) :
    edgeScale N K ^ (3 / 2 : ℝ) = alpha K ^ (3 / 2 : ℝ) * (N : ℝ) := by
  unfold edgeScale
  rw [Real.mul_rpow (alpha_pos hK).le (Real.rpow_nonneg (Nat.cast_nonneg N) _),
    ← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num

/-- The dimension and the `N^(2/3)` part of the edge scale also cancel exactly. -/
theorem trivalent_dimensional_cancellation {N K : ℕ}
    (hN : 0 < N) (hK : 0 < K) (h : ℕ) :
    (N : ℝ)⁻¹ ^ h * edgeScale N K ^ (3 * (h : ℝ) / 2) *
      bCoefficientPrefactor K ^ (3 * h) * (((K : ℝ) + 1) ^ 2 / 2) ^ (2 * h) =
        ((8 * Real.pi ^ (3 / 2 : ℝ))⁻¹) ^ h := by
  have hbase : (N : ℝ)⁻¹ * edgeScale N K ^ (3 / 2 : ℝ) *
      bCoefficientPrefactor K ^ 3 * (((K : ℝ) + 1) ^ 2 / 2) ^ 2 =
        (8 * Real.pi ^ (3 / 2 : ℝ))⁻¹ := by
    rw [edgeScale_threeHalves hN hK]
    have hne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    calc
      _ = bCoefficientPrefactor K ^ 3 * (((K : ℝ) + 1) ^ 2 / 2) ^ 2 *
          alpha K ^ (3 / 2 : ℝ) := by field_simp [hne]
      _ = _ := trivalent_cancellation_one hK
  have halpha : edgeScale N K ^ (3 * (h : ℝ) / 2) =
      (edgeScale N K ^ (3 / 2 : ℝ)) ^ h := by
    rw [← Real.rpow_mul_natCast (edgeScale_pos hN hK).le]
    congr 1
    ring
  rw [halpha, pow_mul, pow_mul, ← mul_pow, ← mul_pow, ← mul_pow, hbase]

/-- The complete leading normalization in the negative-power notation of the
fixed-graph theorem. -/
theorem trivalent_dimensional_cancellation_rpow {N K : ℕ}
    (hN : 0 < N) (hK : 0 < K) (h : ℕ) :
    (N : ℝ) ^ (-(h : ℝ)) * edgeScale N K ^ (3 * (h : ℝ) / 2) *
      bCoefficientPrefactor K ^ (3 * h) * (((K : ℝ) + 1) ^ 2 / 2) ^ (2 * h) =
        (8 * Real.pi ^ (3 / 2 : ℝ)) ^ (-(h : ℝ)) := by
  rw [Real.rpow_neg (Nat.cast_nonneg N), Real.rpow_natCast, ← inv_pow,
    Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow]
  exact trivalent_dimensional_cancellation hN hK h

/-- Cancellation after summing the verified independent cubic local colors. -/
theorem trivalent_local_color_cancellation {V : Type*} [Fintype V] [DecidableEq V]
    {K h : ℕ} (hK : 0 < K) (hV : Fintype.card V = 2 * h) :
    bCoefficientPrefactor K ^ (3 * h) *
      (∑ colors : V → Fin (K + 1),
        ∏ v : V, Decorations.cubicVertexColorWeight K (colors v).val) *
      alpha K ^ (3 * (h : ℝ) / 2) =
        ((8 * Real.pi ^ (3 / 2 : ℝ))⁻¹) ^ h := by
  rw [Decorations.cubic_color_mass K hK, hV]
  exact trivalent_cancellation hK h

end
end GinibreProducts
