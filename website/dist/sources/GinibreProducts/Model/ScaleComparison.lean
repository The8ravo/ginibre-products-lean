import GinibreProducts.Model.ScaleAsymptotics
import Mathlib.Analysis.Real.Sqrt

/-!
# Comparing the dimension ratio and the edge scale

For positive matrix dimension and factor count, this file proves the exact
cubic relation and the numerical two-sided estimate used to compare powers of
`(K+1)/N` with powers of the edge scale.
-/

set_option autoImplicit false

namespace GinibreProducts
noncomputable section

/-- Exact algebraic relation behind the uniform scale comparison. -/
lemma factorRatio_sq_mul_edgeScale_cube {N K : ℕ} (hN : 0 < N) (hK : 0 < K) :
    ((((K : ℝ) + 1) / (N : ℝ)) ^ 2) * edgeScale N K ^ 3 =
      2 * (((K : ℝ) + 1) / (K : ℝ)) ^ 3 := by
  rw [edgeScale_cube hK]
  have hn : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hk : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  field_simp

/-- Positivity of `K` bounds the ratio entering the cubic relation. -/
lemma one_le_factorSuccessorRatio_le_two {K : ℕ} (hK : 0 < K) :
    1 ≤ ((K : ℝ) + 1) / (K : ℝ) ∧
      ((K : ℝ) + 1) / (K : ℝ) ≤ 2 := by
  have hk : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hk1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  constructor
  · apply (le_div_iff₀ hk).mpr
    linarith
  · apply (div_le_iff₀ hk).mpr
    linarith

/-- The dimension ratio multiplied by the three-halves power of the edge scale
lies between the fixed constants `sqrt 2` and `4`. -/
lemma factorRatio_mul_edgeScale_threeHalves_bounds {N K : ℕ}
    (hN : 0 < N) (hK : 0 < K) :
    Real.sqrt 2 ≤ (((K : ℝ) + 1) / (N : ℝ)) * edgeScale N K ^ (3 / 2 : ℝ) ∧
      (((K : ℝ) + 1) / (N : ℝ)) * edgeScale N K ^ (3 / 2 : ℝ) ≤ 4 := by
  have ha := edgeScale_pos hN hK
  have hb : 0 < ((K : ℝ) + 1) / (N : ℝ) := by positivity
  have hr : 0 ≤ (((K : ℝ) + 1) / (N : ℝ)) *
      edgeScale N K ^ (3 / 2 : ℝ) :=
    (mul_pos hb (Real.rpow_pos_of_pos ha _)).le
  have hpow : (edgeScale N K ^ (3 / 2 : ℝ)) ^ 2 = edgeScale N K ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    norm_num
  have heq : ((((K : ℝ) + 1) / (N : ℝ)) *
      edgeScale N K ^ (3 / 2 : ℝ)) ^ 2 =
      2 * (((K : ℝ) + 1) / (K : ℝ)) ^ 3 := by
    rw [mul_pow, hpow, factorRatio_sq_mul_edgeScale_cube hN hK]
  obtain ⟨h₁, h₂⟩ := one_le_factorSuccessorRatio_le_two hK
  have hlow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h₁ 3
  have hhigh := pow_le_pow_left₀ (le_trans (by norm_num : (0 : ℝ) ≤ 1) h₁) h₂ 3
  constructor
  · apply (sq_le_sq₀ (Real.sqrt_nonneg 2) hr).mp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), heq]
    norm_num at hlow
    linarith
  · apply (sq_le_sq₀ hr (by norm_num : (0 : ℝ) ≤ 4)).mp
    rw [heq]
    norm_num at hhigh ⊢
    linarith

/-- The exact two-sided scale estimate from the formalization plan. -/
theorem factorRatio_edgeScale_bounds {N K : ℕ} (hN : 0 < N) (hK : 0 < K) :
    Real.sqrt 2 * edgeScale N K ^ (-3 / 2 : ℝ) ≤
        ((K : ℝ) + 1) / (N : ℝ) ∧
      ((K : ℝ) + 1) / (N : ℝ) ≤
        4 * edgeScale N K ^ (-3 / 2 : ℝ) := by
  have ha := edgeScale_pos hN hK
  have ht : 0 ≤ edgeScale N K ^ (-3 / 2 : ℝ) := (Real.rpow_pos_of_pos ha _).le
  have hinv : edgeScale N K ^ (3 / 2 : ℝ) *
      edgeScale N K ^ (-3 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add ha]
    norm_num
  have hid : ((((K : ℝ) + 1) / (N : ℝ)) * edgeScale N K ^ (3 / 2 : ℝ)) *
      edgeScale N K ^ (-3 / 2 : ℝ) = ((K : ℝ) + 1) / (N : ℝ) := by
    rw [mul_assoc, hinv, mul_one]
  obtain ⟨hlo, hhi⟩ := factorRatio_mul_edgeScale_threeHalves_bounds hN hK
  constructor
  · calc
      _ ≤ ((((K : ℝ) + 1) / (N : ℝ)) * edgeScale N K ^ (3 / 2 : ℝ)) *
          edgeScale N K ^ (-3 / 2 : ℝ) := mul_le_mul_of_nonneg_right hlo ht
      _ = _ := hid
  · calc
      _ = ((((K : ℝ) + 1) / (N : ℝ)) * edgeScale N K ^ (3 / 2 : ℝ)) *
          edgeScale N K ^ (-3 / 2 : ℝ) := hid.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hhi ht

end
end GinibreProducts
