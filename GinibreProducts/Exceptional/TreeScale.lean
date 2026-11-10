import GinibreProducts.Model.ScaleAsymptotics

/-! The exact normalization that appears in the tree contribution. -/

set_option autoImplicit false

namespace GinibreProducts
noncomputable section

/-- The tree prefactor is exactly the critical `n / edgeScale` power. -/
theorem tree_prefactor_eq_critical_scale {N K n : ℕ}
    (hN : 0 < N) (hK : 0 < K) (hn : 0 < n) :
    (N : ℝ) * Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * n)) /
        ((K : ℝ) * n) =
      1 / (2 * Real.sqrt Real.pi *
        (((n : ℝ) / edgeScale N K) ^ (3 / 2 : ℝ))) := by
  have ha := edgeScale_pos hN hK
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  have hratio : 0 ≤ (n : ℝ) / edgeScale N K := by positivity
  have hpower : (((n : ℝ) / edgeScale N K) ^ (3 / 2 : ℝ)) ^ 2 =
      ((n : ℝ) / edgeScale N K) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hratio]
    norm_num
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), div_pow, one_pow]
  simp only [mul_pow]
  rw [Real.sq_sqrt Real.pi_nonneg, hpower, div_pow, edgeScale_cube hK]
  field_simp

end
end GinibreProducts
