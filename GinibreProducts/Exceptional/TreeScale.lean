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
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ha : 0 < edgeScale N K := edgeScale_pos hN hK
  have hratio : 0 ≤ (n : ℝ) / edgeScale N K := (div_pos hnr ha).le
  have hpower :
      (((n : ℝ) / edgeScale N K) ^ (3 / 2 : ℝ)) ^ 2 =
        ((n : ℝ) / edgeScale N K) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hratio]
    norm_num
  have hroot :
      (Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * n))) ^ 2 =
        ((K : ℝ) + 1) / (2 * Real.pi * K * n) := by
    exact Real.sq_sqrt (by positivity)
  have hpiroot : (Real.sqrt Real.pi) ^ 2 = Real.pi :=
    Real.sq_sqrt Real.pi_nonneg
  have hleft_nonneg :
      0 ≤ (N : ℝ) * Real.sqrt (((K : ℝ) + 1) /
          (2 * Real.pi * K * n)) / ((K : ℝ) * n) := by positivity
  have hright_nonneg :
      0 ≤ 1 / (2 * Real.sqrt Real.pi *
        (((n : ℝ) / edgeScale N K) ^ (3 / 2 : ℝ))) := by positivity
  have hsq :
      ((N : ℝ) * Real.sqrt (((K : ℝ) + 1) /
        (2 * Real.pi * K * n)) / ((K : ℝ) * n)) ^ 2 =
      (1 / (2 * Real.sqrt Real.pi *
        (((n : ℝ) / edgeScale N K) ^ (3 / 2 : ℝ)))) ^ 2 := by
    rw [div_pow, mul_pow, hroot, div_pow, one_pow]
    simp only [mul_pow]
    rw [hpiroot, hpower, div_pow, edgeScale_cube hK]
    field_simp
  nlinarith

end
end GinibreProducts
