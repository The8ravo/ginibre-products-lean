import GinibreProducts.Series.BivariateChain
import GinibreProducts.Estimates.Stirling

/-!
# Uniform asymptotic for the singular chain coefficient

This is the coefficient `b_{K,m} = [z^m] z F_K(z)^K`.  The leading factor is
kept in a form that directly exposes the binomial Stirling correction.  All
error bounds hold for every positive factor count `K` and coefficient index
`m`.
-/

set_option autoImplicit false

namespace GinibreProducts
noncomputable section

def normalizedBCoefficient (K m : ℕ) : ℝ :=
  rho K ^ m * fussCatalanBCoefficient (R := ℝ) K m

def bCoefficientLeading (K m : ℕ) : ℝ :=
  (K : ℝ) /
      (((K : ℝ) + 1) * ((((K + 1) * m : ℕ) : ℝ))) *
    Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * m))

lemma bCoefficientLeading_pos {K m : ℕ} (hK : 0 < K) (hm : 0 < m) :
    0 < bCoefficientLeading K m := by
  unfold bCoefficientLeading
  positivity

/-- Exact factorization into the universal Stirling correction and a finite
denominator correction. -/
theorem normalizedBCoefficient_eq_stirling {K m : ℕ}
    (hK : 0 < K) (hm : 0 < m) :
    normalizedBCoefficient K m =
      bCoefficientLeading K m *
        (((((K + 1) * m : ℕ) : ℝ)) /
          (((K + 1) * m - 1 : ℕ) : ℝ)) *
        binomialStirlingCorrection K m := by
  let T : ℕ := (K + 1) * m
  have hT : 0 < T := Nat.mul_pos (Nat.succ_pos K) hm
  have hTtwo : 2 ≤ T := by
    dsimp [T]
    nlinarith [Nat.mul_le_mul_right m (Nat.succ_le_iff.mpr hK)]
  have hTsub : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ T)]
    norm_num
  have hTsubpos : 0 < ((T - 1 : ℕ) : ℝ) := by
    exact Nat.cast_pos.mpr (by omega : 0 < T - 1)
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hLam : lambda K ≠ 0 := (lambda_pos hK).ne'
  have hcancel : rho K ^ m * lambda K ^ m = 1 := by
    unfold rho
    rw [inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero m hLam)
  unfold normalizedBCoefficient
  rw [fussCatalanBCoefficient_closed (R := ℝ) K m hK hm,
    choose_eq_stirlingMain_mul_correction hK hm,
    binomialStirlingMain_eq hK hm]
  unfold bCoefficientLeading
  change rho K ^ m *
    ((K : ℝ) / (((K : ℝ) + 1) * ((T - 1 : ℕ) : ℝ)) *
      (lambda K ^ m *
        Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * m)) *
        binomialStirlingCorrection K m)) = _
  rw [hTsub]
  have hTsubne : (T : ℝ) - 1 ≠ 0 := by linarith
  have hTne : (T : ℝ) ≠ 0 := hTpos.ne'
  have hKp : (K : ℝ) + 1 ≠ 0 := by positivity
  have hreorder : rho K ^ m *
      ((K : ℝ) / (((K : ℝ) + 1) * ((T : ℝ) - 1)) *
        (lambda K ^ m *
          Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * m)) *
          binomialStirlingCorrection K m)) =
      (rho K ^ m * lambda K ^ m) *
        ((K : ℝ) / (((K : ℝ) + 1) * ((T : ℝ) - 1)) *
          Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * m)) *
          binomialStirlingCorrection K m) := by ring
  rw [hreorder, hcancel]
  field_simp [hTsubne, hTne, hKp]

/-- A single absolute relative-error constant, independent of `K`. -/
theorem normalizedBCoefficient_relative_error {K m : ℕ}
    (hK : 0 < K) (hm : 0 < m) :
    |normalizedBCoefficient K m / bCoefficientLeading K m - 1| ≤
      2 / (m : ℝ) := by
  let T : ℝ := (((K + 1) * m : ℕ) : ℝ)
  let d : ℝ := T / (T - 1)
  let q : ℝ := binomialStirlingCorrection K m
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmone : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hTge : 2 * (m : ℝ) ≤ T := by
    dsimp [T]
    exact_mod_cast (Nat.mul_le_mul_right m (by omega : 2 ≤ K + 1))
  have hTtwo : 2 ≤ T := by nlinarith
  have hcastsub : ((((K + 1) * m - 1 : ℕ) : ℝ)) = T - 1 := by
    dsimp [T]
    rw [Nat.cast_sub (Nat.succ_le_iff.mpr
      (Nat.mul_pos (Nat.succ_pos K) hm))]
    norm_num
  have hTsubpos : 0 < T - 1 := by linarith
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hd2 : d ≤ 2 := by
    dsimp [d]
    apply (div_le_iff₀ hTsubpos).mpr
    linarith
  have hTsubm : (m : ℝ) ≤ T - 1 := by
    linarith
  have hrecip : 1 / (T - 1) ≤ 1 / (m : ℝ) :=
    one_div_le_one_div_of_le hmR hTsubm
  have hdsub : |d - 1| = 1 / (T - 1) := by
    have hdge : 1 ≤ d := by
      dsimp [d]
      exact (one_le_div hTsubpos).mpr (by linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ d - 1)]
    dsimp [d]
    field_simp [hTsubpos.ne']
    <;> ring
  have hq : |q - 1| ≤ 1 / (3 * (m : ℝ)) :=
    binomialStirlingCorrection_error hK hm
  have hratio : |d * q - 1| ≤ 2 / (m : ℝ) := by
    have hqnonneg : 0 ≤ |q - 1| := abs_nonneg _
    calc
      |d * q - 1| = |d * (q - 1) + (d - 1)| := by ring
      _ ≤ |d * (q - 1)| + |d - 1| := abs_add_le _ _
      _ = d * |q - 1| + 1 / (T - 1) := by
        rw [abs_mul, abs_of_nonneg hd0, hdsub]
      _ ≤ 2 * (1 / (3 * (m : ℝ))) + 1 / (m : ℝ) := by
        apply add_le_add _ hrecip
        exact (mul_le_mul_of_nonneg_left hq hd0).trans
          (mul_le_mul_of_nonneg_right hd2 (by positivity))
      _ ≤ 2 / (m : ℝ) := by
        have hmne : (m : ℝ) ≠ 0 := hmR.ne'
        field_simp [hmne]
        nlinarith
  have hlead : bCoefficientLeading K m ≠ 0 :=
    (bCoefficientLeading_pos hK hm).ne'
  rw [normalizedBCoefficient_eq_stirling hK hm]
  rw [hcastsub]
  change |bCoefficientLeading K m * d * q / bCoefficientLeading K m - 1| ≤
    2 / (m : ℝ)
  have hcancel : bCoefficientLeading K m * d * q /
      bCoefficientLeading K m = d * q := by
    field_simp [hlead]
  rw [hcancel]
  exact hratio

end
end GinibreProducts
