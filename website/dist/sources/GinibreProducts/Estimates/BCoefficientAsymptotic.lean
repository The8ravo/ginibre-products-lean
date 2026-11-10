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
  have hden : 1 < (K + 1) * m :=
    (show 1 < K + 1 by omega).trans_le (Nat.le_mul_of_pos_right _ hm)
  have hsub : 0 < (((K + 1) * m - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hden
  unfold normalizedBCoefficient bCoefficientLeading rho
  rw [fussCatalanBCoefficient_closed (R := ℝ) K m hK hm,
    choose_eq_stirlingMain_mul_correction hK hm, binomialStirlingMain_eq hK hm, inv_pow]
  field_simp [(lambda_pos hK).ne', hsub.ne']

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
  have hrecip : 1 / (T - 1) ≤ 1 / (m : ℝ) :=
    one_div_le_one_div_of_le hmR (by linarith)
  have hdsub : |d - 1| = 1 / (T - 1) := by
    have hdif : d - 1 = 1 / (T - 1) := by
      dsimp only [d]
      field_simp [hTsubpos.ne']
      ring
    rw [hdif, abs_of_nonneg (by positivity)]
  have hq : |q - 1| ≤ 1 / (3 * (m : ℝ)) :=
    binomialStirlingCorrection_error hK hm
  have hratio : |d * q - 1| ≤ 2 / (m : ℝ) := by
    calc
      |d * q - 1| = |d * (q - 1) + (d - 1)| := by ring
      _ ≤ |d * (q - 1)| + |d - 1| := abs_add_le _ _
      _ = d * |q - 1| + 1 / (T - 1) := by
        rw [abs_mul, abs_of_nonneg hd0, hdsub]
      _ ≤ 2 * (1 / (3 * (m : ℝ))) + 1 / (m : ℝ) := by
        exact add_le_add (mul_le_mul hd2 hq (abs_nonneg _) (by norm_num)) hrecip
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
