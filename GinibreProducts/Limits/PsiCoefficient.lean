import GinibreProducts.Limits.SingularProductAsymptotic
import GinibreProducts.Series.ChainCriticalMass

/-! The genuine positive singular coefficient, including its zero axis. -/

set_option autoImplicit false

namespace GinibreProducts.Limits
noncomputable section

def normalizedPsiCoefficient (K x y : ℕ) : ℝ :=
  bivariateWeightedTerm (rho K) (bivariateFussPsi K) (x, y)

theorem normalizedPsiCoefficient_eq (K x y : ℕ) :
    normalizedPsiCoefficient K x y =
      if y = 0 then 0 else normalizedBCoefficient K (x + y) := by
  unfold normalizedPsiCoefficient bivariateWeightedTerm
  rw [bivariateFussPsi_coeff]
  split_ifs <;> simp only [normalizedBCoefficient, mul_comm, mul_zero]

theorem normalizedPsiCoefficient_nonneg {K : ℕ} (hK : 0 < K) (x y : ℕ) :
    0 ≤ normalizedPsiCoefficient K x y := by
  rw [normalizedPsiCoefficient_eq]
  split
  · exact le_rfl
  · exact normalizedBCoefficient_nonneg_all hK _

theorem normalizedPsiCoefficient_le {K : ℕ} (hK : 0 < K) (x y : ℕ) :
    normalizedPsiCoefficient K x y ≤ 12 * bCoefficientPrefactor K * sideWeight (x + y) := by
  rw [normalizedPsiCoefficient_eq]
  split
  · exact mul_nonneg (mul_nonneg (by norm_num) (bCoefficientPrefactor_pos hK).le)
      (sideWeight_nonneg _)
  · exact normalizedBCoefficient_le_prefactor_sideWeight hK _

/-- A bounded added shift changes the singular weight by its relative size.
This is uniform on the positive residual interior. -/
theorem sideWeight_add_error (u d : ℕ) (hdu : d ≤ u + 1) :
    |sideWeight u - sideWeight (u + d)| ≤
      (3 * (d : ℝ) / ((u : ℝ) + 1)) * sideWeight (u + d) := by
  have hu : 0 < (u : ℝ) + 1 := by positivity
  have ht : 0 < ((u + d : ℕ) : ℝ) + 1 := by positivity
  let ε : ℝ := (d : ℝ) / ((u : ℝ) + 1)
  let q : ℝ := (((u + d : ℕ) : ℝ) + 1) / ((u : ℝ) + 1)
  have hε0 : 0 ≤ ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    apply (div_le_one hu).mpr
    exact_mod_cast hdu
  have hq : q = 1 + ε := by
    dsimp [q, ε]
    push_cast
    field_simp [hu.ne']
    <;> ring
  have hqge : 1 ≤ q := by rw [hq]; linarith
  have hPow : q ^ (3 / 2 : ℝ) ≤ 1 + 3 * ε := by
    have hSq : q ^ 2 ≤ 1 + 3 * ε := by rw [hq]; nlinarith
    have h := Real.rpow_le_rpow_of_exponent_le hqge (by norm_num : (3 / 2 : ℝ) ≤ 2)
    rw [Real.rpow_two] at h
    exact h.trans hSq
  have hIdentity : sideWeight u = q ^ (3 / 2 : ℝ) * sideWeight (u + d) := by
    dsimp [q, sideWeight]
    rw [Real.div_rpow ht.le hu.le]
    simp only [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num,
      Real.rpow_neg hu.le, Real.rpow_neg ht.le]
    field_simp [(Real.rpow_pos_of_pos hu (3 / 2 : ℝ)).ne',
      (Real.rpow_pos_of_pos ht (3 / 2 : ℝ)).ne']
  have hUpper : sideWeight u ≤ (1 + 3 * ε) * sideWeight (u + d) := by
    rw [hIdentity]
    exact mul_le_mul_of_nonneg_right hPow (sideWeight_nonneg _)
  have hLower : sideWeight (u + d) ≤ sideWeight u := sideWeight_antitone (Nat.le_add_right _ _)
  rw [abs_of_nonneg (sub_nonneg.mpr hLower)]
  dsimp [ε] at hUpper
  calc
    sideWeight u - sideWeight (u + d) ≤
        (1 + 3 * ((d : ℝ) / ((u : ℝ) + 1))) * sideWeight (u + d) -
          sideWeight (u + d) := sub_le_sub_right hUpper _
    _ = _ := by ring

/-- On a positive two-side interior, every shift in a fixed square has one
common relative coefficient error.  Its constant is independent of `K`. -/
theorem normalizedPsiCoefficient_shift_error {K L M x y i j : ℕ}
    (hK : 0 < K) (hL : 0 < L) (hML : 2 * M ≤ L)
    (hx : L + M ≤ x) (hy : L + M ≤ y) (hi : i ≤ M) (hj : j ≤ M) :
    |normalizedPsiCoefficient K (x - i) (y - j) -
      bCoefficientPrefactor K * sideWeight (x + y)| ≤
        ((44 + 6 * (M : ℝ)) / (L : ℝ)) *
          (bCoefficientPrefactor K * sideWeight (x + y)) := by
  let u : ℕ := x - i + (y - j)
  let d : ℕ := i + j
  have hTotal : u + d = x + y := by dsimp [u, d]; omega
  have hu : L ≤ u := by dsimp [u]; omega
  have hu0 : 0 < u := hL.trans_le hu
  have hd : d ≤ 2 * M := by dsimp [d]; omega
  have hdu : d ≤ u + 1 := by omega
  have hy0 : y - j ≠ 0 := by omega
  have hB : 0 ≤ bCoefficientPrefactor K := (bCoefficientPrefactor_pos hK).le
  have hW : 0 ≤ sideWeight (x + y) := sideWeight_nonneg _
  have hCoeff : |normalizedPsiCoefficient K (x - i) (y - j) -
      bCoefficientPrefactor K * sideWeight u| ≤
        (11 / (u : ℝ)) * (bCoefficientPrefactor K * sideWeight u) := by
    rw [normalizedPsiCoefficient_eq, if_neg hy0]
    exact normalizedBCoefficient_sideWeight_error hK hu0
  have hWu : sideWeight u ≤ 4 * sideWeight (x + y) :=
    sideWeight_le_four_mul (by omega)
  have hInv : 1 / (u : ℝ) ≤ 1 / (L : ℝ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr hL) (Nat.cast_le.mpr hu)
  have hEleven : 11 / (u : ℝ) ≤ 11 / (L : ℝ) := by
    simpa only [div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_left hInv (by norm_num : (0 : ℝ) ≤ 11)
  have hFirst : |normalizedPsiCoefficient K (x - i) (y - j) -
      bCoefficientPrefactor K * sideWeight u| ≤
        (44 / (L : ℝ)) * (bCoefficientPrefactor K * sideWeight (x + y)) := by
    apply hCoeff.trans
    calc
      _ ≤ (11 / (L : ℝ)) * (bCoefficientPrefactor K * (4 * sideWeight (x + y))) :=
        mul_le_mul hEleven (mul_le_mul_of_nonneg_left hWu hB)
          (mul_nonneg hB (sideWeight_nonneg _)) (by positivity)
      _ = _ := by ring
  have hRatio : (3 * (d : ℝ) / ((u : ℝ) + 1)) ≤ 6 * (M : ℝ) / (L : ℝ) := by
    apply (div_le_div_iff₀ (by positivity : 0 < (u : ℝ) + 1) (Nat.cast_pos.mpr hL)).mpr
    have hNum : 3 * (d : ℝ) ≤ 6 * (M : ℝ) := by exact_mod_cast (by omega : 3 * d ≤ 6 * M)
    have hDen : (L : ℝ) ≤ (u : ℝ) + 1 := by exact_mod_cast (by omega : L ≤ u + 1)
    exact mul_le_mul hNum hDen (Nat.cast_nonneg L) (by positivity)
  have hShift : |bCoefficientPrefactor K * (sideWeight u - sideWeight (x + y))| ≤
      (6 * (M : ℝ) / (L : ℝ)) * (bCoefficientPrefactor K * sideWeight (x + y)) := by
    rw [abs_mul, abs_of_nonneg hB]
    have h := sideWeight_add_error u d hdu
    rw [hTotal] at h
    have h' := mul_le_mul_of_nonneg_right hRatio hW
    have h'' := mul_le_mul_of_nonneg_left (h.trans h') hB
    exact h''.trans_eq (by ring)
  have hSplit : normalizedPsiCoefficient K (x - i) (y - j) -
      bCoefficientPrefactor K * sideWeight (x + y) =
        (normalizedPsiCoefficient K (x - i) (y - j) - bCoefficientPrefactor K * sideWeight u) +
          bCoefficientPrefactor K * (sideWeight u - sideWeight (x + y)) := by ring
  rw [hSplit]
  calc
    _ ≤ |normalizedPsiCoefficient K (x - i) (y - j) - bCoefficientPrefactor K * sideWeight u| +
        |bCoefficientPrefactor K * (sideWeight u - sideWeight (x + y))| := abs_add_le _ _
    _ ≤ (44 / (L : ℝ)) * (bCoefficientPrefactor K * sideWeight (x + y)) +
        (6 * (M : ℝ) / (L : ℝ)) * (bCoefficientPrefactor K * sideWeight (x + y)) :=
      add_le_add hFirst hShift
    _ = _ := by ring

end
end GinibreProducts.Limits
