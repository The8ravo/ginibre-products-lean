import GinibreProducts.Limits.WeightedErrors
import GinibreProducts.Main.TrivalentScaling
import GinibreProducts.Estimates.Convolution

/-!
# Uniform finite products of genuine singular chain coefficients

The actual normalized coefficient has relative error at most `2/m`, uniformly
in `K`.  On a graph interior where every edge total is at least `M`, the product
therefore has the common relative modulus `(1+2/M)^E-1`.  This modulus has no
terminal-color or decoration parameter.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits
noncomputable section

theorem normalizedBCoefficient_nonneg {K m : ℕ} (hK : 0 < K) (hm : 0 < m) :
    0 ≤ normalizedBCoefficient K m := by
  have hb := bivariateFussPsi_nonnegative (R := ℝ) K 0 m
  rw [bivariateFussPsi_coeff] at hb
  have hb0 : 0 ≤ fussCatalanBCoefficient (R := ℝ) K m := by
    simpa only [Nat.ne_of_gt hm, if_false, zero_add] using hb
  exact mul_nonneg (pow_nonneg (rho_pos hK).le _) hb0

/-- Relative-error notation is converted to a weighted absolute error without
losing its leading positive coefficient. -/
theorem normalizedBCoefficient_absolute_error {K m : ℕ}
    (hK : 0 < K) (hm : 0 < m) :
    |normalizedBCoefficient K m - bCoefficientLeading K m| ≤
      (2 / (m : ℝ)) * bCoefficientLeading K m := by
  have hB := bCoefficientLeading_pos hK hm
  have h := normalizedBCoefficient_relative_error hK hm
  have hQuot : normalizedBCoefficient K m / bCoefficientLeading K m - 1 =
      (normalizedBCoefficient K m - bCoefficientLeading K m) / bCoefficientLeading K m := by
    field_simp [hB.ne']
  rw [hQuot, abs_div, abs_of_pos hB] at h
  exact (div_le_iff₀ hB).mp h

/-- Replacing `m` by `m+1` in the singular kernel has a common relative error
of order `1/m`.  This matches the safe kernel used in the literal lattice sum. -/
theorem raw_singularWeight_error {m : ℕ} (hm : 0 < m) :
    |(m : ℝ) ^ (-3 / 2 : ℝ) - sideWeight m| ≤
      (3 / (m : ℝ)) * sideWeight m := by
  have hx : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hx1 : 0 < (m : ℝ) + 1 := by positivity
  have hxge : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let q : ℝ := ((m : ℝ) + 1) / (m : ℝ)
  have hqge : 1 ≤ q := (one_le_div hx).mpr (by linarith)
  have hqEq : q = 1 + 1 / (m : ℝ) := by
    dsimp [q]
    field_simp [hx.ne']
  have hi0 : 0 ≤ 1 / (m : ℝ) := by positivity
  have hi1 : 1 / (m : ℝ) ≤ 1 := (div_le_one hx).mpr hxge
  have hqSq : q ^ 2 ≤ 1 + 3 / (m : ℝ) := by
    rw [hqEq]
    have hiSq : (1 / (m : ℝ)) ^ 2 ≤ 1 / (m : ℝ) := by nlinarith
    simp only [div_eq_mul_inv, one_mul] at hiSq ⊢
    nlinarith
  have hqPow : q ^ (3 / 2 : ℝ) ≤ 1 + 3 / (m : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hqge (by norm_num : (3 / 2 : ℝ) ≤ 2)
    rw [Real.rpow_two] at h
    exact h.trans hqSq
  have hIdentity : (m : ℝ) ^ (-3 / 2 : ℝ) = q ^ (3 / 2 : ℝ) * sideWeight m := by
    dsimp [q, sideWeight]
    rw [Real.div_rpow hx1.le hx.le]
    simp only [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num,
      Real.rpow_neg hx.le, Real.rpow_neg hx1.le]
    field_simp [(Real.rpow_pos_of_pos hx (3 / 2 : ℝ)).ne',
      (Real.rpow_pos_of_pos hx1 (3 / 2 : ℝ)).ne']
  have hUpper : (m : ℝ) ^ (-3 / 2 : ℝ) ≤
      (1 + 3 / (m : ℝ)) * sideWeight m := by
    rw [hIdentity]
    exact mul_le_mul_of_nonneg_right hqPow (sideWeight_nonneg m)
  have hLower : sideWeight m ≤ (m : ℝ) ^ (-3 / 2 : ℝ) := by
    exact Real.rpow_le_rpow_of_nonpos hx (by linarith) (by norm_num)
  rw [abs_of_nonneg (sub_nonneg.mpr hLower)]
  nlinarith

theorem raw_singularWeight_le_four {m : ℕ} (hm : 0 < m) :
    (m : ℝ) ^ (-3 / 2 : ℝ) ≤ 4 * sideWeight m := by
  have h := (abs_le.mp (raw_singularWeight_error hm)).2
  have hi : 1 / (m : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hm)).mpr (by exact_mod_cast hm)
  have h3 : 3 / (m : ℝ) ≤ 3 := by
    simpa only [div_eq_mul_inv, one_mul, mul_one] using
      mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 3)
  nlinarith [mul_le_mul_of_nonneg_right h3 (sideWeight_nonneg m)]

/-- The genuine singular coefficient has a uniform weighted error against
the same `(m+1)^(-3/2)` kernel used by the graph Riemann sum. -/
theorem normalizedBCoefficient_sideWeight_error {K m : ℕ}
    (hK : 0 < K) (hm : 0 < m) :
    |normalizedBCoefficient K m - bCoefficientPrefactor K * sideWeight m| ≤
      (11 / (m : ℝ)) * (bCoefficientPrefactor K * sideWeight m) := by
  let B : ℝ := bCoefficientPrefactor K
  let t : ℝ := (m : ℝ) ^ (-3 / 2 : ℝ)
  have hB : 0 ≤ B := (bCoefficientPrefactor_pos hK).le
  have hRaw : t ≤ 4 * sideWeight m := raw_singularWeight_le_four hm
  have hFirst : |normalizedBCoefficient K m - B * t| ≤ (2 / (m : ℝ)) * (B * t) := by
    simpa only [bCoefficientLeading_eq_prefactor hK hm] using
      normalizedBCoefficient_absolute_error hK hm
  have hSecond : |B * (t - sideWeight m)| ≤ B * ((3 / (m : ℝ)) * sideWeight m) := by
    rw [abs_mul, abs_of_nonneg hB]
    exact mul_le_mul_of_nonneg_left (raw_singularWeight_error hm) hB
  have hSplit : normalizedBCoefficient K m - B * sideWeight m =
      (normalizedBCoefficient K m - B * t) + B * (t - sideWeight m) := by ring
  change |normalizedBCoefficient K m - B * sideWeight m| ≤ _
  rw [hSplit]
  calc
    _ ≤ |normalizedBCoefficient K m - B * t| + |B * (t - sideWeight m)| := abs_add_le _ _
    _ ≤ (2 / (m : ℝ)) * (B * t) + B * ((3 / (m : ℝ)) * sideWeight m) :=
      add_le_add hFirst hSecond
    _ ≤ (2 / (m : ℝ)) * (B * (4 * sideWeight m)) +
        B * ((3 / (m : ℝ)) * sideWeight m) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRaw hB) (by positivity))
        le_rfl
    _ = _ := by dsimp [B]; ring

/-- The zero index is included in the positive coefficient convention. -/
theorem normalizedBCoefficient_nonneg_all {K : ℕ} (hK : 0 < K) (m : ℕ) :
    0 ≤ normalizedBCoefficient K m := by
  cases m with
  | zero => simp [normalizedBCoefficient]
  | succ m => exact normalizedBCoefficient_nonneg hK (Nat.succ_pos m)

/-- A coefficient majorant relative to the exact singular prefactor, also
valid on the boundary. Its absolute constant is independent of `K`. -/
theorem normalizedBCoefficient_le_prefactor_sideWeight {K : ℕ}
    (hK : 0 < K) (m : ℕ) :
    normalizedBCoefficient K m ≤ 12 * bCoefficientPrefactor K * sideWeight m := by
  by_cases hm : m = 0
  · subst m
    simp only [normalizedBCoefficient, fussCatalanBCoefficient_zero,
      mul_zero, sideWeight_zero, mul_one]
    exact mul_nonneg (by norm_num) (bCoefficientPrefactor_pos hK).le
  · have hm0 : 0 < m := Nat.pos_of_ne_zero hm
    have h := (abs_le.mp (normalizedBCoefficient_sideWeight_error hK hm0)).2
    have hi : 1 / (m : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hm0)).mpr (by exact_mod_cast hm0)
    have hEleven : 11 / (m : ℝ) ≤ 11 := by
      simpa only [div_eq_mul_inv, one_mul, mul_one] using
        mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 11)
    have hWeight : 0 ≤ bCoefficientPrefactor K * sideWeight m :=
      mul_nonneg (bCoefficientPrefactor_pos hK).le (sideWeight_nonneg m)
    have hMul := mul_le_mul_of_nonneg_right hEleven hWeight
    nlinarith

/-- The boundary majorant for the genuine finite singular kernel product is
relative to `b_K^E`, so it can later be multiplied by a decoration's own
critical mass before taking the color sum. -/
theorem singular_coefficient_product_bound {Edge : Type*} [Fintype Edge]
    {K : ℕ} (hK : 0 < K) (m : Edge → ℕ) :
    (∏ e, normalizedBCoefficient K (m e)) ≤
      (12 : ℝ) ^ Fintype.card Edge * bCoefficientPrefactor K ^ Fintype.card Edge *
        ∏ e, sideWeight (m e) := by
  calc
    _ ≤ ∏ e, 12 * bCoefficientPrefactor K * sideWeight (m e) := by
      apply Finset.prod_le_prod
      · intro e _
        exact normalizedBCoefficient_nonneg_all hK (m e)
      · intro e _
        exact normalizedBCoefficient_le_prefactor_sideWeight hK (m e)
    _ = _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_pow]

/-- The scalar coefficient product has one uniform relative modulus on the
full positive edge interior, for every factor count and every edge assignment. -/
theorem singular_coefficient_product_error {Edge : Type*} [Fintype Edge]
    {K M : ℕ} (hK : 0 < K) (hM : 0 < M) (m : Edge → ℕ)
    (hm : ∀ e, M ≤ m e) :
    |(∏ e, normalizedBCoefficient K (m e)) -
      bCoefficientPrefactor K ^ Fintype.card Edge *
        ∏ e, (m e : ℝ) ^ (-3 / 2 : ℝ)| ≤
      ((1 + 2 / (M : ℝ)) ^ Fintype.card Edge - 1) *
        (bCoefficientPrefactor K ^ Fintype.card Edge *
          ∏ e, (m e : ℝ) ^ (-3 / 2 : ℝ)) := by
  have hm0 (e : Edge) : 0 < m e := lt_of_lt_of_le hM (hm e)
  have hBound (e : Edge) :
      |normalizedBCoefficient K (m e) - bCoefficientLeading K (m e)| ≤
        (2 / (M : ℝ)) * bCoefficientLeading K (m e) := by
    have hRec : 1 / (m e : ℝ) ≤ 1 / (M : ℝ) :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr hM) (by exact_mod_cast hm e)
    have hTwo : 2 / (m e : ℝ) ≤ 2 / (M : ℝ) := by
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left hRec (by norm_num : (0 : ℝ) ≤ 2)
    exact (normalizedBCoefficient_absolute_error hK (hm0 e)).trans
      (mul_le_mul_of_nonneg_right hTwo (bCoefficientLeading_pos hK (hm0 e)).le)
  have hProduct := abs_prod_sub_prod_le_relative Finset.univ
    (fun e => normalizedBCoefficient K (m e))
    (fun e => bCoefficientLeading K (m e)) (by positivity : 0 ≤ 2 / (M : ℝ))
    (fun e _ => normalizedBCoefficient_nonneg hK (hm0 e))
    (fun e _ => (bCoefficientLeading_pos hK (hm0 e)).le)
    (fun e _ => hBound e)
  have hLeading : (∏ e, bCoefficientLeading K (m e)) =
      bCoefficientPrefactor K ^ Fintype.card Edge *
        ∏ e, (m e : ℝ) ^ (-3 / 2 : ℝ) := by
    have hPoint (e : Edge) : bCoefficientLeading K (m e) =
        bCoefficientPrefactor K * (m e : ℝ) ^ (-3 / 2 : ℝ) :=
      bCoefficientLeading_eq_prefactor hK (hm0 e)
    simp_rw [hPoint]
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ]
  simpa only [Finset.card_univ, hLeading] using hProduct

/-- On the fixed-graph interior, the actual positive singular coefficient
product and the literal safe lattice kernel have a decoration-independent
relative modulus. -/
theorem singular_coefficient_product_sideWeight_error {Edge : Type*} [Fintype Edge]
    {K M : ℕ} (hK : 0 < K) (hM : 0 < M) (m : Edge → ℕ)
    (hm : ∀ e, M ≤ m e) :
    |(∏ e, normalizedBCoefficient K (m e)) -
      bCoefficientPrefactor K ^ Fintype.card Edge * ∏ e, sideWeight (m e)| ≤
      ((1 + 11 / (M : ℝ)) ^ Fintype.card Edge - 1) *
        (bCoefficientPrefactor K ^ Fintype.card Edge * ∏ e, sideWeight (m e)) := by
  have hm0 (e : Edge) : 0 < m e := lt_of_lt_of_le hM (hm e)
  have hBound (e : Edge) :
      |normalizedBCoefficient K (m e) - bCoefficientPrefactor K * sideWeight (m e)| ≤
        (11 / (M : ℝ)) * (bCoefficientPrefactor K * sideWeight (m e)) := by
    have hRec : 1 / (m e : ℝ) ≤ 1 / (M : ℝ) :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr hM) (by exact_mod_cast hm e)
    have hEleven : 11 / (m e : ℝ) ≤ 11 / (M : ℝ) := by
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left hRec (by norm_num : (0 : ℝ) ≤ 11)
    exact (normalizedBCoefficient_sideWeight_error hK (hm0 e)).trans
      (mul_le_mul_of_nonneg_right hEleven
        (mul_nonneg (bCoefficientPrefactor_pos hK).le (sideWeight_nonneg _)))
  have hProduct := abs_prod_sub_prod_le_relative Finset.univ
    (fun e => normalizedBCoefficient K (m e))
    (fun e => bCoefficientPrefactor K * sideWeight (m e))
    (by positivity : 0 ≤ 11 / (M : ℝ))
    (fun e _ => normalizedBCoefficient_nonneg hK (hm0 e))
    (fun e _ => mul_nonneg (bCoefficientPrefactor_pos hK).le (sideWeight_nonneg _))
    (fun e _ => hBound e)
  simpa only [Finset.card_univ, Finset.prod_mul_distrib,
    Finset.prod_const] using hProduct

end
end GinibreProducts.Limits
