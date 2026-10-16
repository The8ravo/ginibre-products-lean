import GinibreProducts.Series.FussCoefficients
import GinibreProducts.Series.CriticalMass
import GinibreProducts.Estimates.FussBinomial
import GinibreProducts.Estimates.SideWeightTail

/-!
# Uniform normalized Fuss--Catalan coefficients

The power coefficient is an explicit binomial atom times its Lagrange
prefactor. The atom decreases when its trial count is shifted to the right
of the saddle, so the already uniform centered Stirling estimate suffices.
Every bound below includes moving `K` and all nonnegative exponents.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts
noncomputable section

/-- A coefficient of the genuine formal tree series, normalized by its
critical argument and critical value. -/
def normalizedFussPowerCoefficient (K ν m : ℕ) : ℝ :=
  (tau K ^ ν)⁻¹ * rho K ^ m *
    PowerSeries.coeff m (fussCatalanSeriesOver ℝ K ^ ν)

/-- A single explicit constant, depending only on the allowed exponent ratio. -/
def fussPowerBoundConstant (c0 : ℝ) : ℝ :=
  1 + 2 * (|c0| + 1) * Real.exp 1 * Real.sqrt (2 / Real.pi)

lemma one_le_fussPowerBoundConstant (c0 : ℝ) : 1 ≤ fussPowerBoundConstant c0 := by
  unfold fussPowerBoundConstant
  have h : 0 ≤ 2 * (|c0| + 1) * Real.exp 1 * Real.sqrt (2 / Real.pi) := by positivity
  linarith

lemma fussPowerBoundConstant_pos (c0 : ℝ) : 0 < fussPowerBoundConstant c0 :=
  lt_of_lt_of_le zero_lt_one (one_le_fussPowerBoundConstant c0)

private lemma fussBound_one_le_tau {K : ℕ} (hK : 0 < K) : 1 ≤ tau K := by
  unfold tau
  apply (le_div_iff₀ (Nat.cast_pos.mpr hK)).mpr
  linarith

lemma normalizedFussPowerCoefficient_nonneg {K : ℕ} (hK : 0 < K) (ν m : ℕ) :
    0 ≤ normalizedFussPowerCoefficient K ν m := by
  unfold normalizedFussPowerCoefficient
  rw [coeff_fussCatalanSeriesOver_pow]
  exact mul_nonneg
    (mul_nonneg (inv_nonneg.mpr (pow_nonneg (tau_pos hK).le _))
      (pow_nonneg (rho_pos hK).le _)) (Nat.cast_nonneg _)

@[simp] theorem normalizedFussPowerCoefficient_zero_index (K ν : ℕ) :
    normalizedFussPowerCoefficient K ν 0 = (tau K ^ ν)⁻¹ := by
  unfold normalizedFussPowerCoefficient
  rw [coeff_fussCatalanSeriesOver_pow]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

@[simp] theorem normalizedFussPowerCoefficient_zero_power (K m : ℕ) :
    normalizedFussPowerCoefficient K 0 m = if m = 0 then 1 else 0 := by
  cases m <;> simp [normalizedFussPowerCoefficient, PowerSeries.coeff_one]

/-- The exact probabilistic form of the normalized Lagrange formula. -/
theorem normalizedFussPowerCoefficient_eq_binomial {K ν : ℕ}
    (hK : 0 < K) (hν : 0 < ν) (m : ℕ) :
    normalizedFussPowerCoefficient K ν m =
      (ν : ℝ) / (((K + 1) * m + ν : ℕ) : ℝ) * fussBinomialMass K m ν := by
  have hnorm : (tau K ^ ν)⁻¹ * rho K ^ m =
      (1 / ((K : ℝ) + 1)) ^ m *
        ((K : ℝ) / ((K : ℝ) + 1)) ^ (K * m + ν) := by
    calc
      _ = ((K : ℝ) / ((K : ℝ) + 1)) ^ ν * rho K ^ m := by
        rw [← inv_pow, tau, inv_div]
      _ = rho K ^ m * ((K : ℝ) / ((K : ℝ) + 1)) ^ ν := mul_comm _ _
      _ = _ := by
        rw [pow_add, ← mul_assoc, fussBinomial_power_identity hK]
        rfl
  unfold normalizedFussPowerCoefficient
  rw [coeff_fussCatalanSeriesOver_pow_closed ℝ K m ν hν]
  calc
    _ = (ν : ℝ) / (((K + 1) * m + ν : ℕ) : ℝ) *
        ((tau K ^ ν)⁻¹ * rho K ^ m *
          (Nat.choose ((K + 1) * m + ν) m : ℝ)) := by ring
    _ = _ := by rw [hnorm]; unfold fussBinomialMass; ring

/-- The centered binomial mass has a uniform square-root upper bound. -/
theorem fussBinomialMass_zero_upper {K m : ℕ} (hK : 0 < K) (hm : 0 < m) :
    fussBinomialMass K m 0 ≤
      Real.exp 1 * Real.sqrt (2 / Real.pi) *
        ((m : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hkp : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcorr : binomialStirlingCorrection K m ≤ Real.exp 1 := by
    apply (binomialStirlingCorrection_exp_bounds hK hm).2.trans
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ (by positivity : 0 < 12 * (m : ℝ))).mpr
    nlinarith
  have hratio : ((K : ℝ) + 1) / (K : ℝ) ≤ 2 :=
    (div_le_iff₀ hkp).mpr (by linarith)
  have hfrac : ((K : ℝ) + 1) / (2 * Real.pi * K * m) ≤
      (2 / Real.pi) / ((m : ℝ) + 1) := by
    have hfirst : ((K : ℝ) + 1) / (2 * Real.pi * K * m) ≤
        1 / (Real.pi * m) := by
      calc
        _ = (((K : ℝ) + 1) / K) / (2 * Real.pi * m) := by
          field_simp
        _ ≤ 2 / (2 * Real.pi * m) :=
          div_le_div_of_nonneg_right hratio (by positivity)
        _ = _ := by field_simp
    apply hfirst.trans
    apply (div_le_div_iff₀ (by positivity : 0 < Real.pi * (m : ℝ))
      (by positivity : 0 < (m : ℝ) + 1)).mpr
    have heq : (2 / Real.pi) * (Real.pi * (m : ℝ)) = 2 * m := by
      field_simp [Real.pi_ne_zero]
      <;> ring
    rw [one_mul, heq]
    linarith
  have hsqrt : Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * m)) ≤
      Real.sqrt (2 / Real.pi) * ((m : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
    apply (Real.sqrt_le_sqrt hfrac).trans_eq
    rw [Real.sqrt_div (by positivity : 0 ≤ 2 / Real.pi), div_eq_mul_inv]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity : 0 ≤ (m : ℝ) + 1)]
    congr 1
    ring
  have hmass : fussBinomialMass K m 0 =
      Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * m)) *
        binomialStirlingCorrection K m := by
    rw [fussBinomialMass_zero_eq hK,
      choose_eq_stirlingMain_mul_correction hK hm, binomialStirlingMain_eq hK hm]
    have hl : lambda K ≠ 0 := (lambda_pos hK).ne'
    unfold rho
    rw [inv_pow]
    field_simp
    <;> ring
  rw [hmass]
  calc
    _ ≤ Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * m)) * Real.exp 1 :=
      mul_le_mul_of_nonneg_left hcorr (Real.sqrt_nonneg _)
    _ ≤ (Real.sqrt (2 / Real.pi) *
        ((m : ℝ) + 1) ^ (-(1 : ℝ) / 2)) * Real.exp 1 :=
      mul_le_mul_of_nonneg_right hsqrt (Real.exp_pos 1).le
    _ = _ := by ring

private lemma fuss_lagrange_prefactor_upper (c0 : ℝ) {K ν m : ℕ}
    (hm : 0 < m) (hν : (ν : ℝ) ≤ c0 * ((K : ℝ) + 1)) :
    (ν : ℝ) / (((K + 1) * m + ν : ℕ) : ℝ) ≤
      (2 * (|c0| + 1)) / ((m : ℝ) + 1) := by
  have hA : 0 ≤ |c0| + 1 := by positivity
  have hν' : (ν : ℝ) ≤ (|c0| + 1) * ((K : ℝ) + 1) := by
    apply hν.trans
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self c0]) (by positivity)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : 0 < (((K + 1) * m + ν : ℕ) : ℝ) := by positivity
  apply (div_le_div_iff₀ hd (by positivity : 0 < (m : ℝ) + 1)).mpr
  push_cast
  calc
    (ν : ℝ) * ((m : ℝ) + 1) ≤
        ((|c0| + 1) * ((K : ℝ) + 1)) * ((m : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hν' (by positivity)
    _ ≤ ((|c0| + 1) * ((K : ℝ) + 1)) * (2 * m) := by
      apply mul_le_mul_of_nonneg_left (by linarith)
      positivity
    _ ≤ (2 * (|c0| + 1)) * (((K : ℝ) + 1) * m + ν) := by
      nlinarith [mul_nonneg hA (Nat.cast_nonneg (α := ℝ) ν)]

/-- Uniform coefficient upper bound, including zero index and zero power. -/
theorem normalizedFussPowerCoefficient_bound (c0 : ℝ) {K ν m : ℕ}
    (hK : 0 < K) (hν : (ν : ℝ) ≤ c0 * ((K : ℝ) + 1)) :
    normalizedFussPowerCoefficient K ν m ≤ fussPowerBoundConstant c0 * sideWeight m := by
  cases m with
  | zero =>
    rw [normalizedFussPowerCoefficient_zero_index, sideWeight_zero, mul_one]
    apply le_trans _ (one_le_fussPowerBoundConstant c0)
    rw [← one_div]
    apply (div_le_iff₀ (pow_pos (tau_pos hK) ν)).mpr
    simpa using one_le_pow₀ (fussBound_one_le_tau hK)
  | succ m =>
    by_cases hν0 : ν = 0
    · simp [hν0, normalizedFussPowerCoefficient_zero_power,
        mul_nonneg (fussPowerBoundConstant_pos c0).le (sideWeight_nonneg (m + 1))]
    · have hνpos : 0 < ν := Nat.pos_of_ne_zero hν0
      have hm : 0 < m + 1 := Nat.succ_pos m
      rw [normalizedFussPowerCoefficient_eq_binomial hK hνpos]
      have hpref := fuss_lagrange_prefactor_upper c0 hm hν
      have hmass := (fussBinomialMass_le_zero K (m + 1) ν hK).trans
        (fussBinomialMass_zero_upper hK hm)
      have hproduct := mul_le_mul hpref hmass (fussBinomialMass_nonneg K (m + 1) ν)
        (by positivity : 0 ≤ (2 * (|c0| + 1)) / (((m + 1 : ℕ) : ℝ) + 1))
      apply hproduct.trans
      have heq :
          (2 * (|c0| + 1)) / (((m + 1 : ℕ) : ℝ) + 1) *
              (Real.exp 1 * Real.sqrt (2 / Real.pi) *
                (((m + 1 : ℕ) : ℝ) + 1) ^ (-(1 : ℝ) / 2)) =
            (2 * (|c0| + 1) * Real.exp 1 * Real.sqrt (2 / Real.pi)) *
              sideWeight (m + 1) := by
        let x : ℝ := ((m + 1 : ℕ) : ℝ) + 1
        have hx : 0 < x := by dsimp [x]; positivity
        have hpow : x⁻¹ * x ^ (-(1 : ℝ) / 2) = x ^ (-(3 : ℝ) / 2) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hx]
          congr 1
          ring
        unfold sideWeight
        change (2 * (|c0| + 1)) / x *
          (Real.exp 1 * Real.sqrt (2 / Real.pi) * x ^ (-(1 : ℝ) / 2)) =
          (2 * (|c0| + 1) * Real.exp 1 * Real.sqrt (2 / Real.pi)) * x ^ (-(3 : ℝ) / 2)
        calc
          _ = (2 * (|c0| + 1) * Real.exp 1 * Real.sqrt (2 / Real.pi)) *
              (x⁻¹ * x ^ (-(1 : ℝ) / 2)) := by ring
          _ = _ := by rw [hpow]
      rw [heq]
      unfold fussPowerBoundConstant
      nlinarith [sideWeight_nonneg (m + 1)]

/-- The normalized coefficient distribution has a uniformly summable majorant. -/
theorem summable_normalizedFussPowerCoefficient (c0 : ℝ) {K ν : ℕ}
    (hK : 0 < K) (hν : (ν : ℝ) ≤ c0 * ((K : ℝ) + 1)) :
    Summable (normalizedFussPowerCoefficient K ν) :=
  Summable.of_nonneg_of_le (normalizedFussPowerCoefficient_nonneg hK ν)
    (fun m => normalizedFussPowerCoefficient_bound (m := m) c0 hK hν)
    (summable_sideWeight.mul_left (fussPowerBoundConstant c0))

/-- Uniform tails, written with the index shifted past `M`. -/
theorem normalizedFussPowerCoefficient_shift_tail_bound (c0 : ℝ) {K ν : ℕ}
    (hK : 0 < K) (hν : (ν : ℝ) ≤ c0 * ((K : ℝ) + 1)) (M : ℕ) :
    (∑' n : ℕ, normalizedFussPowerCoefficient K ν (M + 1 + n)) ≤
      (2 * fussPowerBoundConstant c0) * ((M : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
  have hsum : Summable (fun n : ℕ => sideWeight (M + 1 + n)) := by
    simpa only [add_comm] using
      (summable_nat_add_iff (M + 1)).mpr summable_sideWeight
  have hq : Summable (fun n : ℕ => normalizedFussPowerCoefficient K ν (M + 1 + n)) :=
    Summable.of_nonneg_of_le
      (fun n => normalizedFussPowerCoefficient_nonneg hK ν _)
      (fun n => normalizedFussPowerCoefficient_bound c0 hK hν)
      (hsum.mul_left (fussPowerBoundConstant c0))
  calc
    _ ≤ ∑' n : ℕ, fussPowerBoundConstant c0 * sideWeight (M + 1 + n) :=
      hq.tsum_le_tsum (fun n => normalizedFussPowerCoefficient_bound c0 hK hν)
        (hsum.mul_left (fussPowerBoundConstant c0))
    _ = fussPowerBoundConstant c0 * ∑' n : ℕ, sideWeight (M + 1 + n) :=
      tsum_mul_left
    _ ≤ fussPowerBoundConstant c0 *
        (2 * ((M : ℝ) + 1) ^ (-(1 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left (sideWeight_shift_tsum_le M)
        (fussPowerBoundConstant_pos c0).le
    _ = _ := by ring

/-- Literal uniform tail over the integers `m > M`. -/
theorem normalizedFussPowerCoefficient_tail_bound (c0 : ℝ) {K ν : ℕ}
    (hK : 0 < K) (hν : (ν : ℝ) ≤ c0 * ((K : ℝ) + 1)) (M : ℕ) :
    (∑' m : ℕ, if M < m then normalizedFussPowerCoefficient K ν m else 0) ≤
      (2 * fussPowerBoundConstant c0) * ((M : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
  let q := normalizedFussPowerCoefficient K ν
  let w : ℕ → ℝ := fun m => if M < m then sideWeight m else 0
  have hw : Summable w := Summable.of_nonneg_of_le
    (fun m => by dsimp [w]; split <;> simp [sideWeight_nonneg])
    (fun m => by dsimp [w]; split <;> simp [sideWeight_nonneg]) summable_sideWeight
  have hq : Summable q := summable_normalizedFussPowerCoefficient c0 hK hν
  have htail : Summable (fun m => if M < m then q m else 0) :=
    Summable.of_nonneg_of_le
      (fun m => by dsimp [q]; split <;> simp [normalizedFussPowerCoefficient_nonneg hK])
      (fun m => by dsimp [q]; split <;> simp [normalizedFussPowerCoefficient_nonneg hK]) hq
  calc
    _ ≤ ∑' m : ℕ, fussPowerBoundConstant c0 * w m := by
      apply htail.tsum_le_tsum _ (hw.mul_left (fussPowerBoundConstant c0))
      intro m
      by_cases h : M < m
      · simpa only [if_pos h, w, q] using normalizedFussPowerCoefficient_bound c0 hK hν
      · simp [h, w]
    _ = fussPowerBoundConstant c0 * ∑' m : ℕ, w m := tsum_mul_left
    _ ≤ fussPowerBoundConstant c0 *
        (2 * ((M : ℝ) + 1) ^ (-(1 : ℝ) / 2)) := by
      apply mul_le_mul_of_nonneg_left _ (fussPowerBoundConstant_pos c0).le
      exact sideWeight_tail_le M
    _ = _ := by ring

/-- The manuscript's two estimates share one constant depending only on `c0`.
Neither the constant nor its quantifiers depend on `K`, `ν`, `m`, or `M`. -/
theorem uniform_fuss_power_estimates (c0 : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K ν m M : ℕ), 0 < K →
      (ν : ℝ) ≤ c0 * ((K : ℝ) + 1) →
      normalizedFussPowerCoefficient K ν m ≤ C * sideWeight m ∧
      (∑' j : ℕ, if M < j then normalizedFussPowerCoefficient K ν j else 0) ≤
        C * ((M : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
  refine ⟨2 * fussPowerBoundConstant c0, mul_pos (by norm_num) (fussPowerBoundConstant_pos c0), ?_⟩
  intro K ν m M hK hν
  constructor
  · apply (normalizedFussPowerCoefficient_bound c0 hK hν).trans
    nlinarith [mul_nonneg (fussPowerBoundConstant_pos c0).le (sideWeight_nonneg m)]
  · exact normalizedFussPowerCoefficient_tail_bound c0 hK hν M
/-- The normalization is by the actual convergent critical mass. -/
theorem tsum_normalizedFussPowerCoefficient {K : ℕ} (hK : 0 < K) (ν : ℕ) :
    (∑' m : ℕ, normalizedFussPowerCoefficient K ν m) = 1 := by
  have hfun : normalizedFussPowerCoefficient K ν =
      fun m => (tau K ^ ν)⁻¹ *
        (PowerSeries.coeff m (fussCatalanSeriesOver ℝ K ^ ν) * rho K ^ m) := by
    funext m
    unfold normalizedFussPowerCoefficient
    ring
  rw [hfun, tsum_mul_left, tsum_fussCatalanSeriesOver_pow_critical hK]
  exact inv_mul_cancel₀ (pow_ne_zero _ (tau_pos hK).ne')

/-- The singular `z F_K^K` coefficient normalization separates a factor
`1/(K+1)` exactly. -/
theorem rho_shifted_FussK_coefficient {K : ℕ} (hK : 0 < K) (m : ℕ) :
    rho K ^ (m + 1) * PowerSeries.coeff m (fussCatalanSeriesOver ℝ K ^ K) =
      (1 / ((K : ℝ) + 1)) * normalizedFussPowerCoefficient K K m := by
  have hp : tau K ^ K ≠ 0 := pow_ne_zero _ (tau_pos hK).ne'
  calc
    _ = (rho K * tau K ^ K) * normalizedFussPowerCoefficient K K m := by
      unfold normalizedFussPowerCoefficient
      rw [pow_succ]
      field_simp
    _ = _ := by rw [rho_mul_tau_pow_K hK]

/-- The singular tree coefficient has the required uniform `1/(K+1)` factor. -/
theorem rho_shifted_FussK_coefficient_bound {K : ℕ} (hK : 0 < K) (m : ℕ) :
    rho K ^ (m + 1) * PowerSeries.coeff m (fussCatalanSeriesOver ℝ K ^ K) ≤
      (fussPowerBoundConstant 1 / ((K : ℝ) + 1)) * sideWeight m := by
  rw [rho_shifted_FussK_coefficient hK]
  calc
    _ ≤ (1 / ((K : ℝ) + 1)) * (fussPowerBoundConstant 1 * sideWeight m) :=
      mul_le_mul_of_nonneg_left
        (normalizedFussPowerCoefficient_bound 1 hK (by simp only [one_mul]; linarith)) (by positivity)
    _ = _ := by ring
private lemma fuss_sideWeight_le_succ (m : ℕ) :
    sideWeight m ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * sideWeight (m + 1) := by
  have hpos : 0 < (m : ℝ) + 1 := by positivity
  have harg : ((m + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hbound := Real.rpow_le_rpow_of_nonpos
    (by positivity : 0 < ((m + 1 : ℕ) : ℝ) + 1) harg
    (by norm_num : -(3 : ℝ) / 2 ≤ 0)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hpos.le] at hbound
  have htwo : (2 : ℝ) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hmul := mul_le_mul_of_nonneg_left hbound
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((3 : ℝ) / 2))
  unfold sideWeight
  simpa only [← mul_assoc, htwo, one_mul] using hmul

/-- In the coefficient's own index, the singular factor has the manuscript's
`(m+1)^(-3/2)/(K+1)` majorant. -/
theorem rho_shifted_FussK_coefficient_bound_succWeight {K : ℕ}
    (hK : 0 < K) (m : ℕ) :
    rho K ^ (m + 1) * PowerSeries.coeff m (fussCatalanSeriesOver ℝ K ^ K) ≤
      ((2 : ℝ) ^ ((3 : ℝ) / 2) * fussPowerBoundConstant 1 / ((K : ℝ) + 1)) *
        sideWeight (m + 1) := by
  apply (rho_shifted_FussK_coefficient_bound hK m).trans
  calc
    _ ≤ (fussPowerBoundConstant 1 / ((K : ℝ) + 1)) *
        ((2 : ℝ) ^ ((3 : ℝ) / 2) * sideWeight (m + 1)) :=
      mul_le_mul_of_nonneg_left (fuss_sideWeight_le_succ m)
        (div_nonneg (fussPowerBoundConstant_pos 1).le (by positivity))
    _ = _ := by ring
end
end GinibreProducts









