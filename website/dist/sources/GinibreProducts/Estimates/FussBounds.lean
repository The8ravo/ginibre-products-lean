import GinibreProducts.Series.FussCoefficients
import GinibreProducts.Series.CriticalMass
import GinibreProducts.Estimates.Stirling
import Mathlib.Tactic.LinearCombination
import GinibreProducts.Estimates.Convolution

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

/-- The binomial atom at its saddle has exactly the critical normalization. -/
lemma fussBinomial_power_identity {K n : ℕ} (hK : 0 < K) :
    (1 / ((K : ℝ) + 1)) ^ n *
      ((K : ℝ) / ((K : ℝ) + 1)) ^ (K * n) =
    (lambda K)⁻¹ ^ n := by
  have hk : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  have hk1 : (K : ℝ) + 1 ≠ 0 := by positivity
  have hscalar : (1 / ((K : ℝ) + 1)) *
      ((K : ℝ) / ((K : ℝ) + 1)) ^ K = (lambda K)⁻¹ := by
    unfold lambda
    rw [inv_div, div_pow, pow_succ ((K : ℝ) + 1) K]
    field_simp [hk, hk1]
  rw [pow_mul, ← mul_pow, hscalar]
/-- The atom with `(K+1)m+ν` trials and exactly `m` successes. -/
def fussBinomialMass (K m ν : ℕ) : ℝ :=
  (Nat.choose ((K + 1) * m + ν) m : ℝ) *
    (1 / ((K : ℝ) + 1)) ^ m *
    ((K : ℝ) / ((K : ℝ) + 1)) ^ (K * m + ν)

lemma fussBinomialMass_nonneg (K m ν : ℕ) : 0 ≤ fussBinomialMass K m ν := by
  unfold fussBinomialMass
  positivity

/-- The adjacent-binomial identity for the shifted atom, without division by
an atom that may vanish. -/
theorem fussBinomialMass_succ_mul (K m j : ℕ) :
    fussBinomialMass K m (j + 1) *
        (((K : ℝ) + 1) * ((K : ℝ) * m + j + 1)) =
      fussBinomialMass K m j * ((K : ℝ) * (((K : ℝ) + 1) * m + j + 1)) := by
  have hsub : (K + 1) * m + j + 1 - m = K * m + j + 1 := by
    simp only [Nat.add_mul, Nat.one_mul]
    omega
  have hchoose := Nat.choose_mul_succ_eq ((K + 1) * m + j) m
  rw [hsub] at hchoose
  have hchooseR : (Nat.choose ((K + 1) * m + j) m : ℝ) *
      (((K : ℝ) + 1) * m + j + 1) =
      (Nat.choose ((K + 1) * m + j + 1) m : ℝ) * ((K : ℝ) * m + j + 1) := by
    exact_mod_cast hchoose
  let q : ℝ := (K : ℝ) / ((K : ℝ) + 1)
  have hq : q * ((K : ℝ) + 1) = K := div_mul_cancel₀ _ (by positivity)
  simp only [fussBinomialMass, ← Nat.add_assoc, pow_succ]
  linear_combination ((1 / ((K : ℝ) + 1)) ^ m * q ^ (K * m + j)) *
    (((Nat.choose ((K + 1) * m + j + 1) m : ℝ) * ((K : ℝ) * m + j + 1)) * hq -
      (K : ℝ) * hchooseR)

/-- Adding one failure past the saddle cannot increase the atom. -/
theorem fussBinomialMass_succ_le (K m ν : ℕ) (hK : 0 < K) :
    fussBinomialMass K m (ν + 1) ≤ fussBinomialMass K m ν := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  apply (mul_le_mul_iff_of_pos_right
    (show 0 < ((K : ℝ) + 1) * ((K : ℝ) * m + ν + 1) by positivity)).mp
  rw [fussBinomialMass_succ_mul]
  apply mul_le_mul_of_nonneg_left _ (fussBinomialMass_nonneg K m ν)
  nlinarith only [Nat.cast_nonneg (α := ℝ) ν]

/-- Every right-shifted binomial atom is bounded by its saddle atom. -/
theorem fussBinomialMass_le_zero (K m ν : ℕ) (hK : 0 < K) :
    fussBinomialMass K m ν ≤ fussBinomialMass K m 0 :=
  (antitone_nat_of_succ_le fun j => fussBinomialMass_succ_le K m j hK) (Nat.zero_le ν)

/-- At zero shift the atom is the binomial coefficient times `rho^m`. -/
theorem fussBinomialMass_zero_eq {K m : ℕ} (hK : 0 < K) :
    fussBinomialMass K m 0 =
      (rho K) ^ m * (Nat.choose ((K + 1) * m) m : ℝ) := by
  unfold fussBinomialMass
  simp only [Nat.add_zero]
  rw [mul_assoc, fussBinomial_power_identity hK]
  unfold rho
  ring

/-- A coefficient of the genuine formal tree series, normalized by its
critical argument and critical value. -/
def normalizedFussPowerCoefficient (K ν m : ℕ) : ℝ :=
  (tau K ^ ν)⁻¹ * rho K ^ m *
    PowerSeries.coeff m (fussCatalanSeriesOver ℝ K ^ ν)

/-- A single explicit constant, depending only on the allowed exponent ratio. -/
def fussPowerBoundConstant (c0 : ℝ) : ℝ :=
  1 + 2 * (|c0| + 1) * Real.exp 1 * Real.sqrt (2 / Real.pi)

lemma one_le_fussPowerBoundConstant (c0 : ℝ) : 1 ≤ fussPowerBoundConstant c0 := by
  exact le_add_of_nonneg_right (by positivity)

lemma fussPowerBoundConstant_pos (c0 : ℝ) : 0 < fussPowerBoundConstant c0 :=
  lt_of_lt_of_le zero_lt_one (one_le_fussPowerBoundConstant c0)

private lemma fussBound_one_le_tau {K : ℕ} (hK : 0 < K) : 1 ≤ tau K := by
  unfold tau
  apply (le_div_iff₀ (Nat.cast_pos.mpr hK)).mpr
  linarith

lemma normalizedFussPowerCoefficient_nonneg {K : ℕ} (hK : 0 < K) (ν m : ℕ) :
    0 ≤ normalizedFussPowerCoefficient K ν m := by
  rw [normalizedFussPowerCoefficient, coeff_fussCatalanSeriesOver_pow]
  have := tau_pos hK
  have := rho_pos hK
  positivity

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
  rw [normalizedFussPowerCoefficient, coeff_fussCatalanSeriesOver_pow_closed ℝ K m ν hν,
    hnorm, fussBinomialMass]
  ring

/-- The centered binomial mass has a uniform square-root upper bound. -/
theorem fussBinomialMass_zero_upper {K m : ℕ} (hK : 0 < K) (hm : 0 < m) :
    fussBinomialMass K m 0 ≤
      Real.exp 1 * Real.sqrt (2 / Real.pi) *
        ((m : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
  simpa only [fussBinomialMass_zero_eq hK, rho, inv_pow, div_eq_mul_inv, mul_comm] using
    choose_normalized_upper hK hm

private lemma fuss_lagrange_prefactor_upper (c0 : ℝ) {K ν m : ℕ}
    (hm : 0 < m) (hν : (ν : ℝ) ≤ c0 * ((K : ℝ) + 1)) :
    (ν : ℝ) / (((K + 1) * m + ν : ℕ) : ℝ) ≤
      (2 * (|c0| + 1)) / ((m : ℝ) + 1) := by
  have hν' := hν.trans (mul_le_mul_of_nonneg_right
    (show c0 ≤ |c0| + 1 by linarith [le_abs_self c0]) (by positivity : 0 ≤ (K : ℝ) + 1))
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
      nlinarith [mul_nonneg (by positivity : 0 ≤ |c0| + 1) (Nat.cast_nonneg (α := ℝ) ν)]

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
        let x := (((m + 1 : ℕ) : ℝ) + 1)
        have hx : x ≠ 0 := by positivity
        have hpow : x ^ (-(1 : ℝ) / 2) / x = x ^ (-(3 : ℝ) / 2) := by
          rw [show -(3 : ℝ) / 2 = -(1 : ℝ) / 2 - (1 : ℕ) by norm_num,
            Real.rpow_sub_natCast hx, pow_one]
        calc
          _ = (2 * (|c0| + 1) * Real.exp 1 * Real.sqrt (2 / Real.pi)) *
              (x ^ (-(1 : ℝ) / 2) / x) := by dsimp [x]; ring
          _ = _ := by simp only [hpow, sideWeight, x]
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

/-- Literal uniform tail over the integers `m > M`. -/
theorem normalizedFussPowerCoefficient_tail_bound (c0 : ℝ) {K ν : ℕ}
    (hK : 0 < K) (hν : (ν : ℝ) ≤ c0 * ((K : ℝ) + 1)) (M : ℕ) :
    (∑' m : ℕ, if M < m then normalizedFussPowerCoefficient K ν m else 0) ≤
      (2 * fussPowerBoundConstant c0) * ((M : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
  let C := fussPowerBoundConstant c0
  have htail (f : ℕ → ℝ) (hf : Summable f) : Summable (fun m => if M < m then f m else 0) :=
    (hf.indicator {m | M < m}).congr fun m => by
      by_cases h : M < m <;> simp [h]
  have hq := htail _ (summable_normalizedFussPowerCoefficient c0 hK hν)
  have hw := (htail _ summable_sideWeight).mul_left C
  calc
    _ ≤ ∑' m : ℕ, C * (if M < m then sideWeight m else 0) := by
      refine hq.tsum_le_tsum (fun m => ?_) hw
      by_cases h : M < m <;> simp [h, C, normalizedFussPowerCoefficient_bound c0 hK hν]
    _ ≤ C * (2 * ((M : ℝ) + 1) ^ (-(1 : ℝ) / 2)) := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (sideWeight_tail_le M) (fussPowerBoundConstant_pos c0).le
    _ = _ := by dsimp [C]; ring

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
  have harg : ((m + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  simpa only [sideWeight, neg_div, neg_neg] using
    Estimates.rpow_le_scaled_of_mul_bound (p := -(3 : ℝ) / 2) (by norm_num) (by norm_num) harg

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









