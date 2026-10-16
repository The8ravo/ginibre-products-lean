import GinibreProducts.Estimates.Stirling
import GinibreProducts.Estimates.BinomialCDF

/-! The two binomial atoms adjacent to the saddle point in the two-face
calculation. All bounds below hold simultaneously for every positive number
of factors `K`; the number of trials is `(K+1)n-1`. -/

set_option autoImplicit false
open Filter Topology

namespace GinibreProducts
noncomputable section

/-- The real binomial mass with `(K+1)n-1` trials and success probability
`1/(K+1)`. The intended uses have `K,n ≥ 1`. -/
def binomialCenterMass (K n j : ℕ) : ℝ :=
  ((((K + 1) * n - 1).choose j : ℕ) : ℝ) *
    (1 / ((K : ℝ) + 1)) ^ j *
    (1 - 1 / ((K : ℝ) + 1)) ^ ((K + 1) * n - 1 - j)

@[simp] lemma cycleBinomialMass_eq_binomialCenterMass (K n j : ℕ) :
    cycleBinomialMass K n j = binomialCenterMass K n j := by
  simp only [cycleBinomialMass, cycleTrials, cycleSuccessProb_coe,
    binomialCenterMass]

/-- The common value of the two central atoms. -/
def binomialCenterCore (K n : ℕ) : ℝ :=
  ((((K + 1) * n).choose n : ℕ) : ℝ) *
    (1 / ((K : ℝ) + 1)) ^ n *
    ((K : ℝ) / ((K : ℝ) + 1)) ^ (K * n)

private lemma center_choose_left {K n : ℕ} (hn : 0 < n) :
    ((K + 1) * n).choose n =
      (K + 1) * (((K + 1) * n - 1).choose (n - 1)) := by
  exact Nat.choose_mul_right (m := K + 1) (n := n) (Nat.ne_of_gt hn)

private lemma center_exponent_left {K n : ℕ} (hn : 0 < n) :
    (K + 1) * n - 1 - (n - 1) = K * n := by
  simp only [Nat.add_mul, one_mul]
  omega

private lemma center_exponent_right {K n : ℕ} (_hK : 0 < K) (_hn : 0 < n) :
    (K + 1) * n - 1 - n = K * n - 1 := by
  simp only [Nat.add_mul, one_mul]
  omega

private lemma center_choose_right {K n : ℕ} (hn : 0 < n) :
    (((K + 1) * n - 1).choose n) =
      K * (((K + 1) * n - 1).choose (n - 1)) := by
  have hpred : n - 1 + 1 = n := by omega
  have h := Nat.choose_succ_right_eq ((K + 1) * n - 1) (n - 1)
  rw [hpred, center_exponent_left hn] at h
  have h' : (((K + 1) * n - 1).choose n) * n =
      (K * (((K + 1) * n - 1).choose (n - 1))) * n := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h
  exact Nat.mul_right_cancel hn h'

private lemma center_failure_prob (K : ℕ) :
    1 - 1 / ((K : ℝ) + 1) = (K : ℝ) / ((K : ℝ) + 1) := by
  have hk1 : (K : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk1]
  ring

private lemma center_prob_succ {K n : ℕ} (hn : 0 < n) :
    (((K : ℝ) + 1) * (1 / ((K : ℝ) + 1)) ^ n) =
      (1 / ((K : ℝ) + 1)) ^ (n - 1) := by
  have hk1 : (K : ℝ) + 1 ≠ 0 := by positivity
  have hpred : n - 1 + 1 = n := by omega
  conv_lhs => rw [← hpred, pow_succ]
  field_simp [hk1]

/-- The atom immediately below `n` is the Stirling-normalized central mass. -/
theorem binomialCenterMass_left_eq_core {K n : ℕ} (hn : 0 < n) :
    binomialCenterMass K n (n - 1) = binomialCenterCore K n := by
  have hc : (((K + 1) * n).choose n : ℝ) =
      ((K : ℝ) + 1) * ((((K + 1) * n - 1).choose (n - 1) : ℕ) : ℝ) := by
    exact_mod_cast center_choose_left hn
  unfold binomialCenterMass binomialCenterCore
  rw [center_exponent_left hn, center_failure_prob, hc]
  rw [← center_prob_succ hn]
  ring

/-- The atom immediately above `n-1` has exactly the same value. -/
theorem binomialCenterMass_right_eq_core {K n : ℕ} (hK : 0 < K) (hn : 0 < n) :
    binomialCenterMass K n n = binomialCenterCore K n := by
  have hk1 : (K : ℝ) + 1 ≠ 0 := by positivity
  have hchoose : (((K + 1) * n - 1).choose n : ℝ) =
      (((K + 1) * n).choose n : ℝ) *
        ((K : ℝ) / ((K : ℝ) + 1)) := by
    rw [center_choose_right hn, center_choose_left hn]
    push_cast
    field_simp [hk1]
  have hKn : 0 < K * n := Nat.mul_pos hK hn
  have hpred : K * n - 1 + 1 = K * n := by omega
  have hpow : ((K : ℝ) / ((K : ℝ) + 1)) ^ (K * n) =
      ((K : ℝ) / ((K : ℝ) + 1)) ^ (K * n - 1) *
        ((K : ℝ) / ((K : ℝ) + 1)) := by
    conv_lhs => rw [← hpred, pow_succ]
  unfold binomialCenterMass binomialCenterCore
  rw [center_exponent_right hK hn, center_failure_prob, hchoose, hpow]
  ring

/-- The probabilities in the common central value multiply to `lambda⁻ⁿ`. -/
lemma binomialCenter_power_identity {K n : ℕ} (hK : 0 < K) :
    (1 / ((K : ℝ) + 1)) ^ n *
      ((K : ℝ) / ((K : ℝ) + 1)) ^ (K * n) =
    (lambda K)⁻¹ ^ n := by
  have hk : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  have hk1 : (K : ℝ) + 1 ≠ 0 := by positivity
  have hden : ((K : ℝ) + 1) ^ n * ((K : ℝ) + 1) ^ (K * n) =
      ((K : ℝ) + 1) ^ ((K + 1) * n) := by
    rw [← pow_add]
    congr 1
    simp only [Nat.add_mul, one_mul]
    omega
  calc
    (1 / ((K : ℝ) + 1)) ^ n *
        ((K : ℝ) / ((K : ℝ) + 1)) ^ (K * n) =
      (K : ℝ) ^ (K * n) / ((K : ℝ) + 1) ^ ((K + 1) * n) := by
        rw [div_pow, div_pow, one_pow, ← hden]
        field_simp [hk1]
    _ = (lambda K)⁻¹ ^ n := by
      unfold lambda
      rw [inv_div, div_pow, pow_mul, pow_mul]

lemma binomialCenterCore_eq_choose_lambda {K n : ℕ} (hK : 0 < K) :
    binomialCenterCore K n =
      ((((K + 1) * n).choose n : ℕ) : ℝ) * (lambda K)⁻¹ ^ n := by
  unfold binomialCenterCore
  rw [mul_assoc, binomialCenter_power_identity hK]

/-- Stirling gives the exact central atom as a square-root factor times a
correction whose error is uniform in `K`. -/
lemma binomialCenterCore_eq_stirling {K n : ℕ} (hK : 0 < K) (hn : 0 < n) :
    binomialCenterCore K n =
      Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * n)) *
        binomialStirlingCorrection K n := by
  have hlambda : lambda K ≠ 0 := (lambda_pos hK).ne'
  rw [binomialCenterCore_eq_choose_lambda hK,
    choose_eq_stirlingMain_mul_correction hK hn,
    binomialStirlingMain_eq hK hn]
  calc
    (lambda K ^ n * Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * n)) *
        binomialStirlingCorrection K n) * (lambda K)⁻¹ ^ n =
        (lambda K ^ n * (lambda K)⁻¹ ^ n) *
          (Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * n)) *
            binomialStirlingCorrection K n) := by ring
    _ = _ := by rw [← mul_pow, mul_inv_cancel₀ hlambda, one_pow, one_mul]

/-- A universal central-mass estimate valid for every positive factor count.
The bound tends to zero as `n` grows and does not require `K` to be fixed. -/
theorem binomialCenterCore_le_two_div_sqrt {K n : ℕ}
    (hK : 0 < K) (hn : 0 < n) :
    binomialCenterCore K n ≤ 2 / Real.sqrt (n : ℝ) := by
  have hkpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hkone : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hnone : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hπ : (1 : ℝ) ≤ Real.pi := by
    have := Real.one_le_pi_div_two
    linarith
  have hbase : (K : ℝ) + 1 ≤ 2 * Real.pi * K := by
    have hh : 0 ≤ (Real.pi - 1) * (K : ℝ) :=
      mul_nonneg (sub_nonneg.mpr hπ) hkpos.le
    nlinarith
  have hratio : ((K : ℝ) + 1) / (2 * Real.pi * K * n) ≤ 1 / (n : ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hnpos).mpr
    simpa only [one_mul, mul_assoc] using
      (mul_le_mul_of_nonneg_right hbase hnpos.le)
  have hsqrt : Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * n)) ≤
      1 / Real.sqrt (n : ℝ) := by
    calc
      _ ≤ Real.sqrt (1 / (n : ℝ)) := Real.sqrt_le_sqrt hratio
      _ = 1 / Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1)]
        simp
  have hcorr : binomialStirlingCorrection K n ≤ 2 := by
    have herr := binomialStirlingCorrection_error hK hn
    have habs := le_abs_self (binomialStirlingCorrection K n - 1)
    have hsmall : 1 / (3 * (n : ℝ)) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * n)).mpr
      nlinarith
    linarith
  rw [binomialCenterCore_eq_stirling hK hn]
  calc
    Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * n)) *
        binomialStirlingCorrection K n ≤
      (1 / Real.sqrt (n : ℝ)) * binomialStirlingCorrection K n :=
        mul_le_mul_of_nonneg_right hsqrt (binomialStirlingCorrection_pos hK hn).le
    _ ≤ (1 / Real.sqrt (n : ℝ)) * 2 :=
        mul_le_mul_of_nonneg_left hcorr (by positivity)
    _ = 2 / Real.sqrt (n : ℝ) := by ring

theorem binomialCenterMass_left_le_two_div_sqrt {K n : ℕ}
    (hK : 0 < K) (hn : 0 < n) :
    binomialCenterMass K n (n - 1) ≤ 2 / Real.sqrt (n : ℝ) := by
  rw [binomialCenterMass_left_eq_core hn]
  exact binomialCenterCore_le_two_div_sqrt hK hn

theorem binomialCenterMass_right_le_two_div_sqrt {K n : ℕ}
    (hK : 0 < K) (hn : 0 < n) :
    binomialCenterMass K n n ≤ 2 / Real.sqrt (n : ℝ) := by
  rw [binomialCenterMass_right_eq_core hK hn]
  exact binomialCenterCore_le_two_div_sqrt hK hn

/-- Both central atoms vanish uniformly over all positive factor counts. -/
theorem binomialCenterMass_uniform_vanish :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ K : ℕ, 0 < K →
        binomialCenterMass K n (n - 1) < ε ∧
          binomialCenterMass K n n < ε := by
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => (2 : ℝ) / Real.sqrt (n : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hlim.eventually_lt_const hε, eventually_gt_atTop 0]
    with n hsmall hn
  intro K hK
  exact ⟨(binomialCenterMass_left_le_two_div_sqrt hK hn).trans_lt hsmall,
    (binomialCenterMass_right_le_two_div_sqrt hK hn).trans_lt hsmall⟩

/-- The estimate in the exact binomial-law notation used by the cycle proof. -/
theorem cycleBinomialMass_two_central_uniform_vanish :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ K : ℕ, 0 < K →
        cycleBinomialMass K n (n - 1) < ε ∧
          cycleBinomialMass K n n < ε := by
  intro ε hε
  filter_upwards [binomialCenterMass_uniform_vanish ε hε] with n hn K hK
  simpa only [cycleBinomialMass_eq_binomialCenterMass] using hn K hK

end
end GinibreProducts
