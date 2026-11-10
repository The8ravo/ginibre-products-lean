import GinibreProducts.Model.Scales
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Basic

/-! Explicit Stirling corrections, with bounds that remain valid when the
factor count varies. The estimates below are pointwise for every positive
integer; no fixed-parameter asymptotic equivalence is used. -/

set_option autoImplicit false
open Filter Topology
namespace GinibreProducts
noncomputable section

/-- The multiplicative correction to the usual Stirling approximation. -/
def stirlingCorrection (n : ℕ) : ℝ :=
  Stirling.stirlingSeq n / Real.sqrt Real.pi

/-- The standard leading term in Stirling's formula. -/
def stirlingFactorialMain (n : ℕ) : ℝ :=
  Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n

lemma stirlingCorrection_pos {n : ℕ} (hn : 0 < n) : 0 < stirlingCorrection n := by
  unfold stirlingCorrection Stirling.stirlingSeq
  positivity

lemma one_le_stirlingCorrection {n : ℕ} (hn : 0 < n) : 1 ≤ stirlingCorrection n := by
  exact (one_le_div (by positivity : 0 < Real.sqrt Real.pi)).mpr
    (Stirling.sqrt_pi_le_stirlingSeq (Nat.ne_of_gt hn))

/-- Robbins' stepwise estimate is a telescoping estimate after subtracting
`1 / (12 n)`. Taking its limit gives a pointwise logarithmic error bound. -/
lemma log_stirlingSeq_le {n : ℕ} (hn : 0 < n) :
    Real.log (Stirling.stirlingSeq n) ≤ Real.log (Real.sqrt Real.pi) + 1 / (12 * n) := by
  let f : ℕ → ℝ := fun m => Real.log (Stirling.stirlingSeq (m + 1)) -
    1 / (12 * (m + 1 : ℕ))
  have hmono : Monotone f := by
    apply monotone_nat_of_le_succ
    intro m
    have hstep := Stirling.log_stirlingSeq_sdiff_le (m + 1)
    have htel : (1 : ℝ) / (12 * (m + 1 : ℕ)) -
        1 / (12 * ((m + 1 : ℕ) + 1)) =
        1 / (12 * (m + 1 : ℕ) * ((m + 1 : ℕ) + 1)) := by
      push_cast
      field_simp
      ring
    dsimp only [f]
    rw [← htel] at hstep
    push_cast at hstep ⊢
    linarith
  have hlog : Tendsto (fun m : ℕ => Real.log (Stirling.stirlingSeq (m + 1)))
      atTop (𝓝 (Real.log (Real.sqrt Real.pi))) := by
    exact (Real.continuousAt_log (by positivity)).tendsto.comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1))
  have hsmall : Tendsto (fun m : ℕ => (1 : ℝ) / (12 * (m + 1 : ℕ)))
      atTop (𝓝 0) := by
    have hlim := (tendsto_const_div_atTop_nhds_zero_nat (1 / 12 : ℝ)).comp
      (tendsto_add_atTop_nat 1)
    convert hlim using 1
    ext m
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, div_div]
  have hlim : Tendsto f atTop (𝓝 (Real.log (Real.sqrt Real.pi))) := by
    simpa only [sub_zero] using hlog.sub hsmall
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hf := hmono.ge_of_tendsto hlim m
  dsimp only [f] at hf
  simpa only [Nat.succ_eq_add_one] using (sub_le_iff_le_add.mp hf)

lemma stirlingCorrection_le_exp {n : ℕ} (hn : 0 < n) :
    stirlingCorrection n ≤ Real.exp (1 / (12 * n)) := by
  have hseq : 0 < Stirling.stirlingSeq n := by
    unfold Stirling.stirlingSeq
    positivity
  have hlog := log_stirlingSeq_le hn
  apply (Real.log_le_iff_le_exp (stirlingCorrection_pos hn)).mp
  unfold stirlingCorrection
  rw [Real.log_div hseq.ne' (by positivity)]
  linarith

lemma stirlingFactorialMain_pos {n : ℕ} (hn : 0 < n) :
    0 < stirlingFactorialMain n := by
  unfold stirlingFactorialMain
  positivity

lemma factorial_eq_stirlingMain_mul_correction {n : ℕ} (hn : 0 < n) :
    (n.factorial : ℝ) = stirlingFactorialMain n * stirlingCorrection n := by
  have hsqrt : Real.sqrt (2 * Real.pi * (n : ℝ)) =
      Real.sqrt Real.pi * Real.sqrt (2 * (n : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ Real.pi)]
    congr 1
    ring
  unfold stirlingFactorialMain stirlingCorrection Stirling.stirlingSeq
  rw [hsqrt]
  field_simp

/-- Three factorial correction factors account for the entire binomial error. -/
def binomialStirlingCorrection (K n : ℕ) : ℝ :=
  stirlingCorrection ((K + 1) * n) /
    (stirlingCorrection n * stirlingCorrection (K * n))

def binomialStirlingMain (K n : ℕ) : ℝ :=
  stirlingFactorialMain ((K + 1) * n) /
    (stirlingFactorialMain n * stirlingFactorialMain (K * n))

lemma choose_eq_stirlingMain_mul_correction {K n : ℕ} (hK : 0 < K) (hn : 0 < n) :
    (((K + 1) * n).choose n : ℝ) =
      binomialStirlingMain K n * binomialStirlingCorrection K n := by
  have hle : n ≤ (K + 1) * n := by nlinarith
  have hsub : (K + 1) * n - n = K * n := by simp [Nat.add_mul]
  have hchoose := Nat.choose_mul_factorial_mul_factorial hle
  rw [hsub] at hchoose
  have hchooseR : (((K + 1) * n).choose n : ℝ) * (n.factorial : ℝ) *
      ((K * n).factorial : ℝ) = (((K + 1) * n).factorial : ℝ) := by
    exact_mod_cast hchoose
  have hnK := Nat.mul_pos hK hn
  have hnK1 := Nat.mul_pos (Nat.succ_pos K) hn
  have hfac : (((K + 1) * n).choose n : ℝ) =
      (((K + 1) * n).factorial : ℝ) /
        ((n.factorial : ℝ) * ((K * n).factorial : ℝ)) := by
    apply (eq_div_iff (by positivity)).mpr
    simpa only [mul_assoc] using hchooseR
  rw [hfac, factorial_eq_stirlingMain_mul_correction hn,
    factorial_eq_stirlingMain_mul_correction hnK,
    factorial_eq_stirlingMain_mul_correction hnK1]
  unfold binomialStirlingMain binomialStirlingCorrection
  field_simp [(stirlingFactorialMain_pos hn).ne',
    (stirlingFactorialMain_pos hnK).ne', (stirlingCorrection_pos hn).ne',
    (stirlingCorrection_pos hnK).ne']

/-- The three leading factorial terms give exactly the manuscript's binomial
normalization. -/
lemma binomialStirlingMain_eq {K n : ℕ} (hK : 0 < K) (hn : 0 < n) :
    binomialStirlingMain K n =
      lambda K ^ n * Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * n)) := by
  have hk : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  let z : ℝ := (n : ℝ) / Real.exp 1
  have hz : z ≠ 0 := by dsimp [z]; positivity
  have hA : ((((K + 1) * n : ℕ) : ℝ) / Real.exp 1) = ((K : ℝ) + 1) * z := by
    dsimp [z]
    push_cast
    ring
  have hB : (((K * n : ℕ) : ℝ) / Real.exp 1) = (K : ℝ) * z := by
    dsimp [z]
    push_cast
    ring
  have hinner : (((K : ℝ) + 1) * z) ^ (K + 1) /
      (z * ((K : ℝ) * z) ^ K) = lambda K := by
    rw [mul_pow, mul_pow]
    have hd : z * ((K : ℝ) ^ K * z ^ K) = (K : ℝ) ^ K * z ^ (K + 1) := by
      rw [pow_succ]
      ring
    rw [hd, mul_div_mul_right _ _ (pow_ne_zero _ hz)]
    rfl
  have hpowers : ((((K + 1) * n : ℕ) : ℝ) / Real.exp 1) ^ ((K + 1) * n) /
      (((n : ℝ) / Real.exp 1) ^ n *
        (((K * n : ℕ) : ℝ) / Real.exp 1) ^ (K * n)) = lambda K ^ n := by
    change _ / (z ^ n * _) = _
    rw [hA, hB, pow_mul, pow_mul, ← mul_pow, ← div_pow, hinner]
  have hsqrts : Real.sqrt (2 * Real.pi * (((K + 1) * n : ℕ) : ℝ)) /
      (Real.sqrt (2 * Real.pi * (n : ℝ)) *
        Real.sqrt (2 * Real.pi * ((K * n : ℕ) : ℝ))) =
      Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * n)) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * (n : ℝ)),
      ← Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi * (((K + 1) * n : ℕ) : ℝ))]
    congr 1
    push_cast
    field_simp [hk, hnR, Real.pi_ne_zero]
  unfold binomialStirlingMain stirlingFactorialMain
  rw [mul_mul_mul_comm, mul_div_mul_comm, hsqrts, hpowers]
  ring

lemma log_stirlingCorrection_bounds {n : ℕ} (hn : 0 < n) :
    0 ≤ Real.log (stirlingCorrection n) ∧
      Real.log (stirlingCorrection n) ≤ 1 / (12 * n) := by
  constructor
  · exact Real.log_nonneg (one_le_stirlingCorrection hn)
  · apply (Real.log_le_iff_le_exp (stirlingCorrection_pos hn)).mpr
    exact stirlingCorrection_le_exp hn

lemma log_stirlingCorrection_le_of_le {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m) :
    Real.log (stirlingCorrection m) ≤ 1 / (12 * n) := by
  apply (log_stirlingCorrection_bounds (lt_of_lt_of_le hn hnm)).2.trans
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnm) (by norm_num)

lemma binomialStirlingCorrection_pos {K n : ℕ} (hK : 0 < K) (hn : 0 < n) :
    0 < binomialStirlingCorrection K n := by
  unfold binomialStirlingCorrection
  exact div_pos (stirlingCorrection_pos (Nat.mul_pos (Nat.succ_pos K) hn))
    (mul_pos (stirlingCorrection_pos hn) (stirlingCorrection_pos (Nat.mul_pos hK hn)))

/-- The logarithmic error is bounded with an absolute constant, independently
of the positive factor count `K`. -/
lemma binomialStirlingCorrection_log_bounds {K n : ℕ} (hK : 0 < K) (hn : 0 < n) :
    -(1 / (6 * (n : ℝ))) ≤ Real.log (binomialStirlingCorrection K n) ∧
      Real.log (binomialStirlingCorrection K n) ≤ 1 / (12 * (n : ℝ)) := by
  have hKn : n ≤ K * n := by nlinarith
  have hK1n : n ≤ (K + 1) * n := by nlinarith
  have hlog : Real.log (binomialStirlingCorrection K n) =
      Real.log (stirlingCorrection ((K + 1) * n)) -
        Real.log (stirlingCorrection n) - Real.log (stirlingCorrection (K * n)) := by
    unfold binomialStirlingCorrection
    rw [Real.log_div (stirlingCorrection_pos (Nat.mul_pos (Nat.succ_pos K) hn)).ne'
      (mul_pos (stirlingCorrection_pos hn) (stirlingCorrection_pos (Nat.mul_pos hK hn))).ne',
      Real.log_mul (stirlingCorrection_pos hn).ne'
        (stirlingCorrection_pos (Nat.mul_pos hK hn)).ne']
    ring
  have hA := log_stirlingCorrection_bounds (Nat.mul_pos (Nat.succ_pos K) hn)
  have hB := log_stirlingCorrection_bounds hn
  have hC := log_stirlingCorrection_bounds (Nat.mul_pos hK hn)
  have hAu := log_stirlingCorrection_le_of_le hn hK1n
  have hCu := log_stirlingCorrection_le_of_le hn hKn
  have htwo : 2 * (1 / (12 * (n : ℝ))) = 1 / (6 * (n : ℝ)) := by ring
  rw [hlog]
  constructor <;> linarith

lemma binomialStirlingCorrection_exp_bounds {K n : ℕ} (hK : 0 < K) (hn : 0 < n) :
    Real.exp (-(1 / (6 * (n : ℝ)))) ≤ binomialStirlingCorrection K n ∧
      binomialStirlingCorrection K n ≤ Real.exp (1 / (12 * (n : ℝ))) := by
  have h := binomialStirlingCorrection_log_bounds hK hn
  constructor
  · simpa only [Real.exp_log (binomialStirlingCorrection_pos hK hn)] using
      Real.exp_le_exp.mpr h.1
  · exact (Real.log_le_iff_le_exp (binomialStirlingCorrection_pos hK hn)).mp h.2

/-- A fully explicit relative error estimate, uniform over every `K ≥ 1`. -/
lemma binomialStirlingCorrection_error {K n : ℕ} (hK : 0 < K) (hn : 0 < n) :
    |binomialStirlingCorrection K n - 1| ≤ 1 / (3 * (n : ℝ)) := by
  have hbounds := binomialStirlingCorrection_log_bounds hK hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have habs : |Real.log (binomialStirlingCorrection K n)| ≤ 1 / (6 * (n : ℝ)) := by
    apply abs_le.mpr
    constructor
    · exact hbounds.1
    · have hden : (1 : ℝ) / (12 * n) ≤ 1 / (6 * n) := by
        apply one_div_le_one_div_of_le (by positivity)
        linarith
      exact hbounds.2.trans hden
  have hsmall : |Real.log (binomialStirlingCorrection K n)| ≤ 1 := by
    apply habs.trans
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 6 * n)).mpr
    nlinarith
  have hexp := Real.abs_exp_sub_one_le hsmall
  rw [Real.exp_log (binomialStirlingCorrection_pos hK hn)] at hexp
  calc
    _ ≤ 2 * |Real.log (binomialStirlingCorrection K n)| := hexp
    _ ≤ 2 * (1 / (6 * (n : ℝ))) := mul_le_mul_of_nonneg_left habs (by norm_num)
    _ = 1 / (3 * (n : ℝ)) := by ring

lemma binomialStirlingMain_pos {K n : ℕ} (hK : 0 < K) (hn : 0 < n) :
    0 < binomialStirlingMain K n := by
  unfold binomialStirlingMain
  exact div_pos (stirlingFactorialMain_pos (Nat.mul_pos (Nat.succ_pos K) hn))
    (mul_pos (stirlingFactorialMain_pos hn) (stirlingFactorialMain_pos (Nat.mul_pos hK hn)))

lemma choose_normalized_eq_stirlingCorrection {K n : ℕ} (hK : 0 < K) (hn : 0 < n) :
    (((K + 1) * n).choose n : ℝ) /
      (lambda K ^ n * Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * n))) =
        binomialStirlingCorrection K n := by
  rw [← binomialStirlingMain_eq hK hn, choose_eq_stirlingMain_mul_correction hK hn]
  exact mul_div_cancel_left₀ _ (binomialStirlingMain_pos hK hn).ne'

/-- The normalized saddle atom has a square-root bound uniform in the factor count. -/
theorem choose_normalized_upper {K n : ℕ} (hK : 0 < K) (hn : 0 < n) :
    (((K + 1) * n).choose n : ℝ) / lambda K ^ n ≤
      Real.exp 1 * Real.sqrt (2 / Real.pi) * ((n : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hkp : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcorr : binomialStirlingCorrection K n ≤ Real.exp 1 :=
    (binomialStirlingCorrection_exp_bounds hK hn).2.trans
      (Real.exp_le_exp.mpr ((div_le_one (by positivity)).2 (by linarith)))
  have hfrac : ((K : ℝ) + 1) / (2 * Real.pi * K * n) ≤
      (2 / Real.pi) / ((n : ℝ) + 1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    rw [show (2 / Real.pi) * (2 * Real.pi * (K : ℝ) * n) = (2 * K) * (2 * n) by
      field_simp [Real.pi_ne_zero]]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  let z := Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * n))
  have hz : 0 < z := by dsimp [z]; positivity
  have hnorm := choose_normalized_eq_stirlingCorrection hK hn
  rw [div_mul_eq_div_div] at hnorm
  rw [(div_eq_iff hz.ne').mp hnorm]
  have hzbound : z ≤ Real.sqrt (2 / Real.pi) * ((n : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
    apply (Real.sqrt_le_sqrt hfrac).trans_eq
    rw [Real.sqrt_div (by positivity : 0 ≤ 2 / Real.pi), div_eq_mul_inv]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity : 0 ≤ (n : ℝ) + 1)]
    congr 1
    ring
  rw [mul_assoc]
  exact mul_le_mul hcorr hzbound hz.le (Real.exp_pos 1).le

end
end GinibreProducts
