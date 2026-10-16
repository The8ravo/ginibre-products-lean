import GinibreProducts.Exceptional.CycleCoefficients
import GinibreProducts.Estimates.Stirling
import GinibreProducts.Model.ScaleAsymptotics

/-!
# Uniform asymptotics of the explicit two-face cycle coefficient

The three factorial corrections in each binomial coefficient give an error
uniform in the positive factor count.  This file concerns the explicit
closed form; identifying it with the actual Wick cycle class is a separate
combinatorial statement.
-/

set_option autoImplicit false

open Filter Topology

namespace GinibreProducts
noncomputable section

/-- The normalized explicit two-face cycle closed form. -/
def twoFaceCycleClosedTerm (K n₁ n₂ : ℕ) : ℝ :=
  (lambda K)⁻¹ ^ (n₁ + n₂) * (twoFaceCycleClosedForm K n₁ n₂ : ℝ)

/-- The common critical profile of the two-face exceptional cycle. -/
def twoFaceCycleCriticalProfile (x y : ℝ) : ℝ :=
  Real.sqrt (x * y) / (Real.pi * (x + y))

lemma twoFaceCycleCriticalProfile_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < twoFaceCycleCriticalProfile x y := by
  unfold twoFaceCycleCriticalProfile
  positivity

/-- The profile has a global bound on positive times. -/
lemma twoFaceCycleCriticalProfile_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    twoFaceCycleCriticalProfile x y ≤ 1 / (2 * Real.pi) := by
  have hroot : Real.sqrt (x * y) ≤ (x + y) / 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [sq_nonneg (x - y)]
  unfold twoFaceCycleCriticalProfile
  apply (div_le_div_iff₀ (by positivity : 0 < Real.pi * (x + y))
    (by positivity : 0 < 2 * Real.pi)).mpr
  have hscaled := mul_le_mul_of_nonneg_left hroot
    (by positivity : 0 ≤ 2 * Real.pi)
  nlinarith

/-- A common positive rescaling of both times leaves the profile unchanged. -/
lemma twoFaceCycleCriticalProfile_scale {x y a : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) :
    twoFaceCycleCriticalProfile (x / a) (y / a) =
      twoFaceCycleCriticalProfile x y := by
  have hprod : (x / a) * (y / a) = (x * y) / a ^ 2 := by ring
  have hroot : Real.sqrt ((x / a) * (y / a)) = Real.sqrt (x * y) / a := by
    rw [hprod, Real.sqrt_div (mul_nonneg hx.le hy.le), Real.sqrt_sq ha.le]
  unfold twoFaceCycleCriticalProfile
  rw [hroot]
  field_simp [ha.ne', (add_pos hx hy).ne', Real.pi_ne_zero]

private lemma cycle_sqrt_product {a x y : ℝ}
    (ha : 0 ≤ a) (hx : 0 ≤ x) :
    Real.sqrt (a / x) * Real.sqrt (a / y) = a / Real.sqrt (x * y) := by
  rw [Real.sqrt_div ha, Real.sqrt_div ha, ← mul_div_mul_comm,
    ← sq, Real.sq_sqrt ha, ← Real.sqrt_mul hx]

/-- Exact cancellation of the factor-dependent Stirling prefactors. -/
lemma twoFaceCycle_stirling_prefactor {k x y : ℝ}
    (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    2 * k * x * y / ((k + 1) * (x + y)) *
        Real.sqrt ((k + 1) / (2 * Real.pi * k * x)) *
        Real.sqrt ((k + 1) / (2 * Real.pi * k * y)) =
      twoFaceCycleCriticalProfile x y := by
  let a : ℝ := (k + 1) / (2 * Real.pi * k)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hxsplit : (k + 1) / (2 * Real.pi * k * x) = a / x := by
    dsimp [a]
    ring
  have hysplit : (k + 1) / (2 * Real.pi * k * y) = a / y := by
    dsimp [a]
    ring
  rw [hxsplit, hysplit, mul_assoc, cycle_sqrt_product ha hx.le]
  unfold twoFaceCycleCriticalProfile
  have hs : 0 < Real.sqrt (x * y) := Real.sqrt_pos.mpr (mul_pos hx hy)
  have hsq := Real.sq_sqrt (mul_nonneg hx.le hy.le)
  have hxy : x * y / Real.sqrt (x * y) = Real.sqrt (x * y) := by
    apply (div_eq_iff hs.ne').mpr
    nlinarith
  calc
    _ = (x * y / Real.sqrt (x * y)) / (Real.pi * (x + y)) := by
      dsimp [a]
      field_simp [hk.ne', (by positivity : k + 1 ≠ 0),
        (add_pos hx hy).ne', hs.ne', Real.pi_ne_zero]
    _ = _ := by rw [hxy]

/-- The explicit closed form is the profile times two Stirling corrections. -/
lemma twoFaceCycleClosedTerm_eq_stirling {K n₁ n₂ : ℕ}
    (hK : 0 < K) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    twoFaceCycleClosedTerm K n₁ n₂ =
      twoFaceCycleCriticalProfile (n₁ : ℝ) (n₂ : ℝ) *
        binomialStirlingCorrection K n₁ * binomialStirlingCorrection K n₂ := by
  have hlam : lambda K ≠ 0 := (lambda_pos hK).ne'
  have hcancel : (lambda K)⁻¹ ^ (n₁ + n₂) *
      lambda K ^ n₁ * lambda K ^ n₂ = 1 := by
    rw [mul_assoc, ← pow_add, inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero _ hlam)
  have hpre := twoFaceCycle_stirling_prefactor (Nat.cast_pos.mpr hK)
    (Nat.cast_pos.mpr hn₁) (Nat.cast_pos.mpr hn₂)
  unfold twoFaceCycleClosedTerm twoFaceCycleClosedForm
  push_cast
  rw [choose_eq_stirlingMain_mul_correction hK hn₁,
    choose_eq_stirlingMain_mul_correction hK hn₂,
    binomialStirlingMain_eq hK hn₁, binomialStirlingMain_eq hK hn₂]
  calc
    _ = ((lambda K)⁻¹ ^ (n₁ + n₂) * lambda K ^ n₁ * lambda K ^ n₂) *
        (2 * (K : ℝ) * (n₁ : ℝ) * (n₂ : ℝ) /
          (((K : ℝ) + 1) * ((n₁ : ℝ) + (n₂ : ℝ))) *
          Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * n₁)) *
          Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * n₂))) *
        binomialStirlingCorrection K n₁ * binomialStirlingCorrection K n₂ := by ring
    _ = _ := by rw [hcancel, one_mul, hpre]

private lemma cycle_correction_product_error {a b e f : ℝ}
    (ha : |a - 1| ≤ e) (hb : |b - 1| ≤ f) :
    |a * b - 1| ≤ e + f + e * f := by
  have he : 0 ≤ e := (abs_nonneg _).trans ha
  have hf : 0 ≤ f := (abs_nonneg _).trans hb
  calc
    |a * b - 1| = |(a - 1) + (b - 1) + (a - 1) * (b - 1)| := by
      congr 1
      ring
    _ ≤ |(a - 1) + (b - 1)| + |(a - 1) * (b - 1)| := abs_add_le _ _
    _ ≤ (|a - 1| + |b - 1|) + |a - 1| * |b - 1| := by
      rw [abs_mul]
      exact add_le_add (abs_add_le (a - 1) (b - 1)) (le_refl (|a - 1| * |b - 1|))
    _ ≤ e + f + e * f :=
      add_le_add (add_le_add ha hb) (mul_le_mul ha hb (abs_nonneg _) he)

/-- Relative error of the normalized closed form, with no restriction on
how the positive factor count depends on the two powers. -/
theorem twoFaceCycleClosedTerm_relative_error {K n₁ n₂ : ℕ}
    (hK : 0 < K) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    |twoFaceCycleClosedTerm K n₁ n₂ /
        twoFaceCycleCriticalProfile (n₁ : ℝ) (n₂ : ℝ) - 1| ≤
      1 / (3 * (n₁ : ℝ)) + 1 / (3 * (n₂ : ℝ)) +
        1 / (3 * (n₁ : ℝ)) * (1 / (3 * (n₂ : ℝ))) := by
  have hp := (twoFaceCycleCriticalProfile_pos
    (Nat.cast_pos.mpr hn₁) (Nat.cast_pos.mpr hn₂)).ne'
  rw [twoFaceCycleClosedTerm_eq_stirling hK hn₁ hn₂]
  have hdiv : twoFaceCycleCriticalProfile (n₁ : ℝ) (n₂ : ℝ) *
      binomialStirlingCorrection K n₁ * binomialStirlingCorrection K n₂ /
      twoFaceCycleCriticalProfile (n₁ : ℝ) (n₂ : ℝ) =
      binomialStirlingCorrection K n₁ * binomialStirlingCorrection K n₂ := by
    field_simp [hp]
  rw [hdiv]
  exact cycle_correction_product_error (binomialStirlingCorrection_error hK hn₁)
    (binomialStirlingCorrection_error hK hn₂)

/-- Pointwise two-face error, uniform over every positive factor count. -/
theorem twoFaceCycleClosedTerm_pointwise_bound {K n₁ n₂ : ℕ}
    (hK : 0 < K) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    |twoFaceCycleClosedTerm K n₁ n₂ -
        twoFaceCycleCriticalProfile (n₁ : ℝ) (n₂ : ℝ)| ≤
      twoFaceCycleCriticalProfile (n₁ : ℝ) (n₂ : ℝ) *
        (1 / (3 * (n₁ : ℝ)) + 1 / (3 * (n₂ : ℝ)) +
          1 / (3 * (n₁ : ℝ)) * (1 / (3 * (n₂ : ℝ)))) := by
  have hp := (twoFaceCycleCriticalProfile_pos
    (Nat.cast_pos.mpr hn₁) (Nat.cast_pos.mpr hn₂)).le
  have herr := cycle_correction_product_error
    (binomialStirlingCorrection_error hK hn₁)
    (binomialStirlingCorrection_error hK hn₂)
  rw [twoFaceCycleClosedTerm_eq_stirling hK hn₁ hn₂]
  have hfac : twoFaceCycleCriticalProfile (n₁ : ℝ) (n₂ : ℝ) *
        binomialStirlingCorrection K n₁ * binomialStirlingCorrection K n₂ -
        twoFaceCycleCriticalProfile (n₁ : ℝ) (n₂ : ℝ) =
      twoFaceCycleCriticalProfile (n₁ : ℝ) (n₂ : ℝ) *
        (binomialStirlingCorrection K n₁ * binomialStirlingCorrection K n₂ - 1) := by ring
  rw [hfac, abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left herr hp

/-- A convenient uniform bound needs only the lower endpoint of the window. -/
theorem twoFaceCycleClosedTerm_window_error {N K n₁ n₂ : ℕ} {ε : ℝ}
    (hN : 0 < N) (hK : 0 < K) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hε : 0 < ε)
    (hl₁ : ε ≤ (n₁ : ℝ) / edgeScale N K)
    (hl₂ : ε ≤ (n₂ : ℝ) / edgeScale N K) :
    |twoFaceCycleClosedTerm K n₁ n₂ -
        twoFaceCycleCriticalProfile ((n₁ : ℝ) / edgeScale N K)
          ((n₂ : ℝ) / edgeScale N K)| ≤
      (1 / (Real.pi * ε)) / edgeScale N K := by
  let a := edgeScale N K
  let e₁ : ℝ := 1 / (3 * (n₁ : ℝ))
  let e₂ : ℝ := 1 / (3 * (n₂ : ℝ))
  have ha : 0 < a := edgeScale_pos hN hK
  have hn₁r : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hn₂r : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
  have hn₂one : (1 : ℝ) ≤ n₂ := by exact_mod_cast hn₂
  have he₁ : 0 ≤ e₁ := by dsimp [e₁]; positivity
  have he₂ : 0 ≤ e₂ := by dsimp [e₂]; positivity
  have he₂one : e₂ ≤ 1 := by
    dsimp [e₂]
    apply (div_le_one (by positivity : (0 : ℝ) < 3 * n₂)).mpr
    linarith
  have he₁bound : e₁ ≤ 1 / (3 * (ε * a)) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ ha).mp hl₁) (by norm_num)
  have he₂bound : e₂ ≤ 1 / (3 * (ε * a)) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ ha).mp hl₂) (by norm_num)
  have herrbound : e₁ + e₂ + e₁ * e₂ ≤ 2 / (ε * a) := by
    have hmul : e₁ * e₂ ≤ e₁ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left he₂one he₁
    have hsum : e₁ + e₂ + e₁ * e₂ ≤ 1 / (ε * a) := by
      calc
        _ ≤ 3 * (1 / (3 * (ε * a))) := by linarith
        _ = 1 / (ε * a) := by ring
    exact hsum.trans (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2)
      (by positivity : 0 ≤ ε * a))
  have hprof := twoFaceCycleCriticalProfile_le hn₁r hn₂r
  rw [twoFaceCycleCriticalProfile_scale hn₁r hn₂r ha]
  calc
    _ ≤ twoFaceCycleCriticalProfile (n₁ : ℝ) (n₂ : ℝ) *
        (e₁ + e₂ + e₁ * e₂) := twoFaceCycleClosedTerm_pointwise_bound hK hn₁ hn₂
    _ ≤ (1 / (2 * Real.pi)) * (e₁ + e₂ + e₁ * e₂) :=
      mul_le_mul_of_nonneg_right hprof (by positivity)
    _ ≤ (1 / (2 * Real.pi)) * (2 / (ε * a)) :=
      mul_le_mul_of_nonneg_left herrbound (by positivity)
    _ = (1 / (Real.pi * ε)) / a := by ring

/-- The moving-window limit of the explicit closed form.  Its threshold is
uniform over both positive powers and all factor counts in the sequence. -/
theorem twoFaceCycleClosedTerm_uniform_critical {K : ℕ → ℕ}
    (hK : sublinearFactors K) {ε : ℝ} (hε : 0 < ε) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      ∀ n₁ n₂ : ℕ, 0 < n₁ → 0 < n₂ →
        ε ≤ (n₁ : ℝ) / edgeScale N (K N) →
        ε ≤ (n₂ : ℝ) / edgeScale N (K N) →
          |twoFaceCycleClosedTerm (K N) n₁ n₂ -
            twoFaceCycleCriticalProfile ((n₁ : ℝ) / edgeScale N (K N))
              ((n₂ : ℝ) / edgeScale N (K N))| < η := by
  intro η hη
  let D : ℝ := 1 / (Real.pi * ε)
  have hzero : Tendsto (fun N : ℕ => D / edgeScale N (K N)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds.mul (edgeScale_inv_tendsto_zero hK) :
      Tendsto (fun N : ℕ => D * (edgeScale N (K N))⁻¹) atTop (𝓝 (D * 0)))
    simpa only [mul_zero, div_eq_mul_inv] using h
  have hsmall : ∀ᶠ N : ℕ in atTop, D / edgeScale N (K N) < η :=
    hzero.eventually (eventually_lt_nhds hη)
  filter_upwards [hsmall, eventually_gt_atTop 0] with
    N hsmallN hN n₁ n₂ hn₁ hn₂ hl₁ hl₂
  exact (twoFaceCycleClosedTerm_window_error hN (hK.1 N hN)
    hn₁ hn₂ hε hl₁ hl₂).trans_lt hsmallN

end
end GinibreProducts
