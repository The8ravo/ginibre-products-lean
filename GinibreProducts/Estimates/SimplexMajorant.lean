import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Endpoint estimates for the Dirichlet majorant on the one dimensional
simplex.  These are ordinary Lebesgue integrals; convergence is proved before
the estimates are applied.  The exponent `-3/4` gives an explicit fourth-root
bound for either boundary strip. -/

set_option autoImplicit false
open Set MeasureTheory intervalIntegral

namespace GinibreProducts
noncomputable section

/-- The two-coordinate Dirichlet kernel in the coordinate with the last
simplex coordinate omitted. -/
def betaKernel (a b x : ℝ) : ℝ := x ^ a * (1 - x) ^ b

theorem betaKernel_reflect (a b x : ℝ) :
    betaKernel a b (1 - x) = betaKernel b a x := by
  simp only [betaKernel, sub_sub_cancel]
  exact mul_comm _ _

private theorem intervalIntegrable_betaKernel_left (a b : ℝ) (ha : -1 < a) :
    IntervalIntegrable (betaKernel a b) volume 0 (1 / 2 : ℝ) := by
  apply (intervalIntegral.intervalIntegrable_rpow' ha).mul_continuousOn
  apply (continuousOn_const.sub continuousOn_id).rpow_const
  intro x hx
  left
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
  have : 0 < 1 - x := by linarith [hx.2]
  exact this.ne'

/-- Both endpoint singularities of the beta kernel are integrable whenever
their exponents are greater than `-1`. -/
theorem intervalIntegrable_betaKernel (a b : ℝ) (ha : -1 < a) (hb : -1 < b) :
    IntervalIntegrable (betaKernel a b) volume 0 1 := by
  refine (intervalIntegrable_betaKernel_left a b ha).trans ?_
  have h := ((intervalIntegrable_betaKernel_left b a hb).comp_sub_left 1).symm
  simpa only [betaKernel_reflect, sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]
    using h

theorem integrableOn_betaKernel (a b : ℝ) (ha : -1 < a) (hb : -1 < b) :
    IntegrableOn (betaKernel a b) (Ioo 0 1) := by
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
    (intervalIntegrable_betaKernel a b ha hb)

theorem betaKernel_nonneg (a b : ℝ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    0 ≤ betaKernel a b x :=
  mul_nonneg (Real.rpow_nonneg hx.1 _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _)

/-- The exponent used in the absolute face-integral majorant. -/
def quarterBetaKernel (x : ℝ) : ℝ := betaKernel (-(3 : ℝ) / 4) (-(3 : ℝ) / 4) x

@[simp] theorem quarterBetaKernel_reflect (x : ℝ) :
    quarterBetaKernel (1 - x) = quarterBetaKernel x :=
  betaKernel_reflect _ _ _

theorem intervalIntegrable_quarterBetaKernel :
    IntervalIntegrable quarterBetaKernel volume 0 1 :=
  intervalIntegrable_betaKernel _ _ (by norm_num) (by norm_num)

theorem integrableOn_quarterBetaKernel :
    IntegrableOn quarterBetaKernel (Ioo 0 1) :=
  integrableOn_betaKernel _ _ (by norm_num) (by norm_num)

theorem quarterBetaKernel_nonneg {x : ℝ} (hx : x ∈ Icc 0 1) :
    0 ≤ quarterBetaKernel x := betaKernel_nonneg _ _ hx

/-- The exact integral of a single quarter-power singularity. -/
theorem integral_quarterPower (η : ℝ) :
    (∫ x in (0 : ℝ)..η, x ^ (-(3 : ℝ) / 4)) = 4 * η ^ ((1 : ℝ) / 4) := by
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(3 : ℝ) / 4))]
  norm_num
  ring

theorem setIntegral_quarterPower {η : ℝ} (hη : 0 ≤ η) :
    (∫ x in Ioo (0 : ℝ) η, x ^ (-(3 : ℝ) / 4)) = 4 * η ^ ((1 : ℝ) / 4) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hη]
  exact integral_quarterPower η

private theorem half_rpow_neg_three_quarters_le_two :
    (1 / 2 : ℝ) ^ (-(3 : ℝ) / 4) ≤ 2 := by
  calc
    (1 / 2 : ℝ) ^ (-(3 : ℝ) / 4) ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    _ = 2 := by rw [Real.rpow_neg_one]; norm_num

theorem quarterBetaKernel_le_two_mul {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    quarterBetaKernel x ≤ 2 * x ^ (-(3 : ℝ) / 4) := by
  have hpow : (1 - x) ^ (-(3 : ℝ) / 4) ≤ 2 := by
    calc
      (1 - x) ^ (-(3 : ℝ) / 4) ≤ (1 / 2 : ℝ) ^ (-(3 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by norm_num)
      _ ≤ 2 := half_rpow_neg_three_quarters_le_two
  dsimp [quarterBetaKernel, betaKernel]
  nlinarith [mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hx (-(3 : ℝ) / 4))]

theorem intervalIntegrable_quarterBetaKernel_subinterval {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable quarterBetaKernel volume a b := by
  apply intervalIntegrable_quarterBetaKernel.mono_set
  rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact Icc_subset_Icc ha hb

/-- The left endpoint contributes at most a constant times the fourth root of
the width.  The constant is independent of that width. -/
theorem integral_quarterBetaKernel_left_le {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1 / 2) :
    (∫ x in (0 : ℝ)..η, quarterBetaKernel x) ≤ 8 * η ^ ((1 : ℝ) / 4) := by
  have hker := intervalIntegrable_quarterBetaKernel_subinterval (a := 0)
    le_rfl hη (show η ≤ 1 by linarith)
  have hpower : IntervalIntegrable (fun x : ℝ => 2 * x ^ (-(3 : ℝ) / 4))
      volume 0 η := (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 2
  have hbound := intervalIntegral.integral_mono_on_of_le_Ioo hη hker hpower
    (fun x hx => quarterBetaKernel_le_two_mul hx.1.le (le_trans hx.2.le hη'))
  rw [intervalIntegral.integral_const_mul, integral_quarterPower] at hbound
  nlinarith

theorem setIntegral_quarterBetaKernel_left_le {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1 / 2) :
    (∫ x in Ioo (0 : ℝ) η, quarterBetaKernel x) ≤ 8 * η ^ ((1 : ℝ) / 4) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hη]
  exact integral_quarterBetaKernel_left_le hη hη'

theorem integral_quarterBetaKernel_right_eq_left (η : ℝ) :
    (∫ x in (1 - η)..(1 : ℝ), quarterBetaKernel x) =
      ∫ x in (0 : ℝ)..η, quarterBetaKernel x := by
  simpa only [quarterBetaKernel_reflect, sub_zero] using
    (intervalIntegral.integral_comp_sub_left quarterBetaKernel (a := 0) (b := η) 1).symm

theorem integral_quarterBetaKernel_right_le {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1 / 2) :
    (∫ x in (1 - η)..(1 : ℝ), quarterBetaKernel x) ≤ 8 * η ^ ((1 : ℝ) / 4) := by
  rw [integral_quarterBetaKernel_right_eq_left]
  exact integral_quarterBetaKernel_left_le hη hη'

theorem setIntegral_quarterBetaKernel_right_le {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1 / 2) :
    (∫ x in Ioo (1 - η) (1 : ℝ), quarterBetaKernel x) ≤ 8 * η ^ ((1 : ℝ) / 4) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : 1 - η ≤ 1)]
  exact integral_quarterBetaKernel_right_le hη hη'

end
end GinibreProducts
