import GinibreProducts.Series.LogAlgebraGeneral

/-!
# Algebra of the formal power-series logarithm

The identities here concern series over `ℚ` with constant coefficient one.
They are formal identities; no analytic convergence is involved.
-/

namespace GinibreProducts.Series

noncomputable section

open PowerSeries

/-- The derivative of `log(1+X)` is the formal inverse of `1+X`. -/
theorem derivative_log_mul_one_add_X :
    (d⁄dX ℚ (PowerSeries.log ℚ)) * (1 + X : ℚ⟦X⟧) = 1 := by
  exact derivative_log_mul_one_add_X_general

/-- Logarithmic differentiation without choosing a unit inverse. -/
theorem derivative_logOf_mul_self (f : ℚ⟦X⟧)
    (hf : constantCoeff f = 1) :
    (d⁄dX ℚ (PowerSeries.logOf f)) * f = d⁄dX ℚ f := by
  exact derivative_logOf_mul_self_general f hf

/-- `logOf` is additive on products in the constant-one subgroup. -/
theorem logOf_mul (f g : ℚ⟦X⟧)
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    PowerSeries.logOf (f * g) =
      PowerSeries.logOf f + PowerSeries.logOf g := by
  exact logOf_mul_general f g hf hg

/-- Integer powers pass through the formal logarithm. -/
theorem logOf_pow (f : ℚ⟦X⟧) (hf : constantCoeff f = 1) (K : ℕ) :
    PowerSeries.logOf (f ^ K) = (K : ℚ) • PowerSeries.logOf f := by
  exact logOf_pow_general_rat f hf K

/-- The defining substitution for `logOf` at a series of zero constant term. -/
theorem logOf_one_add (a : ℚ⟦X⟧) (_ha : constantCoeff a = 0) :
    PowerSeries.logOf (1 + a) = (PowerSeries.log ℚ).subst a := by
  simp [PowerSeries.logOf_eq]

/-- Formal logarithm commutes with substitution at a zero-constant series. -/
theorem logOf_subst (f a : ℚ⟦X⟧)
    (hf : constantCoeff f = 1) (ha : constantCoeff a = 0) :
    PowerSeries.logOf (f.subst a) = (PowerSeries.logOf f).subst a := by
  exact logOf_subst_general f a hf ha

end

end GinibreProducts.Series
