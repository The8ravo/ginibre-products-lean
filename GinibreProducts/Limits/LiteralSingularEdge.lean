import GinibreProducts.Limits.FiniteMultiplierConvolution
import GinibreProducts.Decorations.LiteralFiniteMultiplier

/-!
# The actual literal singular edge, with its own exact critical mass

The side prefixes contain the two original end records and one retained
corner on each side. Their actual finite expansion is a bounded general
Fuss multiplier. The general convolution theorem below supplies both the
boundary majorant and a relative error independent of that literal data.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits
noncomputable section

open Decorations

def literalSingularCoefficientConstant : ℝ :=
  (12 * (24 : ℝ) ^ 2) * sideFiniteCoefficientConstant ^ 2

theorem literalSingularCoefficientConstant_nonneg :
    0 ≤ literalSingularCoefficientConstant := by
  unfold literalSingularCoefficientConstant
  positivity

/-- A uniform boundary majorant measured against the actual singular
prefactor and the exact literal decoration mass. -/
theorem literal_singular_edge_coefficient_bound {K : ℕ} (hK : 0 < K)
    (d : LiteralBlockEdgeData K) (x y : ℕ) :
    bivariateWeightedTerm (rho K) (d.multiplierSeries * bivariateFussPsi K) (x, y) ≤
      literalSingularCoefficientConstant * d.multiplierAmplitude *
        bCoefficientPrefactor K * sideWeight (x + y) := by
  have h := d.finiteMultiplier.singular_coefficient_prefactor_bound hK
    d.finiteMultiplier_bounded x y
  rw [d.finiteMultiplier_series, d.finiteMultiplier_criticalMass hK] at h
  exact h

/-- The finite prefixes and actual chain multiplier multiply the genuine
singular coefficient by their exact critical value, with one common relative
modulus. A zero decoration mass causes no division or exceptional case. -/
theorem literal_singular_edge_coefficient_error {K L M x y : ℕ}
    (hK : 0 < K) (hL : 0 < L) (hML : 2 * M ≤ L)
    (hx : L + M ≤ x) (hy : L + M ≤ y) (d : LiteralBlockEdgeData K) :
    |bivariateWeightedTerm (rho K) (d.multiplierSeries * bivariateFussPsi K) (x, y) -
      d.multiplierAmplitude * bCoefficientPrefactor K * sideWeight (x + y)| ≤
      (d.multiplierAmplitude * (bCoefficientPrefactor K * sideWeight (x + y))) *
        (((44 + 6 * (M : ℝ)) / (L : ℝ)) +
          25932 * sideFiniteCoefficientConstant ^ 2 * ((M : ℝ) + 1) ^ (-1 / 2 : ℝ)) := by
  have h := d.finiteMultiplier.singular_coefficient_error hK hL hML hx hy
    d.finiteMultiplier_bounded
  rw [d.finiteMultiplier_series, d.finiteMultiplier_criticalMass hK] at h
  exact h

end
end GinibreProducts.Limits
