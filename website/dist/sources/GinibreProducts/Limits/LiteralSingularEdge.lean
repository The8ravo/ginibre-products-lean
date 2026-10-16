import GinibreProducts.Limits.SingularEdgeConvolution
import GinibreProducts.Decorations.LiteralEdgeCoefficient
import GinibreProducts.Decorations.BivariateCoefficientConvolution

/-!
# The actual literal singular edge, with its own exact critical mass

The side prefixes contain the two original end records and one retained
corner on each side.  Their finite multiplier is the actual chain multiplier.
The relative error below is independent of every entry of that literal data.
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
  have h := bivariateWeightedTerm_mul_le_total_sideWeight (rho K) d.multiplierSeries
    (bivariateFussPsi K)
    (mul_nonneg (sq_nonneg sideFiniteCoefficientConstant) (d.multiplierAmplitude_nonneg hK))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) (bCoefficientPrefactor_pos hK).le)
    (d.multiplierSeries_weightedCoefficient_bound hK)
    (fun i j => normalizedPsiCoefficient_nonneg hK i j)
    (fun i j => normalizedPsiCoefficient_le hK i j) x y
  exact h.trans_eq (by dsimp [literalSingularCoefficientConstant]; ring)

/-- The finite prefixes and actual chain multiplier multiply the genuine
singular coefficient by their exact critical value, with one common relative
modulus.  A zero decoration mass causes no division or exceptional case. -/
theorem literal_singular_edge_coefficient_error {K L M x y : ℕ}
    (hK : 0 < K) (hL : 0 < L) (hML : 2 * M ≤ L)
    (hx : L + M ≤ x) (hy : L + M ≤ y) (d : LiteralBlockEdgeData K) :
    |bivariateWeightedTerm (rho K) (d.multiplierSeries * bivariateFussPsi K) (x, y) -
      d.multiplierAmplitude * bCoefficientPrefactor K * sideWeight (x + y)| ≤
      (d.multiplierAmplitude * (bCoefficientPrefactor K * sideWeight (x + y))) *
        (((44 + 6 * (M : ℝ)) / (L : ℝ)) +
          25932 * sideFiniteCoefficientConstant ^ 2 * ((M : ℝ) + 1) ^ (-1 / 2 : ℝ)) := by
  let q : ℕ × ℕ → ℝ := bivariateWeightedTerm (rho K) d.multiplierSeries
  have hMass : (∑' p, q p) = d.multiplierAmplitude := d.weightedMass_multiplierSeries hK
  have hBound (p : ℕ × ℕ) : q p ≤
      (sideFiniteCoefficientConstant ^ 2 * d.multiplierAmplitude) *
        (sideWeight p.1 * sideWeight p.2) := by
    exact (d.multiplierSeries_weightedCoefficient_bound hK p.1 p.2).trans_eq (by ring)
  have h := psiCoefficientConvolution_error hK hL hML hx hy q d.multiplierAmplitude
    (sideFiniteCoefficientConstant ^ 2) (d.multiplierAmplitude_nonneg hK)
    (sq_nonneg sideFiniteCoefficientConstant)
    (fun p => d.multiplierSeries_weightedTerm_nonneg hK p.1 p.2) hMass hBound
  have hExact : psiCoefficientConvolution K q x y =
      bivariateWeightedTerm (rho K) (d.multiplierSeries * bivariateFussPsi K) (x, y) := by
    exact (Decorations.bivariateWeightedTerm_mul_range
      (rho K) d.multiplierSeries (bivariateFussPsi K) x y).symm
  rw [hExact] at h
  exact h

end
end GinibreProducts.Limits
