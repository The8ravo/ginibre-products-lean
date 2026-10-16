import GinibreProducts.Decorations.LiteralEdgeCoefficient
import GinibreProducts.Decorations.BivariateCoefficientConvolution

/-!
# The actual finite multiplier followed by the singular chain

The finite multiplier contains both literal end chains and one retained
corner per side.  Its own critical amplitude is kept until the proved
matrix bound is applied.  This supplies the same inverse color factor as
the regular branch.
-/

set_option autoImplicit false

namespace GinibreProducts.Decorations
noncomputable section

/-- One absolute constant for the regular, direct, and singular branches. -/
def literalEdgeCoefficientConstant : ℝ :=
  (12 * (24 : ℝ) ^ 2) * sideFiniteCoefficientConstant ^ 2

theorem literalEdgeCoefficientConstant_pos : 0 < literalEdgeCoefficientConstant := by
  unfold literalEdgeCoefficientConstant
  exact mul_pos (by norm_num) (pow_pos sideFiniteCoefficientConstant_pos 2)

theorem sideFiniteCoefficientConstant_sq_le_literalEdgeCoefficientConstant :
    sideFiniteCoefficientConstant ^ 2 ≤ literalEdgeCoefficientConstant := by
  unfold literalEdgeCoefficientConstant
  nlinarith [sq_nonneg sideFiniteCoefficientConstant]

namespace LiteralBlockEdgeData

variable {K : ℕ} (d : LiteralBlockEdgeData K)

def singularSeries : BivariateSeries ℝ :=
  d.multiplierSeries * bivariateFussPsi K

theorem singularSeries_weightedTerm_nonneg (hK : 0 < K) (x y : ℕ) :
    0 ≤ bivariateWeightedTerm (rho K) d.singularSeries (x, y) := by
  unfold singularSeries
  rw [bivariateWeightedTerm_mul_range]
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (d.multiplierSeries_weightedTerm_nonneg hK i j)
    (mul_nonneg (bivariateFussPsi_nonnegative (R := ℝ) K (x - i) (y - j))
      (pow_nonneg (rho_pos hK).le _))

/-- The exact multiplier amplitude is still present before any color bound. -/
theorem singularSeries_weightedCoefficient_bound (hK : 0 < K) (x y : ℕ) :
    bivariateWeightedTerm (rho K) d.singularSeries (x, y) ≤
      literalEdgeCoefficientConstant * d.multiplierAmplitude /
        ((K : ℝ) + 1) * sideWeight (x + y) := by
  have hamp : 0 ≤ d.multiplierAmplitude :=
    mul_nonneg (d.rawCornerMass_nonneg hK) (multiplierMassMatrix_bounds hK _ _).1
  have h := bivariateWeightedTerm_mul_fussPsi_bound hK d.multiplierSeries
    (mul_nonneg (sq_nonneg sideFiniteCoefficientConstant) hamp)
    (d.multiplierSeries_weightedCoefficient_bound hK) x y
  change bivariateWeightedTerm (rho K)
    (d.multiplierSeries * bivariateFussPsi K) (x, y) ≤ _
  exact h.trans_eq (by unfold literalEdgeCoefficientConstant; ring)

/-- The genuine multiplier matrix is at most one; no singular endpoint
mass is inserted into the raw end factors in this common envelope. -/
theorem singularSeries_weightedCoefficient_raw_bound (hK : 0 < K) (x y : ℕ) :
    bivariateWeightedTerm (rho K) d.singularSeries (x, y) ≤
      literalEdgeCoefficientConstant *
        (d.rawCornerMass / ((K : ℝ) + 1)) * sideWeight (x + y) := by
  calc
    _ ≤ literalEdgeCoefficientConstant * d.multiplierAmplitude /
        ((K : ℝ) + 1) * sideWeight (x + y) :=
      d.singularSeries_weightedCoefficient_bound hK x y
    _ ≤ literalEdgeCoefficientConstant * d.rawCornerMass /
        ((K : ℝ) + 1) * sideWeight (x + y) := by
      apply mul_le_mul_of_nonneg_right _ (sideWeight_nonneg _)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (d.multiplierAmplitude_le_rawCornerMass hK)
        literalEdgeCoefficientConstant_pos.le
    _ = _ := by ring

end LiteralBlockEdgeData
end
end GinibreProducts.Decorations
