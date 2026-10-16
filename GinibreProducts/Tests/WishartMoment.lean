import GinibreProducts.Model.Wishart
import GinibreProducts.Probability.RealWick
import Mathlib.Tactic.FieldSimp

/-! Exact first-moment checks for the actual one-factor Gaussian matrix model. -/

set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace GinibreProducts
noncomputable section

/-- The first normalized Wishart trace is a sum of the squared Gaussian entries. -/
theorem wishartNormalizedTrace_one_eq_sum_sq (N : ℕ) (ω : Sample N 1) :
    wishartNormalizedTrace N 1 ω =
      (4 : ℝ)⁻¹ * (N : ℝ)⁻¹ *
        ∑ i : Fin N, ∑ j : Fin N, rawMatrix N 1 0 ω i j ^ 2 := by
  simp [wishartNormalizedTrace, wishartMatrix, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, pow_two, mul_assoc]

/-- The first trace moment agrees exactly with the variance-one normalization. -/
theorem integral_normalizedTrace_wishart_one (N : ℕ) (hN : 0 < N) :
    (∫ ω : Sample N 1, normalizedTrace N 1 1 ω ∂gaussianMeasure N 1) =
      (N : ℝ) / 4 := by
  have hi (i j : Fin N) :
      Integrable (fun ω : Sample N 1 => rawMatrix N 1 0 ω i j ^ 2)
        (gaussianMeasure N 1) :=
    integrable_of_integral_eq_one (integral_rawMatrix_sq N 1 0 i j)
  have hsum (i : Fin N) :
      Integrable (fun ω : Sample N 1 =>
        ∑ j : Fin N, rawMatrix N 1 0 ω i j ^ 2) (gaussianMeasure N 1) :=
    integrable_finsetSum _ (fun j _ => hi i j)
  have hint (i : Fin N) :
      (∫ ω : Sample N 1, ∑ j : Fin N, rawMatrix N 1 0 ω i j ^ 2
        ∂gaussianMeasure N 1) = (N : ℝ) := by
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    simp
  simp_rw [normalizedTrace_one, wishartNormalizedTrace_one_eq_sum_sq]
  rw [integral_const_mul]
  rw [integral_finsetSum _ (fun i _ => hsum i)]
  simp_rw [hint]
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hNr]

/-- The public mixed-moment definition has the same exact first-moment value. -/
theorem mixedTraceMoment_wishart_one (N : ℕ) (hN : 0 < N) :
    mixedTraceMoment N 1 (fun _ : Fin 1 => 1) = (N : ℝ) / 4 := by
  simpa [mixedTraceMoment, mixedTraceIntegrand] using
    integral_normalizedTrace_wishart_one N hN

end
end GinibreProducts
