import GinibreProducts.Model.Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace GinibreProducts
noncomputable section

/-- Real Wishart on the same canonical one-factor Gaussian space. -/
def wishartMatrix (N : ℕ) (ω : Sample N 1) : SquareMatrix N :=
  (N : ℝ)⁻¹ •
    (rawMatrix N 1 0 ω * (rawMatrix N 1 0 ω).transpose)

@[simp] theorem productMatrix_one (N : ℕ) (ω : Sample N 1) :
    productMatrix N 1 ω = scaledMatrix N 1 0 ω := by
  simp [productMatrix, List.ofFn_succ]

@[simp] theorem productMatrix_zero (N : ℕ) (ω : Sample N 0) :
    productMatrix N 0 ω = 1 := by
  simp [productMatrix]

theorem gramMatrix_one (N : ℕ) (ω : Sample N 1) :
    gramMatrix N 1 ω = wishartMatrix N ω := by
  have hs : (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹ = (N : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N)]
  ext i j
  simp only [gramMatrix, productMatrix_one, wishartMatrix, Matrix.mul_apply,
    scaledMatrix, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← hs]
  ring

def wishartNormalizedTrace (N n : ℕ) (ω : Sample N 1) : ℝ :=
  (4 : ℝ)⁻¹ ^ n * Matrix.trace (wishartMatrix N ω ^ n)

@[simp] theorem lambda_one_model : lambda 1 = 4 := by norm_num [lambda]

theorem normalizedTrace_one (N n : ℕ) (ω : Sample N 1) :
    normalizedTrace N 1 n ω = wishartNormalizedTrace N n ω := by
  simp [normalizedTrace, wishartNormalizedTrace, gramMatrix_one]

def wishartMixedMoment {s : ℕ} (N : ℕ) (n : Fin s → ℕ) : ℝ :=
  ∫ ω, ∏ j, wishartNormalizedTrace N (n j) ω ∂gaussianMeasure N 1

theorem mixedTraceMoment_one {s : ℕ} (N : ℕ) (n : Fin s → ℕ) :
    mixedTraceMoment N 1 n = wishartMixedMoment N n := by
  simp [mixedTraceMoment, mixedTraceIntegrand, normalizedTrace_one, wishartMixedMoment]

@[simp] theorem normalizedTrace_zero_power (N K : ℕ) (ω : Sample N K) :
    normalizedTrace N K 0 ω = N := by
  simp [normalizedTrace]

@[simp] theorem mixedTraceMoment_empty (N K : ℕ) (n : Fin 0 → ℕ) :
    mixedTraceMoment N K n = 1 := by
  simp [mixedTraceMoment, mixedTraceIntegrand, MeasureTheory.integral_const]

end
end GinibreProducts
