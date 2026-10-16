import GinibreProducts.Model.Definitions
import GinibreProducts.Probability.GaussianPolynomial

/-! Integrability of the actual real Ginibre trace products.
The symbolic matrices below are polynomial representatives of the matrices
in Model.Definitions. Evaluation is a ring homomorphism, so it respects the
ordered product, transpose, powers, trace, and finite trace products. -/

set_option autoImplicit false
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace GinibreProducts
noncomputable section

theorem gaussianMeasure_eq_finiteGaussianLaw (N K : ℕ) :
    gaussianMeasure N K = Probability.finiteGaussianLaw (Coordinate N K) := rfl

theorem gaussianMeasure_map_coordinate (N K : ℕ) (c : Coordinate N K) :
    (gaussianMeasure N K).map (fun ω : Sample N K => ω c) = gaussianReal 0 1 :=
  Probability.finiteGaussianLaw_map_coord c

theorem coordinate_hasLaw (N K : ℕ) (c : Coordinate N K) :
    HasLaw (fun ω : Sample N K => ω c) (gaussianReal 0 1)
      (gaussianMeasure N K) :=
  ⟨(measurable_pi_apply c).aemeasurable, gaussianMeasure_map_coordinate N K c⟩

/-- All entries of all matrix layers are jointly independent. -/
theorem coordinates_iIndepFun (N K : ℕ) :
    iIndepFun (fun c (ω : Sample N K) => ω c) (gaussianMeasure N K) :=
  Probability.finiteGaussianCoords_iIndep (Coordinate N K)

theorem memLp_coordinate (N K : ℕ) (c : Coordinate N K)
    (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω : Sample N K => ω c) p (gaussianMeasure N K) :=
  Probability.memLp_finiteGaussianCoord c p hp

@[simp] theorem integral_coordinate (N K : ℕ) (c : Coordinate N K) :
    (∫ ω : Sample N K, ω c ∂gaussianMeasure N K) = 0 := by
  rw [(coordinate_hasLaw N K c).integral_eq]
  exact integral_id_gaussianReal

namespace Probability

abbrev MatrixPolynomial (N K : ℕ) := MvPolynomial (Coordinate N K) ℝ

def rawMatrixPolynomial (N K : ℕ) (a : Fin K) :
    Matrix (Fin N) (Fin N) (MatrixPolynomial N K) :=
  fun i j => MvPolynomial.X (a, i, j)

def scaledMatrixPolynomial (N K : ℕ) (a : Fin K) :
    Matrix (Fin N) (Fin N) (MatrixPolynomial N K) :=
  fun i j => MvPolynomial.C ((Real.sqrt (N : ℝ))⁻¹) *
    rawMatrixPolynomial N K a i j

def productMatrixPolynomial (N K : ℕ) :
    Matrix (Fin N) (Fin N) (MatrixPolynomial N K) :=
  (List.ofFn (scaledMatrixPolynomial N K)).prod

def gramMatrixPolynomial (N K : ℕ) :
    Matrix (Fin N) (Fin N) (MatrixPolynomial N K) :=
  productMatrixPolynomial N K * (productMatrixPolynomial N K).transpose

def normalizedTracePolynomial (N K n : ℕ) : MatrixPolynomial N K :=
  MvPolynomial.C ((lambda K)⁻¹ ^ n) *
    Matrix.trace (gramMatrixPolynomial N K ^ n)

def mixedTracePolynomial {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) :
    MatrixPolynomial N K := ∏ j, normalizedTracePolynomial N K (n j)

@[simp] theorem eval_rawMatrixPolynomial (N K : ℕ) (a : Fin K)
    (ω : Sample N K) :
    (MvPolynomial.eval ω).mapMatrix (rawMatrixPolynomial N K a) =
      rawMatrix N K a ω := by
  ext i j
  simp [rawMatrixPolynomial, rawMatrix, RingHom.mapMatrix_apply, Matrix.map_apply]

@[simp] theorem eval_scaledMatrixPolynomial (N K : ℕ) (a : Fin K)
    (ω : Sample N K) :
    (MvPolynomial.eval ω).mapMatrix (scaledMatrixPolynomial N K a) =
      scaledMatrix N K a ω := by
  ext i j
  simp [scaledMatrixPolynomial, rawMatrixPolynomial, scaledMatrix, rawMatrix,
    RingHom.mapMatrix_apply, Matrix.map_apply]

@[simp] theorem eval_productMatrixPolynomial (N K : ℕ) (ω : Sample N K) :
    (MvPolynomial.eval ω).mapMatrix (productMatrixPolynomial N K) =
      productMatrix N K ω := by
  have hf : (MvPolynomial.eval ω).mapMatrix ∘ scaledMatrixPolynomial N K =
      fun a : Fin K => scaledMatrix N K a ω := by
    funext a
    exact eval_scaledMatrixPolynomial N K a ω
  unfold productMatrixPolynomial productMatrix
  rw [map_list_prod, List.map_ofFn, hf]

@[simp] theorem eval_gramMatrixPolynomial (N K : ℕ) (ω : Sample N K) :
    (MvPolynomial.eval ω).mapMatrix (gramMatrixPolynomial N K) =
      gramMatrix N K ω := by
  rw [gramMatrixPolynomial, map_mul, eval_productMatrixPolynomial]
  congr 1
  change (productMatrixPolynomial N K).transpose.map (MvPolynomial.eval ω) = _
  rw [Matrix.transpose_map]
  exact congrArg Matrix.transpose (eval_productMatrixPolynomial N K ω)

@[simp] theorem eval_normalizedTracePolynomial (N K n : ℕ) (ω : Sample N K) :
    MvPolynomial.eval ω (normalizedTracePolynomial N K n) =
      normalizedTrace N K n ω := by
  rw [normalizedTracePolynomial, map_mul, MvPolynomial.eval_C,
    AddMonoidHom.map_trace]
  change _ * Matrix.trace ((MvPolynomial.eval ω).mapMatrix
    (gramMatrixPolynomial N K ^ n)) = _
  rw [map_pow, eval_gramMatrixPolynomial]
  rfl

@[simp] theorem eval_mixedTracePolynomial {s : ℕ} (N K : ℕ)
    (n : Fin s → ℕ) (ω : Sample N K) :
    MvPolynomial.eval ω (mixedTracePolynomial N K n) =
      mixedTraceIntegrand N K n ω := by
  simp [mixedTracePolynomial, mixedTraceIntegrand]

end Probability

/-- Actual mixed normalized traces have finite expectation, for arbitrary
natural powers and every finite matrix size and number of factors. -/
theorem integrable_mixedTraceIntegrand {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) :
    Integrable (mixedTraceIntegrand N K n) (gaussianMeasure N K) := by
  have h := Probability.integrable_evalRealGaussianPolynomial
    (Probability.mixedTracePolynomial N K n)
  apply h.congr
  exact Filter.Eventually.of_forall fun ω =>
    Probability.eval_mixedTracePolynomial N K n ω

theorem integrable_normalizedTrace (N K n : ℕ) :
    Integrable (normalizedTrace N K n) (gaussianMeasure N K) := by
  have h := Probability.integrable_evalRealGaussianPolynomial
    (Probability.normalizedTracePolynomial N K n)
  apply h.congr
  exact Filter.Eventually.of_forall fun ω =>
    Probability.eval_normalizedTracePolynomial N K n ω

/-- The actual trace expectation is the explicitly evaluated Gaussian
polynomial functional. The left side retains the original matrix model. -/
theorem mixedTraceMoment_eq_gaussianPolynomialMoment {s : ℕ} (N K : ℕ)
    (n : Fin s → ℕ) :
    mixedTraceMoment N K n =
      (Probability.gaussianPolynomialMoment
        ((Probability.mixedTracePolynomial N K n).map Complex.ofRealHom)).re := by
  have h := Probability.integral_evalRealGaussianPolynomial
    (Probability.mixedTracePolynomial N K n)
  simpa only [mixedTraceMoment, gaussianMeasure_eq_finiteGaussianLaw,
    Probability.evalRealGaussianPolynomial,
    Probability.eval_mixedTracePolynomial] using h

end
end GinibreProducts
