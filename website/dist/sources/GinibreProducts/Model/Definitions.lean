import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring

/-! The exact real Gaussian model and normalizations of Theorem 1.1.
The expectation below is a Bochner integral, not a combinatorial definition.
Integrability is proved in a separate module. -/

set_option autoImplicit false
open scoped BigOperators
open MeasureTheory ProbabilityTheory Filter

namespace GinibreProducts
noncomputable section

abbrev Coordinate (N K : ℕ) := Fin K × Fin N × Fin N
abbrev Sample (N K : ℕ) := Coordinate N K → ℝ
abbrev SquareMatrix (N : ℕ) := Matrix (Fin N) (Fin N) ℝ

def gaussianMeasure (N K : ℕ) : Measure (Sample N K) :=
  Measure.pi (fun _ : Coordinate N K => gaussianReal 0 1)

instance gaussianMeasure_isProbability (N K : ℕ) :
    IsProbabilityMeasure (gaussianMeasure N K) := by
  unfold gaussianMeasure
  infer_instance

def rawMatrix (N K : ℕ) (a : Fin K) (ω : Sample N K) : SquareMatrix N :=
  fun i j => ω (a, i, j)

def scaledMatrix (N K : ℕ) (a : Fin K) (ω : Sample N K) : SquareMatrix N :=
  fun i j => (Real.sqrt (N : ℝ))⁻¹ * rawMatrix N K a ω i j

/-- `List.ofFn` enumerates factors in increasing index order. -/
def productMatrix (N K : ℕ) (ω : Sample N K) : SquareMatrix N :=
  (List.ofFn (fun a : Fin K => scaledMatrix N K a ω)).prod

def gramMatrix (N K : ℕ) (ω : Sample N K) : SquareMatrix N :=
  productMatrix N K ω * (productMatrix N K ω).transpose

def lambda (K : ℕ) : ℝ :=
  ((K : ℝ) + 1) ^ (K + 1) / (K : ℝ) ^ K

def rho (K : ℕ) : ℝ := (lambda K)⁻¹
def tau (K : ℕ) : ℝ := ((K : ℝ) + 1) / (K : ℝ)
def alpha (K : ℕ) : ℝ :=
  (2 * ((K : ℝ) + 1)) ^ (1 / 3 : ℝ) / (K : ℝ)
def edgeScale (N K : ℕ) : ℝ := alpha K * (N : ℝ) ^ (2 / 3 : ℝ)
def matchRatio (K : ℕ) : ℝ := alpha 1 / alpha K
def matchedPower (K n : ℕ) : ℕ := ⌊matchRatio K * (n : ℝ)⌋₊
def matchedPowers {s : ℕ} (K : ℕ) (n : Fin s → ℕ) : Fin s → ℕ :=
  fun j => matchedPower K (n j)

def normalizedTrace (N K n : ℕ) (ω : Sample N K) : ℝ :=
  (lambda K)⁻¹ ^ n * Matrix.trace (gramMatrix N K ω ^ n)

def mixedTraceIntegrand {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (ω : Sample N K) : ℝ := ∏ j, normalizedTrace N K (n j) ω

def mixedTraceMoment {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) : ℝ :=
  ∫ ω, mixedTraceIntegrand N K n ω ∂gaussianMeasure N K

def powerWindow {s : ℕ} (N K : ℕ) (ε M : ℝ) (n : Fin s → ℕ) : Prop :=
  ∀ j, 0 < n j ∧ ε ≤ (n j : ℝ) / edgeScale N K ∧
    (n j : ℝ) / edgeScale N K ≤ M

def sublinearFactors (K : ℕ → ℕ) : Prop :=
  (∀ N, 0 < N → 0 < K N) ∧
    Tendsto (fun N : ℕ => (K N : ℝ) / (N : ℝ)) atTop (nhds 0)

/-- The epsilon/eventually conclusion; the eventual threshold is independent of `n`. -/
def WishartComparisonUniform (K : ℕ → ℕ) (s : ℕ) (ε M : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
    ∀ n : Fin s → ℕ, powerWindow N (K N) ε M n →
      |mixedTraceMoment N (K N) n -
        mixedTraceMoment N 1 (matchedPowers (K N) n)| < η

/-- The full target is a proposition. No theorem asserting it is supplied here. -/
def MainTheoremStatement : Prop :=
  ∀ K : ℕ → ℕ, sublinearFactors K →
    ∀ s : ℕ, 0 < s → ∀ ε M : ℝ, 0 < ε → ε < M →
      WishartComparisonUniform K s ε M

end
end GinibreProducts
