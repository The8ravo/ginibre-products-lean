import GinibreProducts.Probability.TraceExpansion
import GinibreProducts.Probability.RealWick
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Sigma.Order

/-! # Wick contraction of the actual ordered matrix trace

This module connects the algebraic path expansion to the Gaussian integral.
The sums retain all vertex labels and all real perfect matchings.  No estimate
or count of the surviving labels is asserted here.
-/

set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace GinibreProducts
noncomputable section
namespace TraceExpansion

/-- Endpoint reached after traversing every labelled edge. -/
def terminalVertex {Index : Type*} : {m : ℕ} → Index → (Fin m → Index) → Index
  | 0, i, _ => i
  | _ + 1, _, labels => terminalVertex (labels 0) (Fin.tail labels)

/-- The coordinate read by each edge, in the original matrix order. -/
def pathCoordinates {Index Coord : Type*} : {m : ℕ} →
    (Fin m → Index → Index → Coord) → Index → (Fin m → Index) → (Fin m → Coord)
  | 0, _, _, _ => Fin.elim0
  | _ + 1, A, i, labels =>
      Fin.cons (A 0 i (labels 0))
        (pathCoordinates (Fin.tail A) (labels 0) (Fin.tail labels))

/-- A path weight is its closing delta times its coordinate monomial. -/
theorem orderedPathWeight_eq_coordinateProduct
    {Index Coord : Type*} [Fintype Index] [DecidableEq Index]
    {m : ℕ} (A : Fin m → Index → Index → Coord) (w : Coord → ℝ)
    (i j : Index) (labels : Fin m → Index) :
    orderedPathWeight (fun a => Matrix.of (fun u v => w (A a u v))) i j labels =
      (if terminalVertex i labels = j then (1 : ℝ) else 0) *
        ∏ t, w (pathCoordinates A i labels t) := by
  induction m generalizing i j with
  | zero => simp [orderedPathWeight, terminalVertex]
  | succ m ih =>
      simp only [orderedPathWeight, terminalVertex, pathCoordinates, Matrix.of_apply]
      rw [show Fin.tail (fun a => Matrix.of (fun u v => w (A a u v))) =
        (fun a => Matrix.of (fun u v => w (Fin.tail A a u v))) from rfl, ih]
      simp only [Fin.prod_univ_succ, Fin.cons_zero]
      ac_rfl

/-- All labels needed for one trace word, including its starting vertex. -/
abbrev TraceLabels (N K n : ℕ) :=
  Fin N × (Fin (traceLetters K n).length → Fin N)

/-- Coordinate slots preserve both layer labels and transpose flags. -/
def traceCoordinates (N K n : ℕ) (labels : TraceLabels N K n) :
    Fin (traceLetters K n).length → Coordinate N K :=
  pathCoordinates (fun a => letterCoordinate ((traceLetters K n).get a))
    labels.1 labels.2

/-- The final endpoint must agree with the trace's starting vertex. -/
def traceClosingDelta (N K n : ℕ) (labels : TraceLabels N K n) : ℝ :=
  if terminalVertex labels.1 labels.2 = labels.1 then 1 else 0

theorem coordinateWordWeight_eq_coordinateProduct
    (N K n : ℕ) (ω : Sample N K) (labels : TraceLabels N K n) :
    coordinateWordWeight N K n ω labels =
      traceClosingDelta N K n labels * ∏ t, ω (traceCoordinates N K n labels t) := by
  exact orderedPathWeight_eq_coordinateProduct
    (fun a => letterCoordinate ((traceLetters K n).get a)) ω labels.1 labels.1 labels.2

/-- Each labelled path term is integrable before finite sums are integrated. -/
theorem integrable_coordinateWordWeight
    (N K n : ℕ) (labels : TraceLabels N K n) :
    Integrable (fun ω : Sample N K => coordinateWordWeight N K n ω labels)
      (gaussianMeasure N K) := by
  simp_rw [coordinateWordWeight_eq_coordinateProduct]
  exact (integrable_model_coordinateMonomial N K _
    (traceCoordinates N K n labels)).const_mul _

/-- Wick's formula applied to one explicitly labelled ordered trace path. -/
theorem integral_coordinateWordWeight_eq_sum_matchings
    (N K n : ℕ) (labels : TraceLabels N K n) :
    (∫ ω : Sample N K, coordinateWordWeight N K n ω labels ∂gaussianMeasure N K) =
      traceClosingDelta N K n labels *
        ∑ M : Probability.PerfectMatching (Fin (traceLetters K n).length),
          Probability.realCoordinateMatchingWeight (traceCoordinates N K n labels) M := by
  simp_rw [coordinateWordWeight_eq_coordinateProduct]
  rw [integral_const_mul, integral_model_coordinateMonomial_eq_sum_matchings]

/-- Exact finite single-trace formula, including every labelled real pairing. -/
theorem integral_normalizedTrace_eq_sum_matchings (N K n : ℕ) :
    (∫ ω : Sample N K, normalizedTrace N K n ω ∂gaussianMeasure N K) =
      ((lambda K)⁻¹ ^ n * (Real.sqrt (N : ℝ))⁻¹ ^ (2 * K * n)) *
        ∑ labels : TraceLabels N K n,
          traceClosingDelta N K n labels *
            ∑ M : Probability.PerfectMatching (Fin (traceLetters K n).length),
              Probability.realCoordinateMatchingWeight (traceCoordinates N K n labels) M := by
  simp_rw [normalizedTrace_eq_coordinateWordSum]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro labels _
    exact integral_coordinateWordWeight_eq_sum_matchings N K n labels
  · intro labels _
    exact integrable_coordinateWordWeight N K n labels

/-- Slots from different traces remain distinct, even if their coordinates agree. -/
abbrev MixedTraceSlots {s : ℕ} (K : ℕ) (n : Fin s → ℕ) :=
  Lex (Σ j : Fin s, Fin (traceLetters K (n j)).length)

abbrev MixedTraceLabels {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) :=
  ∀ j : Fin s, TraceLabels N K (n j)

def mixedTraceCoordinates {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (labels : MixedTraceLabels N K n) (t : MixedTraceSlots K n) : Coordinate N K :=
  traceCoordinates N K (n t.1) (labels t.1) t.2

def mixedTraceClosingDelta {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (labels : MixedTraceLabels N K n) : ℝ :=
  ∏ j, traceClosingDelta N K (n j) (labels j)

/-- Flattening retains cross-trace pairings when Wick's formula is applied. -/
theorem prod_coordinateWordWeight_eq_coordinateProduct
    {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) (ω : Sample N K)
    (labels : MixedTraceLabels N K n) :
    (∏ j, coordinateWordWeight N K (n j) ω (labels j)) =
      mixedTraceClosingDelta N K n labels *
        ∏ t : MixedTraceSlots K n, ω (mixedTraceCoordinates N K n labels t) := by
  simp_rw [coordinateWordWeight_eq_coordinateProduct]
  rw [Finset.prod_mul_distrib]
  congr 1
  exact (Fintype.prod_sigma
    (fun t : Σ j : Fin s, Fin (traceLetters K (n j)).length =>
      ω (traceCoordinates N K (n t.1) (labels t.1) t.2))).symm

theorem integrable_prod_coordinateWordWeight
    {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) (labels : MixedTraceLabels N K n) :
    Integrable (fun ω : Sample N K =>
      ∏ j, coordinateWordWeight N K (n j) ω (labels j)) (gaussianMeasure N K) := by
  simp_rw [prod_coordinateWordWeight_eq_coordinateProduct]
  exact (integrable_model_coordinateProduct N K
    (mixedTraceCoordinates N K n labels)).const_mul _

theorem integral_prod_coordinateWordWeight_eq_sum_matchings
    {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) (labels : MixedTraceLabels N K n) :
    (∫ ω : Sample N K, ∏ j, coordinateWordWeight N K (n j) ω (labels j)
      ∂gaussianMeasure N K) =
      mixedTraceClosingDelta N K n labels *
        ∑ M : Probability.PerfectMatching (MixedTraceSlots K n),
          Probability.realCoordinateMatchingWeight (mixedTraceCoordinates N K n labels) M := by
  simp_rw [prod_coordinateWordWeight_eq_coordinateProduct]
  rw [integral_const_mul, integral_model_coordinateProduct_eq_sum_matchings]

/-- Exact finite Wick expansion of the actual mixed trace expectation.
Every real perfect matching of all trace slots is included, including pairs
between different traces.  The remaining finite sum still carries every
vertex label and the trace-closing constraints. -/
theorem mixedTraceMoment_eq_sum_matchings
    {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) :
    mixedTraceMoment N K n =
      (∏ j, ((lambda K)⁻¹ ^ n j *
        (Real.sqrt (N : ℝ))⁻¹ ^ (2 * K * n j))) *
        ∑ labels : MixedTraceLabels N K n,
          mixedTraceClosingDelta N K n labels *
            ∑ M : Probability.PerfectMatching (MixedTraceSlots K n),
              Probability.realCoordinateMatchingWeight
                (mixedTraceCoordinates N K n labels) M := by
  unfold mixedTraceMoment
  simp_rw [mixedTraceIntegrand_eq_sum_coordinateMonomials]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro labels _
    exact integral_prod_coordinateWordWeight_eq_sum_matchings N K n labels
  · intro labels _
    exact integrable_prod_coordinateWordWeight N K n labels

end TraceExpansion
end
end GinibreProducts
