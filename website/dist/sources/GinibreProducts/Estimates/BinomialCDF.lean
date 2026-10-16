import Mathlib.Probability.Distributions.Binomial
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Measure.Real

/-!
The binomial law that appears in the one-face cycle contribution.  The
parameters are kept explicit because the factor count `K` may grow with `n`.
This file supplies the finite probability and the exact event used in the
manuscript; the uniform central limit estimate is a separate obligation.
-/

set_option autoImplicit false

namespace GinibreProducts

noncomputable section

/-- Number of Bernoulli trials in the one-face cycle identity. -/
def cycleTrials (K n : ℕ) : ℕ := (K + 1) * n - 1

/-- Success probability for the one-face cycle binomial law. -/
def cycleSuccessProb (K : ℕ) : unitInterval :=
  ⟨(1 : ℝ) / (K + 1), by
    constructor
    · positivity
    · apply (div_le_iff₀ (by positivity : (0 : ℝ) < K + 1)).2
      have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      linarith⟩

/-- The actual binomial measure used by the one-face cycle identity. -/
def cycleBinomialLaw (K n : ℕ) : MeasureTheory.Measure ℕ :=
  ProbabilityTheory.binomial (cycleTrials K n) (cycleSuccessProb K)

/-- The real mass of a singleton, as a finite algebraic expression. -/
def cycleBinomialMass (K n j : ℕ) : ℝ :=
  ((cycleTrials K n).choose j : ℝ) *
    ((cycleSuccessProb K : unitInterval) : ℝ) ^ j *
    (1 - ((cycleSuccessProb K : unitInterval) : ℝ)) ^ (cycleTrials K n - j)

/-- The central CDF, including exactly the outcomes `0, …, n - 2`.
For `n = 1` the event is empty. -/
def cycleBinomialCDF (K n : ℕ) : ℝ :=
  (cycleBinomialLaw K n).real (Set.Iio (n - 1))

@[simp] lemma cycleSuccessProb_coe (K : ℕ) :
    ((cycleSuccessProb K : unitInterval) : ℝ) = (1 : ℝ) / (K + 1) := rfl

lemma cycleSuccessProb_pos (K : ℕ) :
    0 < ((cycleSuccessProb K : unitInterval) : ℝ) := by
  rw [cycleSuccessProb_coe]
  positivity

lemma cycleSuccessProb_lt_one (K : ℕ) (hK : 0 < K) :
    ((cycleSuccessProb K : unitInterval) : ℝ) < 1 := by
  rw [cycleSuccessProb_coe]
  have : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < K + 1)).2
  linarith

lemma cycleBinomialMass_eq_measureReal (K n j : ℕ) :
    cycleBinomialMass K n j = (cycleBinomialLaw K n).real {j} := by
  exact (ProbabilityTheory.binomial_real_singleton
    (cycleTrials K n) j (cycleSuccessProb K)).symm

lemma cycleBinomialMass_nonneg (K n j : ℕ) :
    0 ≤ cycleBinomialMass K n j := by
  rw [cycleBinomialMass_eq_measureReal]
  exact MeasureTheory.measureReal_nonneg

/-- The measured CDF is exactly the finite sum in the manuscript.  This also
handles `n = 1`, when the sum and the event are both empty. -/
lemma cycleBinomialCDF_eq_sum (K n : ℕ) :
    cycleBinomialCDF K n =
      ∑ j ∈ Finset.range (n - 1), cycleBinomialMass K n j := by
  letI : MeasureTheory.IsProbabilityMeasure (cycleBinomialLaw K n) := by
    unfold cycleBinomialLaw
    infer_instance
  have hset : (↑(Finset.range (n - 1)) : Set ℕ) = Set.Iio (n - 1) := by
    ext j
    simp
  rw [cycleBinomialCDF, ← hset,
    ← MeasureTheory.sum_measureReal_singleton (Finset.range (n - 1))]
  exact Finset.sum_congr rfl fun j _ => (cycleBinomialMass_eq_measureReal K n j).symm

/-- All the masses sum to one, with the support endpoint made explicit. -/
lemma cycleBinomialMass_sum (K n : ℕ) :
    (∑ j ∈ Finset.range (cycleTrials K n + 1), cycleBinomialMass K n j) = 1 := by
  let p : ℝ := (cycleSuccessProb K : unitInterval)
  let T := cycleTrials K n
  calc
    (∑ j ∈ Finset.range (T + 1), cycleBinomialMass K n j) =
        ∑ j ∈ Finset.range (T + 1), p ^ j * (1 - p) ^ (T - j) * T.choose j := by
      apply Finset.sum_congr rfl
      intro j hj
      dsimp [cycleBinomialMass, p, T]
      ring
    _ = (p + (1 - p)) ^ T := (add_pow p (1 - p) T).symm
    _ = 1 := by simp

/-- The exact uniform triangular-family target. -/
def UniformCycleBinomialHalf : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in Filter.atTop, ∀ K : ℕ, 0 < K →
      |cycleBinomialCDF K n - (1 / 2 : ℝ)| < ε

end

end GinibreProducts
