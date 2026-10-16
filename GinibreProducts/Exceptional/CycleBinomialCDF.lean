import GinibreProducts.Exceptional.CycleCoefficients
import GinibreProducts.Estimates.BinomialCDF
import GinibreProducts.Model.Definitions
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact one-face cycle binomial identity

This converts the finite coefficient in `CycleCoefficients` into the lower tail
of the actual binomial law.  In particular the endpoint is `n - 2`, rather
than `n - 1`, and the empty tail at `n = 1` is retained.
-/

set_option autoImplicit false

namespace GinibreProducts

noncomputable section

/-- Rational version of the edge normalization, used before casting the exact
finite identity to `ℝ`. -/
def cycleLambdaRat (K : ℕ) : ℚ :=
  ((K + 1 : ℕ) : ℚ) ^ (K + 1) / (K : ℚ) ^ K

/-- Rational mass of the binomial law occurring in the exceptional cycle. -/
def cycleBinomialMassRat (K n j : ℕ) : ℚ :=
  (Nat.choose (cycleTrials K n) j : ℚ) *
    (1 / (((K + 1 : ℕ) : ℚ))) ^ j *
    ((K : ℚ) / (((K + 1 : ℕ) : ℚ))) ^ (cycleTrials K n - j)

private theorem cycleTrials_add_one (K n : ℕ) (hn : 0 < n) :
    cycleTrials K n + 1 = (K + 1) * n := by
  unfold cycleTrials
  have hpos : 0 < (K + 1) * n := Nat.mul_pos (by omega) hn
  omega

private theorem cycleTrials_sub_index (K n j : ℕ) (hn : 2 ≤ n)
    (hj : j < n - 1) :
    cycleTrials K n - j = K * n + (n - 2 - j) + 1 := by
  rw [cycleTrials]
  rw [Nat.add_mul]
  omega

private theorem oneFaceCycleCoefficient_reverse (K n : ℕ) (hn : 2 ≤ n) :
    oneFaceCycleCoefficient K n =
      (K : ℚ) * (((K + 1 : ℕ) : ℚ)) / 2 *
        ∑ j ∈ Finset.range (n - 1),
          (K : ℚ) ^ (n - 2 - j) *
            (Nat.choose (cycleTrials K n) j : ℚ) := by
  simp only [Nat.cast_add, Nat.cast_one]
  unfold oneFaceCycleCoefficient
  congr 1
  let f : ℕ → ℚ := fun j =>
    (K : ℚ) ^ (n - 2 - j) * (Nat.choose (cycleTrials K n) j : ℚ)
  calc
    (∑ j ∈ Finset.range (n - 1),
      (K : ℚ) ^ j *
        (Nat.choose ((K + 1) * n - 1) (n - 2 - j) : ℚ)) =
        ∑ j ∈ Finset.range (n - 1), f (n - 1 - 1 - j) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hj' : j ≤ n - 2 := by
            have := Finset.mem_range.mp hj
            omega
          dsimp [f, cycleTrials]
          have h₁ : n - 1 - 1 - j = n - 2 - j := by omega
          rw [h₁]
          have h₂ : n - 2 - (n - 2 - j) = j := by omega
          rw [h₂]
    _ = ∑ j ∈ Finset.range (n - 1), f j :=
      Finset.sum_range_reflect f (n - 1)

private theorem cycleLambdaRat_inv_pow (K n : ℕ) :
    (cycleLambdaRat K)⁻¹ ^ n =
      (K : ℚ) ^ (K * n) /
        (((K + 1 : ℕ) : ℚ)) ^ ((K + 1) * n) := by
  simp only [cycleLambdaRat, inv_div, div_pow, ← pow_mul]

private theorem cycleBinomialMassRat_eq_power (K n j : ℕ)
    (hj : j ≤ cycleTrials K n) :
    cycleBinomialMassRat K n j =
      (Nat.choose (cycleTrials K n) j : ℚ) *
        (K : ℚ) ^ (cycleTrials K n - j) /
          (((K + 1 : ℕ) : ℚ)) ^ (cycleTrials K n) := by
  have hb : (((K + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
  unfold cycleBinomialMassRat
  have hsum : j + (cycleTrials K n - j) = cycleTrials K n :=
    by omega
  calc
    (Nat.choose (cycleTrials K n) j : ℚ) *
        (1 / (((K + 1 : ℕ) : ℚ))) ^ j *
        ((K : ℚ) / (((K + 1 : ℕ) : ℚ))) ^
          (cycleTrials K n - j) =
      (Nat.choose (cycleTrials K n) j : ℚ) *
        (K : ℚ) ^ (cycleTrials K n - j) /
          ((((K + 1 : ℕ) : ℚ)) ^ (j + (cycleTrials K n - j))) := by
            rw [pow_add, div_pow, div_pow]
            field_simp [hb]
            ring
    _ = _ := by rw [hsum]

private theorem oneFaceCycle_summand_eq_mass (K n j : ℕ)
    (hn : 2 ≤ n) (hj : j < n - 1) :
    (cycleLambdaRat K)⁻¹ ^ n *
      ((K : ℚ) * (((K + 1 : ℕ) : ℚ)) / 2 *
        ((K : ℚ) ^ (n - 2 - j) *
          (Nat.choose (cycleTrials K n) j : ℚ))) =
        (1 / 2 : ℚ) * cycleBinomialMassRat K n j := by
  have hjm : j ≤ cycleTrials K n := by
    unfold cycleTrials
    rw [Nat.add_mul]
    omega
  rw [cycleLambdaRat_inv_pow K n,
    cycleBinomialMassRat_eq_power K n j hjm]
  have hm := cycleTrials_add_one K n (by omega)
  have hexp := cycleTrials_sub_index K n j hn hj
  have hb : (((K + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
  rw [← hm, hexp]
  simp only [pow_succ, pow_add]
  field_simp [hb]

/-- The exact coefficient is half the rational binomial lower-tail sum. -/
theorem oneFaceCycleCoefficient_eq_binomial_sum_rat (K n : ℕ)
    (_hK : 0 < K) (hn : 2 ≤ n) :
    (cycleLambdaRat K)⁻¹ ^ n * oneFaceCycleCoefficient K n =
      (1 / 2 : ℚ) *
        ∑ j ∈ Finset.range (n - 1), cycleBinomialMassRat K n j := by
  rw [oneFaceCycleCoefficient_reverse K n hn]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simpa only [mul_assoc] using
    oneFaceCycle_summand_eq_mass K n j hn (Finset.mem_range.mp hj)

/-- At `n = 1`, both the one-face cycle contribution and the binomial tail
are zero. -/
theorem oneFaceCycleCoefficient_eq_binomial_sum_rat_one (K : ℕ) :
    (cycleLambdaRat K)⁻¹ ^ 1 * oneFaceCycleCoefficient K 1 =
      (1 / 2 : ℚ) *
        ∑ j ∈ Finset.range (1 - 1), cycleBinomialMassRat K 1 j := by
  simp

private theorem cycleLambdaRat_cast (K : ℕ) :
    (cycleLambdaRat K : ℝ) = lambda K := by
  simp [cycleLambdaRat, lambda, Nat.cast_add, Nat.cast_one]

private theorem cycleBinomialMassRat_cast (K n j : ℕ) :
    (cycleBinomialMassRat K n j : ℝ) = cycleBinomialMass K n j := by
  have hb : (K : ℝ) + 1 ≠ 0 := by positivity
  have hcomplement : (1 : ℝ) - 1 / ((K : ℝ) + 1) =
      (K : ℝ) / ((K : ℝ) + 1) := by
    field_simp [hb] <;> ring
  simp only [one_div] at hcomplement
  simp [cycleBinomialMassRat, cycleBinomialMass, cycleSuccessProb_coe,
    hcomplement, Nat.cast_add, Nat.cast_one]

/-- The exceptional one-face cycle coefficient is exactly half the measured
binomial lower tail, with the manuscript's edge normalization. -/
theorem oneFaceCycleCoefficient_eq_half_binomialCDF (K n : ℕ)
    (hK : 0 < K) :
    (lambda K)⁻¹ ^ n * (oneFaceCycleCoefficient K n : ℝ) =
      (1 / 2 : ℝ) * cycleBinomialCDF K n := by
  by_cases hn : 2 ≤ n
  · have hrat := oneFaceCycleCoefficient_eq_binomial_sum_rat K n hK hn
    have hreal := congrArg (fun q : ℚ => (q : ℝ)) hrat
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_inv,
      Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_sum, cycleLambdaRat_cast,
      cycleBinomialMassRat_cast] at hreal
    simpa only [cycleBinomialCDF_eq_sum] using hreal
  · have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl | rfl <;>
      simp [oneFaceCycleCoefficient, cycleBinomialCDF_eq_sum]

/-- The direct cycle consequence of a uniform half-CDF theorem.  The
exceptional coefficient tends to one quarter of the edge normalization. -/
theorem oneFaceCycleCoefficient_uniform_quarter
    (hHalf : UniformCycleBinomialHalf) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in Filter.atTop, ∀ K : ℕ, 0 < K →
        |(lambda K)⁻¹ ^ n * (oneFaceCycleCoefficient K n : ℝ) -
          (1 / 4 : ℝ)| < ε := by
  intro ε hε
  filter_upwards [hHalf (2 * ε) (by positivity)] with n hn K hK
  rw [oneFaceCycleCoefficient_eq_half_binomialCDF K n hK]
  have hlin :
      (1 / 2 : ℝ) * cycleBinomialCDF K n - 1 / 4 =
        (1 / 2 : ℝ) * (cycleBinomialCDF K n - 1 / 2) := by ring
  rw [hlin, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc
    (1 / 2 : ℝ) * |cycleBinomialCDF K n - 1 / 2| <
        (1 / 2 : ℝ) * (2 * ε) :=
      mul_lt_mul_of_pos_left (hn K hK) (by norm_num)
    _ = ε := by ring

end

end GinibreProducts

