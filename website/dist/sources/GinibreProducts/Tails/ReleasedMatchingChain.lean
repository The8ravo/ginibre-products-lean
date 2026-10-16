import GinibreProducts.Tails.ReferenceTransitivity

/-!
# Releasing the terminal matching in a matching chain

Every transition from a matching `η` to a matching `π` contributes one
monomial whose degree is the loss of alternating cycles.  If the sum of these
monomials over `π` is independent of `η`, then summing every matching after
the initial one gives a power of the one-step row polynomial.  Retaining a
specified terminal matching only removes nonnegative coefficients.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Tails
noncomputable section
attribute [local instance] Classical.propDecidable

open Probability
open Polynomial

variable {S : Type*} [Fintype S]

/-- Monomial contributed by one transition between two perfect matchings. -/
def matchingTransitionPolynomial (p : ℕ)
    (η π : PerfectMatching S) : ℝ[X] :=
  X ^ (p - alternatingCycleCount η π)

/-- Sum the weights of every chain with `m` free successor matchings. -/
def releasedMatchingChainPolynomial (p m : ℕ)
    (η : PerfectMatching S) : ℝ[X] :=
  chainPolynomial (matchingTransitionPolynomial p) m η

theorem matchingTransitionPolynomial_row (p : ℕ)
    (η : PerfectMatching S) :
    (∑ π : PerfectMatching S, matchingTransitionPolynomial p η π) =
      matchingRowPolynomial p η := rfl

/-- The purely finite summation step, given a row identity for this slot type. -/
theorem releasedMatchingChainPolynomial_eq_pow_of_row (p m : ℕ)
    (η : PerfectMatching S)
    (hrow : ∀ ξ : PerfectMatching S,
      matchingRowPolynomial p ξ = matchingPolynomial p) :
    releasedMatchingChainPolynomial p m η =
      (matchingPolynomial p) ^ m := by
  unfold releasedMatchingChainPolynomial
  apply chainPolynomial_eq_pow
  intro ξ
  exact (matchingTransitionPolynomial_row p ξ).trans (hrow ξ)

/-- On `2p` slots, every freely summed chain has generating polynomial
`P_p^m`, regardless of its initial matching. -/
theorem releasedMatchingChainPolynomial_eq_pow (p m : ℕ)
    (η : PerfectMatching S) (hcard : Fintype.card S = 2 * p) :
    releasedMatchingChainPolynomial p m η =
      (matchingPolynomial p) ^ m :=
  releasedMatchingChainPolynomial_eq_pow_of_row p m η
    (fun ξ => matchingRowPolynomial_eq_matchingPolynomial p ξ hcard)

/-- Hold the last matching fixed while summing the interior of the chain.
For zero transitions this is the Kronecker delta at the two endpoints. -/
def fixedTerminalMatchingChainPolynomial (p : ℕ)
    (ζ : PerfectMatching S) : ℕ → PerfectMatching S → ℝ[X] := by
  classical
  exact fun m => Nat.rec
    (fun η => if η = ζ then 1 else 0)
    (fun _ previous η =>
      ∑ π : PerfectMatching S,
        matchingTransitionPolynomial p η π * previous π) m

@[simp] theorem fixedTerminalMatchingChainPolynomial_zero (p : ℕ)
    (ζ η : PerfectMatching S) :
    fixedTerminalMatchingChainPolynomial p ζ 0 η =
      if η = ζ then 1 else 0 := by
  simp [fixedTerminalMatchingChainPolynomial]

@[simp] theorem fixedTerminalMatchingChainPolynomial_succ (p m : ℕ)
    (ζ η : PerfectMatching S) :
    fixedTerminalMatchingChainPolynomial p ζ (m + 1) η =
      ∑ π : PerfectMatching S,
        matchingTransitionPolynomial p η π *
          fixedTerminalMatchingChainPolynomial p ζ m π := by
  simp [fixedTerminalMatchingChainPolynomial]

/-- The number of length-`m` chains from `η` to `ζ` with total lost-cycle
defect `n`, computed by choosing the first successor matching. -/
def fixedTerminalMatchingChainCount (p : ℕ)
    (ζ : PerfectMatching S) : ℕ → PerfectMatching S → ℕ → ℕ := by
  classical
  exact fun m => Nat.rec
    (fun η n => if η = ζ ∧ n = 0 then 1 else 0)
    (fun _ previous η n =>
      ∑ π : PerfectMatching S,
        if p - alternatingCycleCount η π ≤ n then
          previous π (n - (p - alternatingCycleCount η π))
        else 0) m

@[simp] theorem fixedTerminalMatchingChainCount_zero (p n : ℕ)
    (ζ η : PerfectMatching S) :
    fixedTerminalMatchingChainCount p ζ 0 η n =
      if η = ζ ∧ n = 0 then 1 else 0 := by
  simp [fixedTerminalMatchingChainCount]

@[simp] theorem fixedTerminalMatchingChainCount_succ (p m n : ℕ)
    (ζ η : PerfectMatching S) :
    fixedTerminalMatchingChainCount p ζ (m + 1) η n =
      ∑ π : PerfectMatching S,
        if p - alternatingCycleCount η π ≤ n then
          fixedTerminalMatchingChainCount p ζ m π
            (n - (p - alternatingCycleCount η π))
        else 0 := by
  simp [fixedTerminalMatchingChainCount]

/-- Polynomial coefficients are exactly the natural-number chain counts. -/
theorem fixedTerminalMatchingChainPolynomial_coeff_eq_count
    (p m n : ℕ) (ζ η : PerfectMatching S) :
    (fixedTerminalMatchingChainPolynomial p ζ m η).coeff n =
      (fixedTerminalMatchingChainCount p ζ m η n : ℝ) := by
  induction m generalizing η n with
  | zero =>
      by_cases he : η = ζ <;> by_cases hn : n = 0 <;>
        simp [he, hn, coeff_one]
  | succ m ih =>
      rw [fixedTerminalMatchingChainPolynomial_succ, finsetSum_coeff,
        fixedTerminalMatchingChainCount_succ]
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
      apply Finset.sum_congr rfl
      intro π _
      change ((X : ℝ[X]) ^ (p - alternatingCycleCount η π) *
        fixedTerminalMatchingChainPolynomial p ζ m π).coeff n = _
      rw [coeff_X_pow_mul']
      split_ifs with h
      · exact ih (n - (p - alternatingCycleCount η π)) π
      · rfl

/-- Summing over the held terminal matching releases the last boundary. -/
theorem sum_fixedTerminalMatchingChainPolynomial (p m : ℕ)
    (η : PerfectMatching S) :
    (∑ ζ : PerfectMatching S,
      fixedTerminalMatchingChainPolynomial p ζ m η) =
      releasedMatchingChainPolynomial p m η := by
  classical
  induction m generalizing η with
  | zero =>
      simp [releasedMatchingChainPolynomial, chainPolynomial]
  | succ m ih =>
      simp only [fixedTerminalMatchingChainPolynomial_succ,
        releasedMatchingChainPolynomial, chainPolynomial]
      calc
        (∑ ζ : PerfectMatching S,
          ∑ π : PerfectMatching S,
            matchingTransitionPolynomial p η π *
              fixedTerminalMatchingChainPolynomial p ζ m π) =
            ∑ π : PerfectMatching S,
              ∑ ζ : PerfectMatching S,
                matchingTransitionPolynomial p η π *
                  fixedTerminalMatchingChainPolynomial p ζ m π :=
          Finset.sum_comm
        _ = ∑ π : PerfectMatching S,
              matchingTransitionPolynomial p η π *
                (∑ ζ : PerfectMatching S,
                  fixedTerminalMatchingChainPolynomial p ζ m π) := by
          apply Finset.sum_congr rfl
          intro π _
          rw [Finset.mul_sum]
        _ = ∑ π : PerfectMatching S,
              matchingTransitionPolynomial p η π *
                releasedMatchingChainPolynomial p m π := by
          apply Finset.sum_congr rfl
          intro π _
          rw [ih]
        _ = ∑ π : PerfectMatching S,
              matchingTransitionPolynomial p η π *
                chainPolynomial (matchingTransitionPolynomial p) m π := rfl

/-- Each coefficient counts chains and is nonnegative, even with a fixed
terminal matching. -/
theorem fixedTerminalMatchingChainPolynomial_coeff_nonneg
    (p m n : ℕ) (ζ η : PerfectMatching S) :
    0 ≤ (fixedTerminalMatchingChainPolynomial p ζ m η).coeff n := by
  rw [fixedTerminalMatchingChainPolynomial_coeff_eq_count]
  exact Nat.cast_nonneg _

/-- Every freely summed chain appears in the count for exactly one terminal
matching. -/
theorem releasedMatchingChainPolynomial_coeff_eq_sum_count
    (p m n : ℕ) (η : PerfectMatching S) :
    (releasedMatchingChainPolynomial p m η).coeff n =
      (∑ ζ : PerfectMatching S,
        fixedTerminalMatchingChainCount p ζ m η n : ℕ) := by
  rw [← sum_fixedTerminalMatchingChainPolynomial p m η, finsetSum_coeff]
  simp only [fixedTerminalMatchingChainPolynomial_coeff_eq_count,
    Nat.cast_sum]

/-- Fixing a terminal matching gives no more chains at any defect than
releasing it. -/
theorem fixedTerminalMatchingChainPolynomial_coeff_le_released
    (p m n : ℕ) (ζ η : PerfectMatching S) :
    (fixedTerminalMatchingChainPolynomial p ζ m η).coeff n ≤
      (releasedMatchingChainPolynomial p m η).coeff n := by
  rw [← sum_fixedTerminalMatchingChainPolynomial p m η,
    finsetSum_coeff]
  exact Finset.single_le_sum
    (fun ξ _ => fixedTerminalMatchingChainPolynomial_coeff_nonneg p m n ξ η)
    (Finset.mem_univ ζ)

/-- The exact factorial coefficient majorant for a chain with a fixed final
matching, after the row identity has been established. -/
theorem fixedTerminalMatchingChainPolynomial_coeff_factorial_bound
    (p K n : ℕ) (ζ η : PerfectMatching S)
    (hrow : ∀ ξ : PerfectMatching S,
      matchingRowPolynomial p ξ = matchingPolynomial p) :
    ((n.factorial : ℝ) *
      (fixedTerminalMatchingChainPolynomial p ζ (K + 1) η).coeff n) ≤
      ((((K + 1 : ℕ) : ℝ) * ((p : ℝ) * ((p : ℝ) - 1))) ^ n) := by
  have hn : 0 ≤ (n.factorial : ℝ) := by positivity
  calc
    (n.factorial : ℝ) *
        (fixedTerminalMatchingChainPolynomial p ζ (K + 1) η).coeff n ≤
      (n.factorial : ℝ) *
        (releasedMatchingChainPolynomial p (K + 1) η).coeff n :=
      mul_le_mul_of_nonneg_left
        (fixedTerminalMatchingChainPolynomial_coeff_le_released
          p (K + 1) n ζ η) hn
    _ = (n.factorial : ℝ) *
        ((matchingPolynomial p) ^ (K + 1)).coeff n := by
      rw [releasedMatchingChainPolynomial_eq_pow_of_row p (K + 1) η hrow]
    _ ≤ ((((K + 1 : ℕ) : ℝ) *
        ((p : ℝ) * ((p : ℝ) - 1))) ^ n) :=
      matchingPolynomial_pow_coeff_factorial_bound p K n

/-- The fixed-terminal chain count is bounded by the manuscript's
factorial majorant.  The initial and terminal references are arbitrary
perfect matchings on the same `2p` slots. -/
theorem fixedTerminalMatchingChainCount_factorial_bound
    (p K n : ℕ) (ζ η : PerfectMatching S)
    (hcard : Fintype.card S = 2 * p) :
    (n.factorial : ℝ) *
      (fixedTerminalMatchingChainCount p ζ (K + 1) η n : ℝ) ≤
      ((((K + 1 : ℕ) : ℝ) * ((p : ℝ) * ((p : ℝ) - 1))) ^ n) := by
  rw [← fixedTerminalMatchingChainPolynomial_coeff_eq_count]
  exact fixedTerminalMatchingChainPolynomial_coeff_factorial_bound
    p K n ζ η
    (fun ξ => matchingRowPolynomial_eq_matchingPolynomial p ξ hcard)

theorem fixedTerminalMatchingChainCount_le_factorial_majorant
    (p K n : ℕ) (ζ η : PerfectMatching S)
    (hcard : Fintype.card S = 2 * p) :
    (fixedTerminalMatchingChainCount p ζ (K + 1) η n : ℝ) ≤
      ((((K + 1 : ℕ) : ℝ) * ((p : ℝ) * ((p : ℝ) - 1))) ^ n) /
        (n.factorial : ℝ) := by
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < (n.factorial : ℝ))).2
  simpa [mul_comm] using
    fixedTerminalMatchingChainCount_factorial_bound p K n ζ η hcard

/-- No chain of `K+1` transitions can have defect larger than the total
degree of the released matching polynomial. -/
theorem fixedTerminalMatchingChainCount_eq_zero_of_large
    (p K n : ℕ) (ζ η : PerfectMatching S)
    (hcard : Fintype.card S = 2 * p)
    (hn : (K + 1) * p < n) :
    fixedTerminalMatchingChainCount p ζ (K + 1) η n = 0 := by
  have hle := fixedTerminalMatchingChainPolynomial_coeff_le_released
    p (K + 1) n ζ η
  rw [releasedMatchingChainPolynomial_eq_pow p (K + 1) η hcard,
    matchingPolynomial_pow_coeff_eq_zero_of_large p K n hn] at hle
  have hcast :
      (fixedTerminalMatchingChainCount p ζ (K + 1) η n : ℝ) = 0 := by
    apply le_antisymm
    · rw [← fixedTerminalMatchingChainPolynomial_coeff_eq_count]
      exact hle
    · exact Nat.cast_nonneg _
  exact_mod_cast hcast

end
end GinibreProducts.Tails
