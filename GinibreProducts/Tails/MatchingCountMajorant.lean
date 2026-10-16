import GinibreProducts.Tails.ReleasedMatchingChain
import GinibreProducts.Tails.FactorialTail

/-!
# Fixed-terminal matching chains and the numerical factorial majorant

The released matching-chain polynomial bounds the count with a prescribed
terminal matching.  This file attaches the factors `ρ_K^p N⁻ʰ` used in the
Wick expansion and identifies the result with the numerical majorant.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Tails
noncomputable section

open Probability

variable {S : Type*} [Fintype S]

/-- A fixed-terminal chain, weighted by the Wick scale factor, is bounded by
the factorial majorant.  The initial and final reference matchings may be
arbitrary matchings on the same `2p` slots. -/
theorem fixedTerminalMatchingChainCount_scaled_le_factorialMajorant
    (N K p h : ℕ) (ζ η : PerfectMatching S)
    (hcard : Fintype.card S = 2 * p)
    (hN : 0 < N) (hK : 0 < K) :
    rho K ^ p * ((N : ℝ)⁻¹) ^ h *
        (fixedTerminalMatchingChainCount p ζ (K + 1) η (p + h) : ℝ) ≤
      factorialMajorant N K p h := by
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hscale : 0 ≤ rho K ^ p * ((N : ℝ)⁻¹) ^ h :=
    mul_nonneg (pow_nonneg (rho_pos hK).le p)
      (pow_nonneg (inv_nonneg.mpr hNreal.le) h)
  have hbase :
      (((K + 1 : ℕ) : ℝ) * ((p : ℝ) * ((p : ℝ) - 1))) =
        factorialBase K p := by
    simp [factorialBase, mul_assoc]
  calc
    rho K ^ p * ((N : ℝ)⁻¹) ^ h *
        (fixedTerminalMatchingChainCount p ζ (K + 1) η (p + h) : ℝ) ≤
      rho K ^ p * ((N : ℝ)⁻¹) ^ h *
        (((((K + 1 : ℕ) : ℝ) *
          ((p : ℝ) * ((p : ℝ) - 1))) ^ (p + h)) /
          (((p + h).factorial : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (fixedTerminalMatchingChainCount_le_factorial_majorant
          p K (p + h) ζ η hcard) hscale
    _ = factorialMajorant N K p h := by
      rw [hbase]
      unfold factorialMajorant
      ring

/-- For one pair of slots, every chain has zero count at the positive defect
index `1+h`; the row polynomial is constant in that case. -/
theorem fixedTerminalMatchingChainCount_one_eq_zero
    (K h : ℕ) (ζ η : PerfectMatching S)
    (hcard : Fintype.card S = 2) :
    fixedTerminalMatchingChainCount 1 ζ (K + 1) η (1 + h) = 0 := by
  have hbound := fixedTerminalMatchingChainCount_le_factorial_majorant
    1 K (1 + h) ζ η (by simpa using hcard)
  have hzero :
      (fixedTerminalMatchingChainCount 1 ζ (K + 1) η (1 + h) : ℝ) = 0 := by
    apply le_antisymm
    · calc
        _ ≤ ((((K + 1 : ℕ) : ℝ) *
              ((1 : ℝ) * ((1 : ℝ) - 1))) ^ (1 + h)) /
              (((1 + h).factorial : ℝ)) := by
                simpa only [Nat.cast_one] using hbound
        _ = 0 := by
          have hn : 1 + h ≠ 0 := by omega
          simp [hn]
    · exact Nat.cast_nonneg _
  exact_mod_cast hzero

/-- The finite high-defect tail for a prescribed terminal matching inherits
the two-to-one geometric estimate for the factorial majorant. -/
theorem fixedTerminalMatchingChainCount_large_tail_le_twice
    {N K p : ℕ} (ζ η : PerfectMatching S)
    (hcard : Fintype.card S = 2 * p)
    (hN : 0 < N) (hK : 0 < K) (hp : 1 ≤ p)
    (hsmall : (((K : ℝ) + 1) / (N : ℝ)) * (p : ℝ) ≤ 7 / 2)
    (t : ℕ) :
    (∑ i ∈ Finset.range t,
      rho K ^ p * ((N : ℝ)⁻¹) ^ ((6 * p + 1) + i) *
        (fixedTerminalMatchingChainCount p ζ (K + 1) η
          (p + ((6 * p + 1) + i)) : ℝ)) ≤
      2 * factorialMajorant N K p (6 * p + 1) := by
  calc
    _ ≤ ∑ i ∈ Finset.range t,
          factorialMajorant N K p ((6 * p + 1) + i) := by
      apply Finset.sum_le_sum
      intro i _
      exact fixedTerminalMatchingChainCount_scaled_le_factorialMajorant
        N K p ((6 * p + 1) + i) ζ η hcard hN hK
    _ ≤ 2 * factorialMajorant N K p (6 * p + 1) :=
      factorialMajorant_large_tail_le_twice hN hK hp hsmall t

end
end GinibreProducts.Tails
