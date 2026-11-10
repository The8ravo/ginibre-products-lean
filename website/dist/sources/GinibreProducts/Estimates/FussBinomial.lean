import GinibreProducts.Estimates.Stirling
import Mathlib.Tactic.LinearCombination

/-!
# Shifted binomial atoms for Fuss--Catalan coefficients

For a fixed number `m` of successes, the binomial atom with success
probability `1/(K+1)` decreases as the trial count moves to the right of
`(K+1)m`.  The proof uses the denominator-free adjacent-binomial identity,
so it also includes `m=0` without a separate asymptotic argument.
-/

set_option autoImplicit false

namespace GinibreProducts
noncomputable section

/-- The binomial atom at its saddle has exactly the critical normalization. -/
lemma fussBinomial_power_identity {K n : ℕ} (hK : 0 < K) :
    (1 / ((K : ℝ) + 1)) ^ n *
      ((K : ℝ) / ((K : ℝ) + 1)) ^ (K * n) =
    (lambda K)⁻¹ ^ n := by
  have hk : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  have hk1 : (K : ℝ) + 1 ≠ 0 := by positivity
  have hscalar : (1 / ((K : ℝ) + 1)) *
      ((K : ℝ) / ((K : ℝ) + 1)) ^ K = (lambda K)⁻¹ := by
    unfold lambda
    rw [inv_div, div_pow, pow_succ ((K : ℝ) + 1) K]
    field_simp [hk, hk1]
  calc
    _ = ((1 / ((K : ℝ) + 1)) *
        ((K : ℝ) / ((K : ℝ) + 1)) ^ K) ^ n := by
      rw [pow_mul, mul_pow]
    _ = _ := congrArg (fun x : ℝ => x ^ n) hscalar
/-- The atom with `(K+1)m+ν` trials and exactly `m` successes. -/
def fussBinomialMass (K m ν : ℕ) : ℝ :=
  (Nat.choose ((K + 1) * m + ν) m : ℝ) *
    (1 / ((K : ℝ) + 1)) ^ m *
    ((K : ℝ) / ((K : ℝ) + 1)) ^ (K * m + ν)

lemma fussBinomialMass_nonneg (K m ν : ℕ) : 0 ≤ fussBinomialMass K m ν := by
  unfold fussBinomialMass
  positivity

/-- The adjacent-binomial identity for the shifted atom, without division by
an atom that may vanish. -/
theorem fussBinomialMass_succ_mul (K m j : ℕ) :
    fussBinomialMass K m (j + 1) *
        (((K : ℝ) + 1) * ((K : ℝ) * m + j + 1)) =
      fussBinomialMass K m j * ((K : ℝ) * (((K : ℝ) + 1) * m + j + 1)) := by
  have hsub : (K + 1) * m + j + 1 - m = K * m + j + 1 := by
    simp only [Nat.add_mul, Nat.one_mul]
    omega
  have hchoose := Nat.choose_mul_succ_eq ((K + 1) * m + j) m
  rw [hsub] at hchoose
  have hchooseR : (Nat.choose ((K + 1) * m + j) m : ℝ) *
      (((K : ℝ) + 1) * m + j + 1) =
      (Nat.choose ((K + 1) * m + j + 1) m : ℝ) * ((K : ℝ) * m + j + 1) := by
    exact_mod_cast hchoose
  let q : ℝ := (K : ℝ) / ((K : ℝ) + 1)
  have hq : q * ((K : ℝ) + 1) = K := div_mul_cancel₀ _ (by positivity)
  have hstep : (Nat.choose ((K + 1) * m + j + 1) m : ℝ) * q *
        (((K : ℝ) + 1) * ((K : ℝ) * m + j + 1)) =
      (Nat.choose ((K + 1) * m + j) m : ℝ) * ((K : ℝ) * (((K : ℝ) + 1) * m + j + 1)) := by
    linear_combination
      ((Nat.choose ((K + 1) * m + j + 1) m : ℝ) * ((K : ℝ) * m + j + 1)) * hq -
        (K : ℝ) * hchooseR
  simp only [fussBinomialMass, ← Nat.add_assoc, pow_succ]
  linear_combination ((1 / ((K : ℝ) + 1)) ^ m * q ^ (K * m + j)) * hstep

/-- Adding one failure past the saddle cannot increase the atom. -/
theorem fussBinomialMass_succ_le (K m ν : ℕ) (hK : 0 < K) :
    fussBinomialMass K m (ν + 1) ≤ fussBinomialMass K m ν := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  apply (mul_le_mul_iff_of_pos_right
    (show 0 < ((K : ℝ) + 1) * ((K : ℝ) * m + ν + 1) by positivity)).mp
  rw [fussBinomialMass_succ_mul]
  apply mul_le_mul_of_nonneg_left _ (fussBinomialMass_nonneg K m ν)
  nlinarith only [Nat.cast_nonneg (α := ℝ) ν]

/-- Every right-shifted binomial atom is bounded by its saddle atom. -/
theorem fussBinomialMass_le_zero (K m ν : ℕ) (hK : 0 < K) :
    fussBinomialMass K m ν ≤ fussBinomialMass K m 0 :=
  (antitone_nat_of_succ_le fun j => fussBinomialMass_succ_le K m j hK) (Nat.zero_le ν)

/-- At zero shift the atom is the binomial coefficient times `rho^m`. -/
theorem fussBinomialMass_zero_eq {K m : ℕ} (hK : 0 < K) :
    fussBinomialMass K m 0 =
      (rho K) ^ m * (Nat.choose ((K + 1) * m) m : ℝ) := by
  unfold fussBinomialMass
  simp only [Nat.add_zero]
  rw [mul_assoc, fussBinomial_power_identity hK]
  unfold rho
  ring

end
end GinibreProducts


