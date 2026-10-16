import GinibreProducts.Estimates.QuarterBinomial

/-! A shifted-parameter identity bounds the three fractional residue classes.
It uses the exact generalized-binomial recurrence and keeps the same parameter
as the all-factor estimate. -/

set_option autoImplicit false

namespace GinibreProducts

noncomputable section

/-- Multiplying the exponent by one extra full unit gives the exact factor
`n + s/4`. -/
theorem generalizedQuarterCoeff_parameter_shift (s n : ℕ) :
    ((s : ℝ) / 4) * generalizedQuarterCoeff (s + 4) n =
      ((n : ℝ) + (s : ℝ) / 4) * generalizedQuarterCoeff s n := by
  let c : ℝ := (s : ℝ) / 4
  induction n with
  | zero => simp [generalizedQuarterCoeff_zero, c]
  | succ n ih =>
    let x : ℝ := (n : ℝ)
    have hpos : 0 < x + 1 := by dsimp [x]; positivity
    have hnew := generalizedQuarterCoeff_recurrence (s + 4) n
    have hold := generalizedQuarterCoeff_recurrence s n
    have hnew' : (x + 1) * generalizedQuarterCoeff (s + 4) (n + 1) =
        (x + c + 1) * generalizedQuarterCoeff (s + 4) n := by
      convert hnew using 1 <;> dsimp [x, c] <;> push_cast <;> ring
    have hold' : (x + 1) * generalizedQuarterCoeff s (n + 1) =
        (x + c) * generalizedQuarterCoeff s n := by
      simpa [x, c, add_comm, add_left_comm, add_assoc] using hold
    have hmul : (x + 1) *
        (c * generalizedQuarterCoeff (s + 4) (n + 1)) =
        (x + 1) * ((x + 1 + c) * generalizedQuarterCoeff s (n + 1)) := by
      calc
        (x + 1) * (c * generalizedQuarterCoeff (s + 4) (n + 1)) =
            c * ((x + 1) * generalizedQuarterCoeff (s + 4) (n + 1)) := by ring
        _ = c * ((x + c + 1) * generalizedQuarterCoeff (s + 4) n) := by rw [hnew']
        _ = (x + c + 1) * (c * generalizedQuarterCoeff (s + 4) n) := by ring
        _ = (x + c + 1) * ((x + c) * generalizedQuarterCoeff s n) := by
          simpa [x, c] using congrArg (fun y : ℝ => (x + c + 1) * y) ih
        _ = (x + c + 1) * ((x + 1) * generalizedQuarterCoeff s (n + 1)) := by
          rw [← hold']
        _ = (x + 1) * ((x + 1 + c) * generalizedQuarterCoeff s (n + 1)) := by ring
    have hresult := mul_left_cancel₀ hpos.ne' hmul
    simpa [x, c, Nat.cast_add, add_comm, add_left_comm, add_assoc] using hresult

/-- The three nonintegral residue classes have the expected singular
power-law bound, with one absolute constant. -/
theorem generalizedQuarterCoeff_small_bound (s n : ℕ)
    (hs : 0 < s) (hs4 : s < 4) :
    generalizedQuarterCoeff s n ≤
      4 * ((n : ℝ) + 1) ^ (((s : ℝ) / 4) - 1) := by
  by_cases hn : n = 0
  · subst n
    simp
  · let c : ℝ := (s : ℝ) / 4
    let B : ℝ := (n : ℝ) + 1
    have hc0 : 0 < c := by
      dsimp [c]
      have : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
      positivity
    have hc1 : c ≤ 1 := by
      dsimp [c]
      have : (s : ℝ) < 4 := by exact_mod_cast hs4
      linarith
    have hB : 0 < B := by dsimp [B]; positivity
    have hn1 : 1 ≤ (n : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
    have hfactor : B / 2 ≤ (n : ℝ) + c := by
      dsimp [B]
      linarith
    have hshift := generalizedQuarterCoeff_parameter_shift s n
    have hupper := generalizedQuarterCoeff_le_two_power_of_four_le
      (s + 4) n (by omega) (by omega)
    have hexp : (((s + 4 : ℕ) : ℝ) / 4) - 1 = c := by
      dsimp [c]
      push_cast
      ring
    rw [hexp] at hupper
    change c * generalizedQuarterCoeff (s + 4) n =
      ((n : ℝ) + c) * generalizedQuarterCoeff s n at hshift
    change generalizedQuarterCoeff (s + 4) n ≤ 2 * B ^ c at hupper
    have ha := generalizedQuarterCoeff_nonneg s n
    have hleft := mul_le_mul_of_nonneg_right hfactor ha
    have hright := mul_le_mul_of_nonneg_left hupper hc0.le
    have hBpow : 0 ≤ B ^ c := Real.rpow_nonneg hB.le c
    have hprod : B * generalizedQuarterCoeff s n ≤ 4 * B ^ c := by
      nlinarith [hleft, hright, mul_nonneg (sub_nonneg.mpr hc1) hBpow]
    have hdiv : generalizedQuarterCoeff s n ≤ 4 * B ^ c / B := by
      apply (le_div_iff₀ hB).2
      nlinarith [hprod]
    have hrpow : B ^ (c - 1) = B ^ c / B := by
      rw [Real.rpow_sub hB, Real.rpow_one]
    simpa [B, c, hrpow, mul_div_assoc] using hdiv

end

end GinibreProducts
