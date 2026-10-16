import GinibreProducts.Estimates.Stirling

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
    <;> ring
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

private lemma fuss_choose_step (K m ν : ℕ) :
    Nat.choose ((K + 1) * m + ν + 1) m * K ≤
      Nat.choose ((K + 1) * m + ν) m * (K + 1) := by
  let n := (K + 1) * m + ν
  have hsub : n + 1 - m = K * m + ν + 1 := by
    dsimp [n]
    simp only [Nat.add_mul, Nat.one_mul]
    omega
  have hchoose := Nat.choose_mul_succ_eq n m
  rw [hsub] at hchoose
  have hweight : K * (n + 1) ≤ (K + 1) * (K * m + ν + 1) := by
    dsimp [n]
    nlinarith
  change Nat.choose (n + 1) m * K ≤ Nat.choose n m * (K + 1)
  apply Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < n + 1)
  calc
    (Nat.choose (n + 1) m * K) * (n + 1) =
        Nat.choose (n + 1) m * (K * (n + 1)) := by ring
    _ ≤ Nat.choose (n + 1) m * ((K + 1) * (K * m + ν + 1)) :=
      Nat.mul_le_mul_left _ hweight
    _ = (Nat.choose (n + 1) m * (K * m + ν + 1)) * (K + 1) := by ring
    _ = (Nat.choose n m * (n + 1)) * (K + 1) := by rw [← hchoose]
    _ = (Nat.choose n m * (K + 1)) * (n + 1) := by ring

/-- Adding one failure past the saddle cannot increase the atom. -/
theorem fussBinomialMass_succ_le (K m ν : ℕ) (hK : 0 < K) :
    fussBinomialMass K m (ν + 1) ≤ fussBinomialMass K m ν := by
  let n := (K + 1) * m + ν
  let q : ℝ := (K : ℝ) / ((K : ℝ) + 1)
  let w : ℝ := (1 / ((K : ℝ) + 1)) ^ m * q ^ (K * m + ν)
  have hq : 0 < q := div_pos (Nat.cast_pos.mpr hK) (by positivity)
  have hw : 0 ≤ w :=
    mul_nonneg (by positivity) (pow_nonneg hq.le _)
  have hratio : (Nat.choose (n + 1) m : ℝ) * q ≤ (Nat.choose n m : ℝ) := by
    dsimp only [q]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < (K : ℝ) + 1)).mpr
    exact_mod_cast fuss_choose_step K m ν
  calc
    fussBinomialMass K m (ν + 1) =
        ((Nat.choose (n + 1) m : ℝ) * q) * w := by
      dsimp [fussBinomialMass, n, q, w]
      simp only [Nat.add_assoc, pow_add, pow_one]
      ring
    _ ≤ (Nat.choose n m : ℝ) * w := mul_le_mul_of_nonneg_right hratio hw
    _ = fussBinomialMass K m ν := by
      dsimp [fussBinomialMass, n, q, w]
      ring

/-- Every right-shifted binomial atom is bounded by its saddle atom. -/
theorem fussBinomialMass_le_zero (K m ν : ℕ) (hK : 0 < K) :
    fussBinomialMass K m ν ≤ fussBinomialMass K m 0 := by
  induction ν with
  | zero => exact le_rfl
  | succ ν ih => exact (fussBinomialMass_succ_le K m ν hK).trans ih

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


