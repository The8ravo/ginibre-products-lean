import GinibreProducts.Estimates.SingularBinomial

/-! The fixed-face envelope follows directly from the exact binomial majorant. -/

set_option autoImplicit false

namespace GinibreProducts
noncomputable section

private theorem quarterCoeff_le_fixed_power_of_le_four (s n : ℕ) (hs : s ≤ 4) :
    generalizedQuarterCoeff s n ≤ ((n : ℝ) + 1) ^ ((s : ℝ) / 4 - 1) := by
  let a : ℝ := (s : ℝ) / 4 - 1
  have ha : a ≤ 0 := by
    have h : (s : ℝ) ≤ 4 := by exact_mod_cast hs
    dsimp [a]
    linarith
  induction n with
  | zero => simp only [generalizedQuarterCoeff_zero, Nat.cast_zero, zero_add, Real.one_rpow, le_refl]
  | succ n ih =>
    let x : ℝ := (n : ℝ) + 1
    have hx : 0 < x := by dsimp [x]; positivity
    have hy : 0 < 1 + x⁻¹ := by positivity
    have hlog : Real.log (1 + x⁻¹) ≤ x⁻¹ := by
      simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos hy
    have hratio : 1 + a / x ≤ (1 + x⁻¹) ^ a := by
      rw [Real.rpow_def_of_pos hy, div_eq_mul_inv, mul_comm a]
      linarith [mul_le_mul_of_nonpos_right hlog ha, Real.add_one_le_exp (Real.log (1 + x⁻¹) * a)]
    have hrec := generalizedQuarterCoeff_recurrence s n
    have hpar : (n : ℝ) + (s : ℝ) / 4 = x + a := by dsimp [x, a]; ring
    rw [hpar] at hrec
    change x * generalizedQuarterCoeff s (n + 1) = (x + a) * generalizedQuarterCoeff s n at hrec
    have hrec' : generalizedQuarterCoeff s (n + 1) = generalizedQuarterCoeff s n * (1 + a / x) := by
      apply mul_left_cancel₀ hx.ne'
      rw [hrec]
      field_simp [hx.ne']
    change generalizedQuarterCoeff s n ≤ x ^ a at ih
    rw [hrec']
    calc
      _ ≤ generalizedQuarterCoeff s n * (1 + x⁻¹) ^ a :=
        mul_le_mul_of_nonneg_left hratio (generalizedQuarterCoeff_nonneg s n)
      _ ≤ x ^ a * (1 + x⁻¹) ^ a := mul_le_mul_of_nonneg_right ih (by positivity)
      _ = _ := by
        rw [← Real.mul_rpow hx.le hy.le]
        congr 1
        rw [Nat.cast_succ]
        change x * (1 + x⁻¹) = x + 1
        field_simp [hx.ne']


/-- For a fixed positive number of singular sides the face convolution has the
power decay of its generalized binomial majorant. -/
theorem singularFaceConvolution_fixed_bound (singular : ℕ)
    (hs : 1 ≤ singular) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      singularFaceConvolution singular n ≤
        C * fractionalWeight ((singular : ℝ) / 4 - 1) n := by
  let c : ℝ := (singular : ℝ) / 4
  have hc : 0 < c := by
    have hs' : (0 : ℝ) < singular := by exact_mod_cast hs
    dsimp [c]
    positivity
  refine ⟨4 ^ singular * (1 + c), by positivity, fun n => ?_⟩
  apply (singularFaceConvolution_le_generalizedQuarterCoeff singular n).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change generalizedQuarterCoeff singular n ≤ (1 + c) * ((n : ℝ) + 1) ^ (c - 1)
  by_cases hsmall : singular ≤ 4
  · have h := quarterCoeff_le_fixed_power_of_le_four singular n hsmall
    have hcoef : (1 : ℝ) ≤ 1 + c := by linarith
    have hnonneg : 0 ≤ ((n : ℝ) + 1) ^ (c - 1) := by positivity
    exact h.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef hnonneg)
  · by_cases hn : n = 0
    · subst n
      simp only [generalizedQuarterCoeff_zero, Nat.cast_zero, zero_add, Real.one_rpow, mul_one]
      linarith
    · have h4 : 4 ≤ singular := (Nat.lt_of_not_ge hsmall).le
      have hc1 : 1 ≤ c := by
        have h4' : (4 : ℝ) ≤ singular := by exact_mod_cast h4
        dsimp [c]
        linarith
      exact (generalizedQuarterCoeff_le_power_of_four_le singular n h4
        (Nat.one_le_iff_ne_zero.mpr hn)).trans
        (mul_le_mul (by change c ≤ 1 + c; linarith) (Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith)
          (sub_nonneg.mpr hc1)) (by positivity) (by positivity))

end
end GinibreProducts
