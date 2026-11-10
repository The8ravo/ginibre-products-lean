import GinibreProducts.Estimates.MarkedCornerCoefficients

/-! The uniform leading coefficient at a marked retained corner. -/

set_option autoImplicit false

namespace GinibreProducts
noncomputable section
open PowerSeries

private lemma shiftedMass_loss {K m j : ℕ} (hK : 0 < K) (hm : 0 < m)
    (hj : j ≤ K) :
    fussBinomialMass K m j - fussBinomialMass K m (j + 1) ≤
      fussBinomialMass K m 0 / ((K : ℝ) * m) := by
  have hk : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hjR : (j : ℝ) ≤ K := Nat.cast_le.mpr hj
  let den : ℝ := ((K : ℝ) + 1) * ((K : ℝ) * m + j + 1)
  have hd : 0 < den := by dsimp [den]; positivity
  have hstep := fussBinomialMass_succ_mul K m j
  have heq : fussBinomialMass K m j - fussBinomialMass K m (j + 1) =
      fussBinomialMass K m j * ((j : ℝ) + 1) / den := by
    apply (eq_div_iff hd.ne').mpr
    dsimp [den] at *
    linear_combination -hstep
  have hfrac : ((j : ℝ) + 1) / den ≤ 1 / ((K : ℝ) * m) := by
    apply (div_le_div_iff₀ hd (mul_pos hk hmp)).mpr
    dsimp [den]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hjR) (mul_pos hk hmp).le,
      mul_nonneg (show 0 ≤ (K : ℝ) + 1 by positivity)
        (show 0 ≤ (j : ℝ) + 1 by positivity)]
  rw [heq, mul_div_assoc]
  calc
    _ ≤ fussBinomialMass K m j * (1 / ((K : ℝ) * m)) :=
      mul_le_mul_of_nonneg_left hfrac (fussBinomialMass_nonneg K m j)
    _ ≤ fussBinomialMass K m 0 * (1 / ((K : ℝ) * m)) :=
      mul_le_mul_of_nonneg_right (fussBinomialMass_le_zero K m j hK) (by positivity)
    _ = _ := by ring

private lemma shiftedMass_loss_sum {K m d : ℕ} (hK : 0 < K) (hm : 0 < m)
    (hd : d ≤ K + 1) :
    fussBinomialMass K m 0 - fussBinomialMass K m d ≤
      d * (fussBinomialMass K m 0 / ((K : ℝ) * m)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hi := ih (by omega)
    have hs := shiftedMass_loss hK hm (show d ≤ K by omega)
    push_cast
    linarith only [hi, hs]

private lemma centeredMass_exact {K m : ℕ} (hK : 0 < K) (hm : 0 < m) :
    fussBinomialMass K m 0 =
      Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * m)) *
        binomialStirlingCorrection K m := by
  rw [fussBinomialMass_zero_eq hK,
    choose_eq_stirlingMain_mul_correction hK hm, binomialStirlingMain_eq hK hm]
  have hl : lambda K ≠ 0 := (lambda_pos hK).ne'
  unfold rho
  rw [inv_pow]
  field_simp

/-- A pointed Fuss--Catalan coefficient has a relative error uniform in both
the product length and the corner exponent. -/
theorem pointedFussPowerCoefficient_relative_error {K d m : ℕ}
    (hK : 0 < K) (hd : 0 < d) (hdK : d ≤ K + 1) (hm : 0 < m) :
    |(m : ℝ) * normalizedFussPowerCoefficient K d m /
        ((d : ℝ) / ((K : ℝ) + 1) *
          Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * m))) - 1| ≤
      4 / (m : ℝ) := by
  have hk : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hk1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdKR : (d : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast hdK
  let a : ℝ := Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * m))
  let c : ℝ := binomialStirlingCorrection K m
  let q : ℝ := fussBinomialMass K m d / fussBinomialMass K m 0
  let r : ℝ := (m : ℝ) * ((K : ℝ) + 1) / (((K : ℝ) + 1) * m + d)
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := binomialStirlingCorrection_pos hK hm
  have hmass0 : fussBinomialMass K m 0 = a * c := centeredMass_exact hK hm
  have hmass0pos : 0 < fussBinomialMass K m 0 := by rw [hmass0]; positivity
  have hq0 : 0 ≤ q := div_nonneg (fussBinomialMass_nonneg K m d) hmass0pos.le
  have hq1 : q ≤ 1 := (div_le_one hmass0pos).mpr (fussBinomialMass_le_zero K m d hK)
  have hsum := shiftedMass_loss_sum hK hm hdK
  have hdfrac : (d : ℝ) / ((K : ℝ) * m) ≤ 2 / (m : ℝ) := by
    apply (div_le_div_iff₀ (mul_pos hk hmp) hmp).mpr
    nlinarith only [mul_nonneg hmp.le (sub_nonneg.mpr hdKR),
      mul_nonneg hmp.le (sub_nonneg.mpr hk1)]
  have hqloss : 1 - q ≤ 2 / (m : ℝ) := by
    calc
      _ = (fussBinomialMass K m 0 - fussBinomialMass K m d) /
          fussBinomialMass K m 0 := by dsimp [q]; field_simp
      _ ≤ (d * (fussBinomialMass K m 0 / ((K : ℝ) * m))) /
          fussBinomialMass K m 0 := div_le_div_of_nonneg_right hsum hmass0pos.le
      _ = (d : ℝ) / ((K : ℝ) * m) := by field_simp
      _ ≤ _ := hdfrac
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by
    dsimp [r]
    apply (div_le_one (by positivity)).mpr
    nlinarith only [hdR]
  have hrloss : 1 - r ≤ 1 / (m : ℝ) := by
    have hden : 0 < ((K : ℝ) + 1) * m + d := by positivity
    have heq : 1 - r = (d : ℝ) / (((K : ℝ) + 1) * m + d) := by
      dsimp [r]
      field_simp
      ring
    rw [heq]
    apply (div_le_div_iff₀ hden hmp).mpr
    nlinarith only [mul_nonneg hmp.le (sub_nonneg.mpr hdKR), hdR]
  have hp0 : 0 ≤ r * q := mul_nonneg hr0 hq0
  have hp1 : r * q ≤ 1 := (mul_le_mul hr1 hq1 hq0 (by norm_num)).trans_eq (by ring)
  have hploss : 1 - r * q ≤ 3 / (m : ℝ) := by
    have hmul := mul_le_of_le_one_left (sub_nonneg.mpr hq1) hr1
    calc
      _ = (1 - r) + r * (1 - q) := by ring
      _ ≤ 1 / (m : ℝ) + 2 / (m : ℝ) := by linarith only [hrloss, hmul, hqloss]
      _ = _ := by ring
  have hexact : (m : ℝ) * normalizedFussPowerCoefficient K d m /
      ((d : ℝ) / ((K : ℝ) + 1) * a) = r * q * c := by
    rw [normalizedFussPowerCoefficient_eq_binomial hK hd]
    dsimp [r, q]
    rw [hmass0]
    push_cast
    field_simp [ha.ne', hc.ne', hdR.ne']
  rw [hexact]
  have hcerror : |c - 1| ≤ 1 / (3 * (m : ℝ)) :=
    binomialStirlingCorrection_error hK hm
  calc
    _ = |(r * q) * (c - 1) + (r * q - 1)| := by congr 1; ring
    _ ≤ |(r * q) * (c - 1)| + |r * q - 1| := abs_add_le _ _
    _ = (r * q) * |c - 1| + (1 - r * q) := by
      rw [abs_mul, abs_of_nonneg hp0, abs_of_nonpos (sub_nonpos.mpr hp1)]
      ring
    _ ≤ 1 / (3 * (m : ℝ)) + 3 / (m : ℝ) := by
      gcongr
      exact (mul_le_mul_of_nonneg_left hcerror hp0).trans
        (mul_le_of_le_one_left (by positivity) hp1)
    _ ≤ 4 / (m : ℝ) := by
      field_simp [hmp.ne']
      norm_num

/-- The relative leading term includes the exact finite shift of the corner
monomial. For the corner table, `t` is zero or one. -/
theorem marked_shifted_fuss_coefficient_relative_error {K d m : ℕ}
    (hK : 0 < K) (hd : 0 < d) (hdK : d ≤ K + 1) (hm : 0 < m) (t : ℕ) :
    |(((m + t : ℕ) : ℝ) * rho K ^ (m + t) *
          coeff (m + t) (X ^ t * fussCatalanSeriesOver ℝ K ^ d)) /
        ((rho K ^ t * tau K ^ d) * (((m + t : ℕ) : ℝ) / (m : ℝ)) *
          ((d : ℝ) / ((K : ℝ) + 1) *
            Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * m)))) - 1| ≤
      4 / (m : ℝ) := by
  have hrho : rho K ≠ 0 := (rho_pos hK).ne'
  have htau : tau K ≠ 0 := (tau_pos hK).ne'
  have hmR : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hmt : (((m + t : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdR : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have hs : Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * m)) ≠ 0 := by
    apply (Real.sqrt_pos.mpr _).ne'
    have hk : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    positivity
  have hcoef : rho K ^ (m + t) *
      coeff (m + t) (X ^ t * fussCatalanSeriesOver ℝ K ^ d) =
        (rho K ^ t * tau K ^ d) * normalizedFussPowerCoefficient K d m := by
    rw [coeff_X_pow_mul]
    unfold normalizedFussPowerCoefficient
    rw [pow_add]
    field_simp [htau]
  have hratio :
      (((m + t : ℕ) : ℝ) * rho K ^ (m + t) *
          coeff (m + t) (X ^ t * fussCatalanSeriesOver ℝ K ^ d)) /
        ((rho K ^ t * tau K ^ d) * (((m + t : ℕ) : ℝ) / (m : ℝ)) *
          ((d : ℝ) / ((K : ℝ) + 1) *
            Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * m)))) =
        (m : ℝ) * normalizedFussPowerCoefficient K d m /
          ((d : ℝ) / ((K : ℝ) + 1) *
            Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * m))) := by
    rw [mul_assoc, hcoef]
    field_simp [hrho, htau, hmR, hmt, hdR, hs]
  rw [hratio]
  exact pointedFussPowerCoefficient_relative_error hK hd hdK hm

private theorem shifted_leading_factor_bounds {m t : ℕ} (hm : 0 < m) (ht : t ≤ 1) :
    let x : ℝ := (((m + t : ℕ) : ℝ)) / m
    1 ≤ x * Real.sqrt x ∧ x * Real.sqrt x ≤ 4 ∧
      |x * Real.sqrt x - 1| ≤ 3 / (m : ℝ) := by
  let x : ℝ := (((m + t : ℕ) : ℝ)) / m
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have ht1 : (t : ℝ) ≤ 1 := by exact_mod_cast ht
  have hx : x = 1 + (t : ℝ) / m := by dsimp [x]; push_cast; field_simp
  have hx1 : 1 ≤ x := by
    rw [hx]
    have hq0 : 0 ≤ (t : ℝ) / m := div_nonneg ht0 hm0.le
    linarith
  have hx2 : x ≤ 2 := by
    rw [hx]
    have htm : (t : ℝ) / m ≤ 1 := (div_le_one hm0).mpr (ht1.trans hm1)
    linarith
  have hs1 : 1 ≤ Real.sqrt x := by
    have h := Real.sqrt_le_sqrt hx1
    simpa using h
  have hsx : Real.sqrt x ≤ x := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by linarith, by nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (by linarith : 0 ≤ x)]⟩
  have hlow : 1 ≤ x * Real.sqrt x := by
    simpa only [one_mul] using mul_le_mul hx1 hs1 (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ x)
  have hupp : x * Real.sqrt x ≤ x ^ 2 := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_left hsx (by linarith : 0 ≤ x)
  have hsq : x ^ 2 - 1 ≤ 3 / (m : ℝ) := by
    rw [hx]
    apply (le_div_iff₀ hm0).mpr
    apply (mul_le_mul_iff_right₀ hm0).mp
    field_simp
    nlinarith [mul_self_le_mul_self ht0 ht1, mul_nonneg (sub_nonneg.mpr ht1) hm0.le]
  change 1 ≤ x * Real.sqrt x ∧ x * Real.sqrt x ≤ 4 ∧ _
  refine ⟨hlow, by nlinarith, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith

/-- In the coefficient's own index, the leading term has the manuscript's
uniform square-root form. The same absolute constant covers both shifts. -/
theorem marked_shifted_fuss_coefficient_relative_error_own_index {K d m t : ℕ}
    (hK : 0 < K) (hd : 0 < d) (hdK : d ≤ K + 1) (hm : 0 < m) (ht : t ≤ 1) :
    |(((m + t : ℕ) : ℝ) * rho K ^ (m + t) *
          coeff (m + t) (X ^ t * fussCatalanSeriesOver ℝ K ^ d)) /
        ((rho K ^ t * tau K ^ d) *
          ((d : ℝ) / ((K : ℝ) + 1) *
            Real.sqrt (((K : ℝ) + 1) /
              (2 * Real.pi * K * (((m + t : ℕ) : ℝ)))))) - 1| ≤
      40 / (((m + t : ℕ) : ℝ)) := by
  let n : ℝ := ((m + t : ℕ) : ℝ)
  let x : ℝ := n / m
  let a : ℝ := x * Real.sqrt x
  let critical : ℝ := rho K ^ t * tau K ^ d
  let l (j : ℝ) : ℝ := (d : ℝ) / ((K : ℝ) + 1) *
    Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * j))
  let numerator : ℝ := n * rho K ^ (m + t) *
    coeff (m + t) (X ^ t * fussCatalanSeriesOver ℝ K ^ d)
  let q : ℝ := numerator / (critical * (n / m) * l m)
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn0 : 0 < n := by dsimp [n]; positivity
  have hk0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hc0 : 0 < critical := mul_pos (pow_pos (rho_pos hK) _) (pow_pos (tau_pos hK) _)
  have hl0 : 0 < l n := by dsimp [l]; positivity
  obtain ⟨ha1, ha4, haloss⟩ := shifted_leading_factor_bounds hm ht
  change 1 ≤ a at ha1
  change a ≤ 4 at ha4
  change |a - 1| ≤ 3 / (m : ℝ) at haloss
  have hroot :
      Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * n)) *
          Real.sqrt (n / m) =
        Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * m)) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ ((K : ℝ) + 1) / (2 * Real.pi * K * n))]
    congr 1
    field_simp
  have hden : critical * (n / m) * l m = a * (critical * l n) := by
    dsimp [l, a, x]
    rw [← hroot]
    ring
  have hratio : numerator / (critical * l n) = a * q := by
    dsimp [q]
    rw [hden]
    field_simp [(mul_pos hc0 hl0).ne', (lt_of_lt_of_le zero_lt_one ha1).ne']
  have hq : |q - 1| ≤ 4 / (m : ℝ) :=
    marked_shifted_fuss_coefficient_relative_error hK hd hdK hm t
  have hn2 : n ≤ 2 * (m : ℝ) := by
    dsimp [n]
    push_cast
    have ht1 : (t : ℝ) ≤ 1 := by exact_mod_cast ht
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  change |numerator / (critical * l n) - 1| ≤ 40 / n
  rw [hratio]
  calc
    _ = |a * (q - 1) + (a - 1)| := by congr 1; ring
    _ ≤ |a * (q - 1)| + |a - 1| := abs_add_le _ _
    _ = a * |q - 1| + |a - 1| := by rw [abs_mul, abs_of_nonneg (by linarith)]
    _ ≤ 4 * (4 / (m : ℝ)) + 3 / (m : ℝ) := by
      exact add_le_add (mul_le_mul ha4 hq (abs_nonneg _) (by norm_num)) haloss
    _ = 19 / (m : ℝ) := by ring
    _ ≤ 40 / n := by
      apply (div_le_div_iff₀ hm0 hn0).mpr
      nlinarith only [hn2, hm0]

/-- Literal retained-corner form of the uniform asymptotic. All colors and
passage types are covered by one index cutoff and one error constant. -/
theorem marked_sideFactor_coefficient_relative_error {K : ℕ} (hK : 0 < K)
    (c : Ribbon.CornerFactors.Corner) (hc : Ribbon.CornerFactors.Admissible K c)
    (n : ℕ) (hn : 2 ≤ n) :
    |(rho K ^ n * coeff n
        (X * derivative ℝ
          (Ribbon.CornerFactors.sideFactor K X (fussCatalanSeriesOver ℝ K) c))) /
        (Ribbon.CornerFactors.sideFactor K (rho K) (tau K) c *
          ((Ribbon.CornerFactors.exposed K c : ℝ) / ((K : ℝ) + 1) *
            Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * n)))) - 1| ≤
      40 / (n : ℝ) := by
  have ht : Ribbon.CornerFactors.upperIndicator c ≤ 1 := by
    cases c with
    | mk i p => cases p <;> simp [Ribbon.CornerFactors.upperIndicator]
  have hd : Ribbon.CornerFactors.exposed K c ≤ K + 1 := by
    cases c with
    | mk i p => cases p <;>
        simp only [Ribbon.CornerFactors.Admissible, Ribbon.CornerFactors.exposed] at * <;> omega
  have hdpos : 0 < Ribbon.CornerFactors.exposed K c := by
    cases c with
    | mk i p => cases p <;> simp [Ribbon.CornerFactors.exposed]
  have hm : 0 < n - Ribbon.CornerFactors.upperIndicator c := by omega
  have heq : n - Ribbon.CornerFactors.upperIndicator c +
      Ribbon.CornerFactors.upperIndicator c = n := Nat.sub_add_cancel (by omega)
  have h := marked_shifted_fuss_coefficient_relative_error_own_index hK hdpos hd hm ht
  simp only [heq] at h
  unfold Ribbon.CornerFactors.sideFactor
  rw [coeff_pointed_shifted_fuss]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

end
end GinibreProducts
