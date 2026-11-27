import GinibreProducts.Estimates.MarkedCornerCoefficients

/-! The uniform leading coefficient at a marked retained corner. -/

set_option autoImplicit false

namespace GinibreProducts
noncomputable section
open PowerSeries

/-- Sum the loss in the binomial atom as the trial count increases by `d`. -/
private lemma shiftedMass_loss_sum {K m d : ℕ} (hK : 0 < K) (hm : 0 < m)
    {C : ℝ} (hC : 0 ≤ C) (hd : (d : ℝ) ≤ C * (K + 1)) :
    fussBinomialMass K m 0 - fussBinomialMass K m d ≤
      d * (fussBinomialMass K m 0 * (C / ((K : ℝ) * m))) := by
  have hKm : 0 < (K : ℝ) * m := by positivity
  induction d with
  | zero => simp
  | succ j ih =>
    push_cast at hd ⊢
    have hi := ih (by linarith)
    let den : ℝ := ((K : ℝ) + 1) * ((K : ℝ) * m + j + 1)
    have hden : 0 < den := by dsimp [den]; positivity
    have hfrac : ((j : ℝ) + 1) / den ≤ C / ((K : ℝ) * m) := by
      apply (div_le_div_iff₀ hden hKm).mpr
      calc
        _ ≤ C * ((K : ℝ) + 1) * ((K : ℝ) * m) :=
          mul_le_mul_of_nonneg_right hd hKm.le
        _ = C * (((K : ℝ) + 1) * ((K : ℝ) * m)) := mul_assoc _ _ _
        _ ≤ C * den := by dsimp [den]; gcongr; linarith [Nat.cast_nonneg (α := ℝ) j]
    have heq : (fussBinomialMass K m j - fussBinomialMass K m (j + 1)) =
        fussBinomialMass K m j * (((j : ℝ) + 1) / den) := by
      rw [← mul_div_assoc, eq_div_iff hden.ne']
      dsimp [den]
      linear_combination -(fussBinomialMass_succ_mul K m j)
    have hs := mul_le_mul (fussBinomialMass_le_zero K m j hK) hfrac (by positivity)
      (fussBinomialMass_nonneg K m 0)
    rw [← heq] at hs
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

/-- Uniform relative error for Raney coefficients with `d ≤ C (K+1)`.
Multiplying by `m` expresses the limit at the marked-corner scale. -/
theorem pointedFussPowerCoefficient_relative_error_of_le {K d m : ℕ}
    (hK : 0 < K) (hd : 0 < d) (hm : 0 < m)
    {C : ℝ} (hC : 0 ≤ C) (hdK : (d : ℝ) ≤ C * (K + 1)) :
    |(m : ℝ) * normalizedFussPowerCoefficient K d m /
        ((d : ℝ) / ((K : ℝ) + 1) *
          Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * m))) - 1| ≤
      (2 * C ^ 2 + C + 1) / (m : ℝ) := by
  have hk : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hk1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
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
  have hqloss : 1 - q ≤ 2 * C ^ 2 / (m : ℝ) := by
    calc
      _ = (fussBinomialMass K m 0 - fussBinomialMass K m d) /
          fussBinomialMass K m 0 := by dsimp [q]; field_simp
      _ ≤ (d * (fussBinomialMass K m 0 * (C / ((K : ℝ) * m)))) /
          fussBinomialMass K m 0 :=
        div_le_div_of_nonneg_right (shiftedMass_loss_sum hK hm hC hdK) hmass0pos.le
      _ = (d : ℝ) * C / ((K : ℝ) * m) := by field_simp
      _ ≤ _ := by
        rw [← div_div]
        apply div_le_div_of_nonneg_right _ hmp.le
        apply (div_le_iff₀ hk).mpr
        nlinarith only [mul_le_mul_of_nonneg_right hdK hC,
          mul_nonneg (sq_nonneg C) (sub_nonneg.mpr hk1)]
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by
    dsimp [r]
    apply (div_le_one (by positivity)).mpr
    nlinarith only [hdR]
  have hrloss : 1 - r ≤ C / (m : ℝ) := by
    have hden : 0 < ((K : ℝ) + 1) * m + d := by positivity
    have heq : 1 - r = (d : ℝ) / (((K : ℝ) + 1) * m + d) := by
      dsimp [r]
      field_simp
      ring
    rw [heq]
    apply (div_le_div_iff₀ hden hmp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hdK hmp.le, mul_nonneg hC hdR.le]
  have hp0 : 0 ≤ r * q := mul_nonneg hr0 hq0
  have hp1 : r * q ≤ 1 := (mul_le_mul hr1 hq1 hq0 (by norm_num)).trans_eq (by ring)
  have hploss : 1 - r * q ≤ (2 * C ^ 2 + C) / (m : ℝ) := by
    rw [add_div]
    nlinarith only [hrloss, hqloss, mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hq1)]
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
    _ ≤ 1 / (3 * (m : ℝ)) + (2 * C ^ 2 + C) / (m : ℝ) := by
      gcongr
      exact (mul_le_mul_of_nonneg_left hcerror hp0).trans
        (mul_le_of_le_one_left (by positivity) hp1)
    _ ≤ _ := by
      have hstep : 1 / (3 * (m : ℝ)) ≤ 1 / (m : ℝ) :=
        one_div_le_one_div_of_le hmp (by linarith)
      rw [add_div (2 * C ^ 2 + C) (1 : ℝ) (m : ℝ)]
      linarith only [hstep]

/-- The corner range `1 ≤ d ≤ K+1` uses the constant four. -/
theorem pointedFussPowerCoefficient_relative_error {K d m : ℕ}
    (hK : 0 < K) (hd : 0 < d) (hdK : d ≤ K + 1) (hm : 0 < m) :
    |(m : ℝ) * normalizedFussPowerCoefficient K d m /
        ((d : ℝ) / ((K : ℝ) + 1) *
          Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * m))) - 1| ≤
      4 / (m : ℝ) := by
  have h : (d : ℝ) ≤ 1 * ((K : ℝ) + 1) := by simpa only [one_mul] using
    (show (d : ℝ) ≤ (K : ℝ) + 1 by exact_mod_cast hdK)
  have herr := pointedFussPowerCoefficient_relative_error_of_le hK hd hm (by norm_num) h
  norm_num at herr
  exact herr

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
  have hk : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs : Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * m)) ≠ 0 := by positivity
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
  have ht1 : (t : ℝ) ≤ 1 := by exact_mod_cast ht
  have hx : x = 1 + (t : ℝ) / m := by dsimp [x]; push_cast; field_simp
  have hx1 : 1 ≤ x := by rw [hx]; exact le_add_of_nonneg_right (by positivity)
  have hx2 : x ≤ 2 := by rw [hx]; linarith [(div_le_one hm0).mpr (ht1.trans hm1)]
  have hs1 : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx1
  have hlow : 1 ≤ x * Real.sqrt x := by
    simpa only [one_mul] using mul_le_mul hx1 hs1 (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
  have hupp : x * Real.sqrt x ≤ x * x :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr hx1)) (by positivity)
  have hsq : x * x - 1 ≤ 3 / (m : ℝ) := by
    calc
      _ = (x + 1) * (x - 1) := by ring
      _ = (x + 1) * ((t : ℝ) / m) := by rw [show x - 1 = (t : ℝ) / m by rw [hx]; ring]
      _ ≤ 3 * (1 / (m : ℝ)) :=
        mul_le_mul (by linarith) (div_le_div_of_nonneg_right ht1 hm0.le)
          (by positivity) (by norm_num)
      _ = _ := by ring
  change 1 ≤ x * Real.sqrt x ∧ x * Real.sqrt x ≤ 4 ∧ _
  refine ⟨hlow, hupp.trans (by nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ x) hx2]), ?_⟩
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
