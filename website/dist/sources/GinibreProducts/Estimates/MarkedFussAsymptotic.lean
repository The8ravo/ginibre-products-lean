import GinibreProducts.Estimates.FussBounds

set_option autoImplicit false
namespace GinibreProducts
noncomputable section

private lemma shiftedMass_step (K m j : ℕ) :
    fussBinomialMass K m (j + 1) *
        (((K : ℝ) + 1) * ((K : ℝ) * m + j + 1)) =
      fussBinomialMass K m j * ((K : ℝ) * (((K : ℝ) + 1) * m + j + 1)) := by
  have hsub : (K + 1) * m + j + 1 - m = K * m + j + 1 := by
    simp only [Nat.add_mul, Nat.one_mul]
    omega
  have hc := Nat.choose_mul_succ_eq ((K + 1) * m + j) m
  rw [hsub] at hc
  have hcR : (Nat.choose ((K + 1) * m + j) m : ℝ) *
      (((K : ℝ) + 1) * m + j + 1) =
      (Nat.choose ((K + 1) * m + j + 1) m : ℝ) *
        ((K : ℝ) * m + j + 1) := by exact_mod_cast hc
  let q : ℝ := (K : ℝ) / ((K : ℝ) + 1)
  let w : ℝ := (1 / ((K : ℝ) + 1)) ^ m * q ^ (K * m + j)
  have hk : (K : ℝ) + 1 ≠ 0 := by positivity
  have hratio : (Nat.choose ((K + 1) * m + j + 1) m : ℝ) * q *
      (((K : ℝ) + 1) * ((K : ℝ) * m + j + 1)) =
      (Nat.choose ((K + 1) * m + j) m : ℝ) *
        ((K : ℝ) * (((K : ℝ) + 1) * m + j + 1)) := by
    dsimp [q]
    field_simp
    nlinarith only [congrArg (fun x : ℝ => x * K) hcR]
  calc
    _ = ((Nat.choose ((K + 1) * m + j + 1) m : ℝ) * q *
      (((K : ℝ) + 1) * ((K : ℝ) * m + j + 1))) * w := by
      dsimp [fussBinomialMass, q, w]
      rw [show (K + 1) * m + (j + 1) = (K + 1) * m + j + 1 by omega]
      rw [show K * m + (j + 1) = (K * m + j) + 1 by omega]
      simp only [pow_add, pow_one]
      ring
    _ = _ := by
      rw [hratio]
      dsimp [fussBinomialMass, q, w]
      ring

private lemma shiftedMass_loss {K m j : ℕ} (hK : 0 < K) (hm : 0 < m)
    (hj : j ≤ K) :
    fussBinomialMass K m j - fussBinomialMass K m (j + 1) ≤
      fussBinomialMass K m 0 / ((K : ℝ) * m) := by
  have hk : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hjR : (j : ℝ) ≤ K := Nat.cast_le.mpr hj
  let den : ℝ := ((K : ℝ) + 1) * ((K : ℝ) * m + j + 1)
  have hd : 0 < den := by dsimp [den]; positivity
  have hstep := shiftedMass_step K m j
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
    have hb : fussBinomialMass K m 0 - fussBinomialMass K m d ≤
        (2 / (m : ℝ)) * fussBinomialMass K m 0 := by
      apply hsum.trans
      calc
        _ = ((d : ℝ) / ((K : ℝ) * m)) * fussBinomialMass K m 0 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hdfrac hmass0pos.le
    calc
      _ = (fussBinomialMass K m 0 - fussBinomialMass K m d) /
          fussBinomialMass K m 0 := by dsimp [q]; field_simp
      _ ≤ ((2 / (m : ℝ)) * fussBinomialMass K m 0) /
          fussBinomialMass K m 0 := div_le_div_of_nonneg_right hb hmass0pos.le
      _ = _ := by field_simp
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
    have hmul : r * (1 - q) ≤ 1 - q :=
      mul_le_of_le_one_left (sub_nonneg.mpr hq1) hr1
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
      have hx := mul_le_mul_of_nonneg_left hcerror hp0
      have hy : r * q * (1 / (3 * (m : ℝ))) ≤ 1 / (3 * (m : ℝ)) :=
        mul_le_of_le_one_left (by positivity) hp1
      linarith only [hx, hy, hploss]
    _ = (10 / 3 : ℝ) / (m : ℝ) := by ring
    _ ≤ 4 / (m : ℝ) := div_le_div_of_nonneg_right (by norm_num) hmp.le

end
end GinibreProducts
