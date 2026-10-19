import GinibreProducts.Estimates.MarkedCornerCoefficients
import GinibreProducts.Estimates.MarkedFussAsymptotic

/-! The uniform leading coefficient at a marked retained corner. -/

set_option autoImplicit false

namespace GinibreProducts
noncomputable section
open PowerSeries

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
