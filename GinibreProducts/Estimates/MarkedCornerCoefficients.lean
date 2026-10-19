import GinibreProducts.Estimates.FussBounds
import GinibreProducts.Ribbon.CornerFactors
import Mathlib.RingTheory.PowerSeries.Derivative

/-! Coefficient bounds for a mark at a specified retained corner.
The factor `d/(K+1)` is retained, uniformly in the root color. -/

set_option autoImplicit false

namespace GinibreProducts
noncomputable section
open PowerSeries

/-- Pointing the size of a genuine corner monomial. -/
theorem coeff_pointed_shifted_fuss (K t d n : ℕ) :
    coeff n (X * derivative ℝ (X ^ t * fussCatalanSeriesOver ℝ K ^ d)) =
      (n : ℝ) * coeff n (X ^ t * fussCatalanSeriesOver ℝ K ^ d) := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

/-- A size-pointed power has a uniform square-root envelope with its exact
root-color prefactor. No exponent bound is needed in this estimate. -/
theorem times_normalizedFussPowerCoefficient_bound {K : ℕ} (hK : 0 < K)
    (d m : ℕ) :
    (m : ℝ) * normalizedFussPowerCoefficient K d m ≤
      (Real.exp 1 * Real.sqrt (2 / Real.pi)) *
        ((d : ℝ) / ((K : ℝ) + 1)) *
          ((m : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
  by_cases hm : m = 0
  · simp only [hm, Nat.cast_zero, zero_mul, zero_add, Real.one_rpow]
    positivity
  by_cases hd : d = 0
  · simp [hd, normalizedFussPowerCoefficient_zero_power, hm]
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd
  have hden : (0 : ℝ) < (((K + 1) * m + d : ℕ) : ℝ) := by positivity
  have hpref : (m : ℝ) * ((d : ℝ) / (((K + 1) * m + d : ℕ) : ℝ)) ≤
      (d : ℝ) / ((K : ℝ) + 1) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hden (by positivity : 0 < (K : ℝ) + 1)).mpr
    push_cast
    nlinarith [sq_nonneg (d : ℝ)]
  rw [normalizedFussPowerCoefficient_eq_binomial hK hdpos, ← mul_assoc]
  have hmass := (fussBinomialMass_le_zero K m d hK).trans
    (fussBinomialMass_zero_upper hK hmpos)
  calc
    _ ≤ ((d : ℝ) / ((K : ℝ) + 1)) *
        (Real.exp 1 * Real.sqrt (2 / Real.pi) *
          ((m : ℝ) + 1) ^ (-(1 : ℝ) / 2)) :=
      mul_le_mul hpref hmass (fussBinomialMass_nonneg K m d) (by positivity)
    _ = _ := by ring

private theorem halfWeight_le_four_succ (m : ℕ) :
    ((m : ℝ) + 1) ^ (-(1 : ℝ) / 2) ≤
      4 * (((m + 1 : ℕ) : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
  have hx : 0 < (m : ℝ) + 1 := by positivity
  have hy : 0 < (((m + 1 : ℕ) : ℝ) + 1) := by positivity
  have harg : (((m + 1 : ℕ) : ℝ) + 1) ≤ 4 * ((m : ℝ) + 1) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hb := Real.rpow_le_rpow_of_nonpos hy harg (by norm_num : -(1 : ℝ) / 2 ≤ 0)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hx.le] at hb
  have hfour : (4 : ℝ) ^ (-(1 : ℝ) / 2) = 1 / 2 := by
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_eq_rpow]
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq_eq_abs]
    norm_num
  rw [hfour] at hb
  nlinarith [Real.rpow_pos_of_pos hy (-(1 : ℝ) / 2)]

private theorem exp_sqrt_le_fussConstant :
    Real.exp 1 * Real.sqrt (2 / Real.pi) ≤ fussPowerBoundConstant 1 := by
  unfold fussPowerBoundConstant
  norm_num only [abs_one]
  have hp : 0 ≤ Real.exp 1 * Real.sqrt (2 / Real.pi) := by positivity
  nlinarith

/-- An unshifted or once-shifted marked corner has a uniform envelope in
its own coefficient index. The constant is absolute. -/
theorem marked_corner_coefficient_bound {K t d : ℕ} (hK : 0 < K)
    (ht : t ≤ 1) (hd : d ≤ K + 1) (n : ℕ) :
    (n : ℝ) * rho K ^ n *
        coeff n (X ^ t * fussCatalanSeriesOver ℝ K ^ d) ≤
      (4 * fussPowerBoundConstant 1) * (rho K ^ t * tau K ^ d) *
        ((t : ℝ) * sideWeight n + (d : ℝ) / ((K : ℝ) + 1) *
          ((n : ℝ) + 1) ^ (-(1 : ℝ) / 2)) := by
  have hrho := (rho_pos hK).le
  have htau := (tau_pos hK).le
  have hconst := (fussPowerBoundConstant_pos 1).le
  have hcrit : 0 ≤ rho K ^ t * tau K ^ d :=
    mul_nonneg (pow_nonneg hrho _) (pow_nonneg htau _)
  have hbound (m : ℕ) :
      (m : ℝ) * normalizedFussPowerCoefficient K d m ≤
        fussPowerBoundConstant 1 * ((d : ℝ) / ((K : ℝ) + 1)) *
          ((m : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
    apply (times_normalizedFussPowerCoefficient_bound hK d m).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right exp_sqrt_le_fussConstant (by positivity)) (by positivity)
  have hraw (m : ℕ) :
      rho K ^ (m + t) * coeff (m + t)
          (X ^ t * fussCatalanSeriesOver ℝ K ^ d) =
        (rho K ^ t * tau K ^ d) * normalizedFussPowerCoefficient K d m := by
    have hτ : tau K ^ d ≠ 0 := pow_ne_zero _ (tau_pos hK).ne'
    rw [coeff_X_pow_mul]
    unfold normalizedFussPowerCoefficient
    rw [pow_add]
    field_simp
  have htcase : t = 0 ∨ t = 1 := by omega
  rcases htcase with rfl | rfl
  · have hh := mul_le_mul_of_nonneg_left (hbound n) hcrit
    simp only [Nat.add_zero, pow_zero, one_mul, Nat.cast_zero, zero_mul, zero_add] at *
    rw [mul_assoc, hraw n]
    norm_num only [Nat.cast_zero, pow_zero, one_mul, zero_mul, zero_add]
    have hn : 0 ≤ fussPowerBoundConstant 1 * (tau K ^ d) *
        ((d : ℝ) / ((K : ℝ) + 1)) * ((n : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by positivity
    nlinarith only [hh, hn]
  · cases n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hconst) hcrit)
        (add_nonneg (mul_nonneg (by norm_num) (sideWeight_nonneg _)) (by positivity))
    | succ m =>
      have hq := normalizedFussPowerCoefficient_bound 1 hK
        (ν := d) (m := m) (by
          simpa only [one_mul, Nat.cast_add, Nat.cast_one] using
            (Nat.cast_le.mpr hd : (d : ℝ) ≤ ((K + 1 : ℕ) : ℝ)))
      have hw := sideWeight_le_four_mul (i := m) (n := m + 1) (by omega)
      have hh := halfWeight_le_four_succ m
      have hb := hbound m
      have hd0 : (0 : ℝ) ≤ (d : ℝ) / ((K : ℝ) + 1) := by positivity
      have hc0 := (fussPowerBoundConstant_pos 1).le
      have hx := mul_le_mul_of_nonneg_left hw hc0
      have hy := mul_le_mul_of_nonneg_left hh (mul_nonneg hc0 hd0)
      have hadd : ((m : ℝ) + 1) * normalizedFussPowerCoefficient K d m ≤
          (4 * fussPowerBoundConstant 1) *
            (sideWeight (m + 1) + (d : ℝ) / ((K : ℝ) + 1) *
              (((m + 1 : ℕ) : ℝ) + 1) ^ (-(1 : ℝ) / 2)) := by
        nlinarith only [hq, hx, hb, hy]
      have hout := mul_le_mul_of_nonneg_left hadd hcrit
      rw [mul_assoc, hraw m]
      push_cast
      norm_num only [Nat.cast_one, one_mul, pow_one] at *
      simpa only [Nat.cast_add, Nat.cast_one, mul_assoc, mul_left_comm, mul_comm] using hout

/-- The coefficient estimate applies directly to the actual three-row corner
table. The mark is in this retained corner, not on an entire edge side. -/
theorem marked_sideFactor_coefficient_bound {K : ℕ} (hK : 0 < K)
    (c : Ribbon.CornerFactors.Corner) (hc : Ribbon.CornerFactors.Admissible K c)
    (n : ℕ) :
    rho K ^ n * coeff n
        (X * derivative ℝ
          (Ribbon.CornerFactors.sideFactor K X (fussCatalanSeriesOver ℝ K) c)) ≤
      (4 * fussPowerBoundConstant 1) *
        Ribbon.CornerFactors.sideFactor K (rho K) (tau K) c *
          ((Ribbon.CornerFactors.upperIndicator c : ℝ) * sideWeight n +
            (Ribbon.CornerFactors.exposed K c : ℝ) / ((K : ℝ) + 1) *
              ((n : ℝ) + 1) ^ (-(1 : ℝ) / 2)) := by
  have ht : Ribbon.CornerFactors.upperIndicator c ≤ 1 := by
    cases c with
    | mk i p => cases p <;> simp [Ribbon.CornerFactors.upperIndicator]
  have hd : Ribbon.CornerFactors.exposed K c ≤ K + 1 := by
    cases c with
    | mk i p => cases p <;>
        simp only [Ribbon.CornerFactors.Admissible, Ribbon.CornerFactors.exposed] at * <;> omega
  unfold Ribbon.CornerFactors.sideFactor
  rw [coeff_pointed_shifted_fuss]
  have h := marked_corner_coefficient_bound hK ht hd n
  convert h using 1
  ring

/-- The explicit upper-turn mark contributes an atom only at index one;
all positive tree sizes retain the root-color prefactor. -/
theorem marked_corner_coefficient_atom_bound {K t : ℕ} (hK : 0 < K)
    (ht : t ≤ 1) (d n : ℕ) :
    (n : ℝ) * rho K ^ n *
        coeff n (X ^ t * fussCatalanSeriesOver ℝ K ^ d) ≤
      (8 * fussPowerBoundConstant 1) * (rho K ^ t * tau K ^ d) *
        ((if n = 1 then (t : ℝ) else 0) + (d : ℝ) / ((K : ℝ) + 1) *
          ((n : ℝ) + 1) ^ (-(1 : ℝ) / 2)) := by
  have hconst := (fussPowerBoundConstant_pos 1).le
  have hcrit : 0 ≤ rho K ^ t * tau K ^ d :=
    mul_nonneg (pow_nonneg (rho_pos hK).le _) (pow_nonneg (tau_pos hK).le _)
  have hbound (m : ℕ) :
      (m : ℝ) * normalizedFussPowerCoefficient K d m ≤
        fussPowerBoundConstant 1 * ((d : ℝ) / ((K : ℝ) + 1)) *
          ((m : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
    apply (times_normalizedFussPowerCoefficient_bound hK d m).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right exp_sqrt_le_fussConstant (by positivity)) (by positivity)
  have hraw (m : ℕ) :
      rho K ^ (m + t) * coeff (m + t)
          (X ^ t * fussCatalanSeriesOver ℝ K ^ d) =
        (rho K ^ t * tau K ^ d) * normalizedFussPowerCoefficient K d m := by
    have hτ : tau K ^ d ≠ 0 := pow_ne_zero _ (tau_pos hK).ne'
    rw [coeff_X_pow_mul]
    unfold normalizedFussPowerCoefficient
    rw [pow_add]
    field_simp
  have htcase : t = 0 ∨ t = 1 := by omega
  rcases htcase with rfl | rfl
  · have hh := mul_le_mul_of_nonneg_left (hbound n) hcrit
    simp only [Nat.add_zero, pow_zero, one_mul, Nat.cast_zero, ite_self, zero_add] at *
    rw [mul_assoc, hraw n]
    have hnonneg : 0 ≤ fussPowerBoundConstant 1 * tau K ^ d *
        ((d : ℝ) / ((K : ℝ) + 1)) * ((n : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by positivity
    nlinarith only [hh, hnonneg]
  · cases n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, zero_ne_one, if_false, zero_add]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hconst) hcrit) (by positivity)
    | succ n =>
      cases n with
      | zero =>
        have htau1 : 1 ≤ tau K := by
          unfold tau
          apply (le_div_iff₀ (Nat.cast_pos.mpr hK)).mpr
          linarith
        have hq : normalizedFussPowerCoefficient K d 0 ≤ 1 := by
          rw [normalizedFussPowerCoefficient_zero_index, ← one_div]
          exact (div_le_one (pow_pos (tau_pos hK) d)).mpr (one_le_pow₀ htau1)
        have hh := mul_le_mul_of_nonneg_left hq hcrit
        have hC : 1 ≤ fussPowerBoundConstant 1 := one_le_fussPowerBoundConstant 1
        have hnonneg : 0 ≤ fussPowerBoundConstant 1 *
            ((d : ℝ) / ((K : ℝ) + 1) * ((1 : ℝ) + 1) ^ (-(1 : ℝ) / 2)) := by positivity
        have hbase : 1 ≤ (8 * fussPowerBoundConstant 1) *
            (1 + (d : ℝ) / ((K : ℝ) + 1) * ((1 : ℝ) + 1) ^ (-(1 : ℝ) / 2)) := by
          nlinarith only [hC, hnonneg]
        have hout := mul_le_mul_of_nonneg_left hbase hcrit
        rw [mul_assoc, hraw 0]
        norm_num only [Nat.cast_one, one_mul, if_pos rfl, pow_one] at *
        simp only [if_true]
        nlinarith only [hh, hout]
      | succ m =>
        have hq0 := normalizedFussPowerCoefficient_nonneg hK d (m + 1)
        have hindex : (((m + 1 + 1 : ℕ) : ℝ)) ≤ 2 * (((m + 1 : ℕ) : ℝ)) := by
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) m]
        have hi := mul_le_mul_of_nonneg_right hindex hq0
        have hb := mul_le_mul_of_nonneg_left (hbound (m + 1)) (by norm_num : (0 : ℝ) ≤ 2)
        have hw := mul_le_mul_of_nonneg_left (halfWeight_le_four_succ (m + 1))
          (mul_nonneg hconst (by positivity : (0 : ℝ) ≤ (d : ℝ) / ((K : ℝ) + 1)))
        have hfinal : (((m + 1 + 1 : ℕ) : ℝ)) * normalizedFussPowerCoefficient K d (m + 1) ≤
            (8 * fussPowerBoundConstant 1) * ((d : ℝ) / ((K : ℝ) + 1)) *
              ((((m + 1 + 1 : ℕ) : ℝ)) + 1) ^ (-(1 : ℝ) / 2) := by
          nlinarith only [hi, hb, hw]
        have hout := mul_le_mul_of_nonneg_left hfinal hcrit
        rw [mul_assoc, hraw (m + 1)]
        simp only [show m + 1 + 1 ≠ 1 by omega, if_false, zero_add]
        simpa only [mul_assoc, mul_left_comm, mul_comm] using hout

/-- The atom bound for the actual retained-corner factor. -/
theorem marked_sideFactor_coefficient_atom_bound {K : ℕ} (hK : 0 < K)
    (c : Ribbon.CornerFactors.Corner) (n : ℕ) :
    rho K ^ n * coeff n
        (X * derivative ℝ
          (Ribbon.CornerFactors.sideFactor K X (fussCatalanSeriesOver ℝ K) c)) ≤
      (8 * fussPowerBoundConstant 1) *
        Ribbon.CornerFactors.sideFactor K (rho K) (tau K) c *
          ((if n = 1 then (Ribbon.CornerFactors.upperIndicator c : ℝ) else 0) +
            (Ribbon.CornerFactors.exposed K c : ℝ) / ((K : ℝ) + 1) *
              ((n : ℝ) + 1) ^ (-(1 : ℝ) / 2)) := by
  have ht : Ribbon.CornerFactors.upperIndicator c ≤ 1 := by
    cases c with
    | mk i p => cases p <;> simp [Ribbon.CornerFactors.upperIndicator]
  unfold Ribbon.CornerFactors.sideFactor
  rw [coeff_pointed_shifted_fuss]
  have h := marked_corner_coefficient_atom_bound hK ht (Ribbon.CornerFactors.exposed K c) n
  convert h using 1
  ring

end
end GinibreProducts
