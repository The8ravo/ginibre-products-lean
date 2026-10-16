import GinibreProducts.Series.FussCoefficients

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# Negative powers of the Fuss--Catalan series

The solution `F = 1 + X F^(K+1)` has constant coefficient one and hence is a
unit in `ℚ⟦X⟧`.  We first compute the coefficients of every integer power of
this unit.  The answer is a difference of two generalized binomial
coefficients.  Its recurrence in the exponent is just Pascal's identity; this
avoids invoking a formal Lagrange inversion theorem.
-/

set_option autoImplicit false

namespace GinibreProducts

noncomputable section

open PowerSeries

private theorem fuss_constantCoeff
    (R : Type*) [Semiring R] (K : ℕ) :
    constantCoeff (fussCatalanSeriesOver R K) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp

private def fussUnit (K : ℕ) : (PowerSeries ℚ)ˣ := by
  have hunit : IsUnit (fussCatalanSeriesOver ℚ K) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [fuss_constantCoeff]
    exact isUnit_one
  exact hunit.unit

private theorem coe_fussUnit (K : ℕ) :
    (fussUnit K : PowerSeries ℚ) = fussCatalanSeriesOver ℚ K := by
  simp [fussUnit]

private theorem coe_fussUnit_inv (K : ℕ) :
    (↑((fussUnit K)⁻¹) : PowerSeries ℚ) =
      (fussCatalanSeriesOver ℚ K)⁻¹ := by
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by rw [fuss_constantCoeff]; exact one_ne_zero :
    constantCoeff (fussCatalanSeriesOver ℚ K) ≠ 0)).2
  rw [← coe_fussUnit K]
  exact (fussUnit K).inv_mul

/-- Integer powers are taken in the unit group, so both signs have their
ordinary algebraic meaning. -/
private def fussZPower (K : ℕ) (s : ℤ) : PowerSeries ℚ :=
  ((fussUnit K) ^ s : (PowerSeries ℚ)ˣ)

private theorem fussZPower_zero (K : ℕ) : fussZPower K 0 = 1 := by
  simp [fussZPower]

private theorem fussZPower_neg_natCast (K q : ℕ) :
    fussZPower K (-(q : ℤ)) = (fussCatalanSeriesOver ℚ K)⁻¹ ^ q := by
  simp only [fussZPower, zpow_neg, zpow_natCast, ← inv_pow,
    Units.val_pow_eq_pow_val, coe_fussUnit_inv]

/-- The fixed-point equation after multiplication by an arbitrary integer
power. -/
private theorem fussZPower_recurrence (K : ℕ) (s : ℤ) :
    fussZPower K (s + 1) = fussZPower K s +
      X * fussZPower K (s + ((K + 1 : ℕ) : ℤ)) := by
  let U := fussUnit K
  have hF : (U : PowerSeries ℚ) =
      1 + X * (U : PowerSeries ℚ) ^ (K + 1) := by
    simpa only [U, coe_fussUnit] using fussCatalanSeriesOver_equation ℚ K
  have h₁ : fussZPower K (s + 1) = fussZPower K s * (U : PowerSeries ℚ) := by
    change ((U ^ (s + 1) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
      (U ^ s : (PowerSeries ℚ)ˣ) * (U : PowerSeries ℚ)
    rw [zpow_add, zpow_one, Units.val_mul]
  have hB : fussZPower K (s + ((K + 1 : ℕ) : ℤ)) =
      fussZPower K s * (U : PowerSeries ℚ) ^ (K + 1) := by
    change ((U ^ (s + ((K + 1 : ℕ) : ℤ)) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
      (U ^ s : (PowerSeries ℚ)ˣ) * (U : PowerSeries ℚ) ^ (K + 1)
    rw [zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
  rw [h₁, hB]
  conv_lhs => rw [hF]
  ring

/-- The top argument of the generalized binomial coefficients. -/
private def fussChooseTop (K m : ℕ) (s : ℤ) : ℚ :=
  (((K + 1) * m : ℕ) : ℚ) + (s : ℚ) - 1

/-- A coefficient model with the degree-zero case separated explicitly. -/
private def fussSignedCoefficient (K : ℕ) : ℕ → ℤ → ℚ
  | 0, _ => 1
  | m + 1, s =>
      Ring.choose (fussChooseTop K (m + 1) s) (m + 1) -
        (K : ℚ) * Ring.choose (fussChooseTop K (m + 1) s) m

/-- The adjacent-index identity for generalized binomial coefficients over
`ℚ`.  It remains valid when the upper argument is negative. -/
private theorem mul_choose_succ (a : ℚ) (k : ℕ) :
    ((k + 1 : ℕ) : ℚ) * Ring.choose a (k + 1) =
      (a - (k : ℚ)) * Ring.choose a k := by
  have hk : (k.factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero k
  have hk₁ : (k : ℚ) + 1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero k
  have hd : (descPochhammer ℤ (k + 1)).smeval a =
      (descPochhammer ℤ k).smeval a * (a - (k : ℚ)) := by
    rw [descPochhammer_succ_right, Polynomial.smeval_mul]
    simp [Polynomial.smeval_natCast]
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul]
  simp only [smul_eq_mul]
  rw [hd, Nat.factorial_succ]
  push_cast <;> field_simp [hk, hk₁] <;> ring

private theorem fussSignedCoefficient_zero (K m : ℕ) :
    fussSignedCoefficient K (m + 1) 0 = 0 := by
  let a := fussChooseTop K (m + 1) 0
  have ha : a - (m : ℚ) = (K : ℚ) * ((m + 1 : ℕ) : ℚ) := by
    dsimp [a, fussChooseTop]
    push_cast <;> ring
  have h := mul_choose_succ a m
  rw [ha] at h
  have hm : ((m + 1 : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero m
  have hzero : ((m + 1 : ℕ) : ℚ) *
      (Ring.choose a (m + 1) - (K : ℚ) * Ring.choose a m) = 0 := by
    rw [mul_sub, h]
    ring
  change Ring.choose a (m + 1) - (K : ℚ) * Ring.choose a m = 0
  exact (mul_eq_zero.mp hzero).resolve_left hm

private theorem fussSignedCoefficient_recurrence (K m : ℕ) (s : ℤ) :
    fussSignedCoefficient K (m + 1) (s + 1) =
      fussSignedCoefficient K (m + 1) s +
        fussSignedCoefficient K m (s + ((K + 1 : ℕ) : ℤ)) := by
  cases m with
  | zero =>
    simp only [fussSignedCoefficient]
    dsimp [fussChooseTop]
    simp only [Ring.choose_one_right, Ring.choose_zero_right]
    push_cast <;> ring
  | succ m =>
    let a := fussChooseTop K (m + 2) s
    have hplus : fussChooseTop K (m + 2) (s + 1) = a + 1 := by
      dsimp [a, fussChooseTop]
      push_cast <;> ring
    have hlow : fussChooseTop K (m + 1) (s + ((K + 1 : ℕ) : ℤ)) = a := by
      dsimp [a, fussChooseTop]
      push_cast <;> ring
    simp only [fussSignedCoefficient, hplus, hlow]
    rw [Ring.choose_succ_succ a (m + 1), Ring.choose_succ_succ a m]
    ring

/-- The generalized-binomial formula for every integer power of the
constructed formal series. -/
private theorem coeff_fussZPower (K m : ℕ) (s : ℤ) :
    coeff m (fussZPower K s) = fussSignedCoefficient K m s := by
  induction m generalizing s with
  | zero =>
    induction s using Int.induction_on with
    | zero => simp [fussZPower_zero, fussSignedCoefficient]
    | succ s ih =>
      have h := congrArg (coeff 0) (fussZPower_recurrence K s)
      simp only [map_add, coeff_zero_X_mul, add_zero] at h
      simpa [fussSignedCoefficient] using h.trans ih
    | pred s ih =>
      have h := congrArg (coeff 0)
        (fussZPower_recurrence K (-(s : ℤ) - 1))
      have hs : -(s : ℤ) - 1 + 1 = -(s : ℤ) := by omega
      rw [hs] at h
      simp only [map_add, coeff_zero_X_mul, add_zero] at h
      simpa [fussSignedCoefficient] using h.symm.trans ih
  | succ m ihm =>
    induction s using Int.induction_on with
    | zero =>
      rw [fussZPower_zero]
      simp [fussSignedCoefficient_zero]
    | succ s ih =>
      have h := congrArg (coeff (m + 1)) (fussZPower_recurrence K s)
      simp only [map_add, coeff_succ_X_mul] at h
      rw [ih, ihm] at h
      exact h.trans (fussSignedCoefficient_recurrence K m s).symm
    | pred s ih =>
      have h := congrArg (coeff (m + 1))
        (fussZPower_recurrence K (-(s : ℤ) - 1))
      have hs : -(s : ℤ) - 1 + 1 = -(s : ℤ) := by omega
      rw [hs] at h
      simp only [map_add, coeff_succ_X_mul] at h
      rw [ih, ihm] at h
      have hmodel := fussSignedCoefficient_recurrence K m (-(s : ℤ) - 1)
      rw [hs] at hmodel
      exact add_right_cancel (h.symm.trans hmodel)

/-- The ordinary power-series coefficient needed for a negative Laurent
power of `F_K - 1`.  The shift by `ell` comes from
`F_K - 1 = X * F_K^(K+1)`. -/
theorem coeff_fussCatalanSeriesOver_inv_pow_shift_closed
    (K n ell : ℕ) (hn : 0 < n) (hell : 0 < ell) :
    coeff (n + ell)
        ((fussCatalanSeriesOver ℚ K)⁻¹ ^ ((K + 1) * ell)) =
      -(ell : ℚ) / (n : ℚ) *
        (Nat.choose ((K + 1) * n) (n + ell) : ℚ) := by
  let m := n + ell
  let s : ℤ := -(((K + 1) * ell : ℕ) : ℤ)
  let a : ℚ := (((K + 1) * n : ℕ) : ℚ) - 1
  have hmpos : 0 < m := by dsimp [m]; omega
  have hmtop : fussChooseTop K m s = a := by
    dsimp [fussChooseTop, a, m, s]
    push_cast <;> ring
  have hcoeff := coeff_fussZPower K m s
  rw [fussZPower_neg_natCast] at hcoeff
  have hm : m - 1 + 1 = m := by omega
  rw [← hm] at hcoeff
  simp only [fussSignedCoefficient] at hcoeff
  rw [hm, hmtop] at hcoeff
  have hchoose : ((m : ℚ) * Ring.choose a m) =
      (a - ((m - 1 : ℕ) : ℚ)) * Ring.choose a (m - 1) := by
    simpa only [hm] using mul_choose_succ a (m - 1)
  have htop : a - ((m - 1 : ℕ) : ℚ) =
      (K : ℚ) * (n : ℚ) - (ell : ℚ) := by
    dsimp [a, m]
    rw [Nat.cast_sub (by omega : 1 ≤ n + ell)]
    push_cast <;> ring
  have hpascal : Ring.choose (a + 1) m =
      Ring.choose a (m - 1) + Ring.choose a m := by
    have h := Ring.choose_succ_succ a (m - 1)
    simpa only [hm] using h
  have hsum : (m : ℚ) = (n : ℚ) + (ell : ℚ) := by
    dsimp [m]
    push_cast <;> ring
  have hclosed :
      (n : ℚ) *
        (Ring.choose a m - (K : ℚ) * Ring.choose a (m - 1)) =
      -(ell : ℚ) * Ring.choose (a + 1) m := by
    calc
      _ = (m : ℚ) * Ring.choose a m -
            (ell : ℚ) * Ring.choose a m -
            (K : ℚ) * (n : ℚ) * Ring.choose a (m - 1) := by
              rw [hsum]
              ring
      _ = ((K : ℚ) * (n : ℚ) - (ell : ℚ)) *
            Ring.choose a (m - 1) -
            (ell : ℚ) * Ring.choose a m -
            (K : ℚ) * (n : ℚ) * Ring.choose a (m - 1) := by
              rw [hchoose, htop]
      _ = -(ell : ℚ) * Ring.choose (a + 1) m := by
              rw [hpascal]
              ring
  have hnzero : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have htopnat : a + 1 = (((K + 1) * n : ℕ) : ℚ) := by dsimp [a]; ring
  rw [hcoeff, ← Ring.choose_natCast, ← htopnat]
  calc
    Ring.choose a m - (K : ℚ) * Ring.choose a (m - 1) =
        ((n : ℚ) *
          (Ring.choose a m - (K : ℚ) * Ring.choose a (m - 1))) / (n : ℚ) := by
            field_simp [hnzero]
    _ = (-(ell : ℚ) * Ring.choose (a + 1) m) / (n : ℚ) := by rw [hclosed]
    _ = -(ell : ℚ) / (n : ℚ) * Ring.choose (a + 1) m := by ring

end

end GinibreProducts
