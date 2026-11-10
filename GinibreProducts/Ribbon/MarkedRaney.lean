import GinibreProducts.Series.FussCoefficients
import Mathlib.RingTheory.PowerSeries.Derivative

/-! The face coefficient when the mark belongs to one specified corner. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

open PowerSeries

private theorem coeff_euler {R : Type*} [CommSemiring R] (f : PowerSeries R) (m : ℕ) :
    coeff m (X * derivative R f) = (m : R) * coeff m f := by
  cases m with
  | zero => simp
  | succ m => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

/-- Point only the corner with `tm` forced top corners and `dm` tree slots.
The other corners of the face have totals `t` and `d`. -/
theorem coeff_marked_fuss_product {R : Type*} [Field R] [CharZero R]
    (K t d tm dm n : ℕ) (hdm : 0 < dm) :
    coeff n ((X ^ t * fussCatalanSeriesOver R K ^ d) *
      (X * derivative R (X ^ tm * fussCatalanSeriesOver R K ^ dm))) =
      if t + tm ≤ n then
        ((tm : R) + (dm : R) / (d + dm : ℕ) * (n - (t + tm) : ℕ)) *
          coeff (n - (t + tm)) (fussCatalanSeriesOver R K ^ (d + dm))
      else 0 := by
  let f := fussCatalanSeriesOver R K
  have hD : 0 < d + dm := by omega
  have hD' : ((d + dm : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have euler_X : X * derivative R ((X : PowerSeries R) ^ tm) = C (tm : R) * X ^ tm := by
    cases tm with
    | zero => simp
    | succ tm =>
      rw [derivative_pow, derivative_X, mul_one, Nat.add_sub_cancel, pow_succ]
      simp only [map_natCast]
      ring
  have hpower : C ((dm : R) / (d + dm : ℕ)) * ((d + dm : ℕ) : PowerSeries R) =
      ((dm : ℕ) : PowerSeries R) := by
    rw [← map_natCast C, ← map_mul, div_mul_cancel₀ _ hD', map_natCast]
  have hpart : f ^ d * (X * derivative R (f ^ dm)) =
      C ((dm : R) / (d + dm : ℕ)) * (X * derivative R (f ^ (d + dm))) := by
    have hpow : f ^ d * f ^ (dm - 1) = f ^ (d + dm - 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [derivative_pow R f dm, derivative_pow R f (d + dm)]
    calc
      _ = ((dm : ℕ) : PowerSeries R) * (X * ((f ^ d * f ^ (dm - 1)) * derivative R f)) := by ring
      _ = _ := by rw [hpow, ← hpower]; ring
  have hseries :
      (X ^ t * f ^ d) * (X * derivative R (X ^ tm * f ^ dm)) =
        C (tm : R) * (X ^ (t + tm) * f ^ (d + dm)) +
        C ((dm : R) / (d + dm : ℕ)) * (X ^ (t + tm) * (X * derivative R (f ^ (d + dm)))) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, mul_add, pow_add X,
      pow_add f]
    have hx : X * ((X : PowerSeries R) ^ tm * derivative R (f ^ dm)) =
        X ^ tm * (X * derivative R (f ^ dm)) := by ring
    have ht : X * (f ^ dm * derivative R (X ^ tm)) =
        f ^ dm * (X * derivative R (X ^ tm)) := by ring
    rw [hx, ht, euler_X]
    have hs : (X ^ t * f ^ d) * (X ^ tm * (X * derivative R (f ^ dm))) =
        X ^ t * X ^ tm * (f ^ d * (X * derivative R (f ^ dm))) := by ring
    rw [hs, hpart, pow_add f]
    ring
  change coeff n ((X ^ t * f ^ d) * (X * derivative R (X ^ tm * f ^ dm))) = _
  rw [hseries, map_add, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul']
  split_ifs with hn
  · rw [coeff_euler]
    ring
  · simp

/-- The finite Raney factor for one face in the fixed-path reconstruction. -/
theorem coeff_marked_raney {R : Type*} [Field R] [CharZero R]
    (K t d tm dm n : ℕ) (hdm : 0 < dm) :
    coeff n ((X ^ t * fussCatalanSeriesOver R K ^ d) *
      (X * derivative R (X ^ tm * fussCatalanSeriesOver R K ^ dm))) =
      if t + tm ≤ n then
        ((tm : R) + (dm : R) / (d + dm : ℕ) * (n - (t + tm) : ℕ)) *
          (((d + dm : ℕ) : R) * (Nat.choose ((K + 1) * (n - (t + tm)) + (d + dm))
            (n - (t + tm)) : R) / (((K + 1) * (n - (t + tm)) + (d + dm) : ℕ) : R))
      else 0 := by
  rw [coeff_marked_fuss_product K t d tm dm n hdm]
  rw [coeff_fussCatalanSeriesOver_pow_closed _ _ _ _ (by omega)]

end GinibreProducts.Ribbon
