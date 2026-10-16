import GinibreProducts.Series.FussCatalan
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Closed Fuss--Catalan coefficients

The coefficients of powers of the already constructed formal series are
computed by a two-index induction.  The fixed-point equation supplies the
coefficient recurrence, and Pascal's identity supplies the matching binomial
recurrence.  No coefficient formula is assumed in defining the series.
-/

set_option autoImplicit false

namespace GinibreProducts
noncomputable section
open PowerSeries

/-- The fixed-point equation yields a recurrence which lowers the coefficient
index, or lowers the exponent at the same coefficient index. -/
lemma coeff_fussCatalanSeries_pow_recurrence (K m ν : ℕ) :
    coeff (m + 1) (fussCatalanSeries K ^ (ν + 1)) =
      coeff (m + 1) (fussCatalanSeries K ^ ν) +
        coeff m (fussCatalanSeries K ^ (ν + (K + 1))) := by
  have hseries : fussCatalanSeries K ^ (ν + 1) =
      fussCatalanSeries K ^ ν + X * fussCatalanSeries K ^ (ν + (K + 1)) := by
    calc
      _ = fussCatalanSeries K ^ ν * fussCatalanSeries K := pow_succ _ _
      _ = fussCatalanSeries K ^ ν *
          (1 + X * fussCatalanSeries K ^ (K + 1)) :=
        congrArg (fun f => fussCatalanSeries K ^ ν * f) (fussCatalanSeries_equation K)
      _ = fussCatalanSeries K ^ ν +
          X * (fussCatalanSeries K ^ ν * fussCatalanSeries K ^ (K + 1)) := by ring
      _ = _ := by rw [pow_add (fussCatalanSeries K) ν (K + 1)]
  rw [hseries, map_add, coeff_succ_X_mul]

/-- Denominator-free closed formula for every power of the natural-coefficient
Fuss--Catalan series.  It also holds for exponent zero and for `K=0`. -/
theorem coeff_fussCatalanSeries_pow_weighted (K m ν : ℕ) :
    ((K + 1) * m + ν) * coeff m (fussCatalanSeries K ^ ν) =
      ν * Nat.choose ((K + 1) * m + ν) m := by
  induction m generalizing ν with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ m ihm =>
    induction ν with
    | zero => simp [coeff_one]
    | succ ν ihν =>
      let A := (K + 1) * (m + 1) + ν
      have hA : 0 < A := by dsimp [A]; positivity
      have hindex : (K + 1) * m + (ν + (K + 1)) = A := by dsimp [A]; ring
      have hlo : A * coeff m (fussCatalanSeries K ^ (ν + (K + 1))) =
          (ν + (K + 1)) * Nat.choose A m := by
        simpa only [hindex] using ihm (ν + (K + 1))
      have hsame : A * coeff (m + 1) (fussCatalanSeries K ^ ν) =
          ν * Nat.choose A (m + 1) := ihν
      have hbin : (A + 1) * Nat.choose A m =
          (m + 1) * (Nat.choose A (m + 1) + Nat.choose A m) := by
        rw [Nat.add_one_mul_choose_eq, Nat.choose_succ_succ']
        ring
      change (A + 1) * coeff (m + 1) (fussCatalanSeries K ^ (ν + 1)) =
        (ν + 1) * Nat.choose (A + 1) (m + 1)
      rw [Nat.choose_succ_succ']
      apply Nat.eq_of_mul_eq_mul_left hA
      calc
        A * ((A + 1) * coeff (m + 1) (fussCatalanSeries K ^ (ν + 1))) =
            (A + 1) * (A * coeff (m + 1) (fussCatalanSeries K ^ (ν + 1))) := by ring
        _ = (A + 1) *
            (ν * Nat.choose A (m + 1) + (ν + (K + 1)) * Nat.choose A m) := by
          rw [coeff_fussCatalanSeries_pow_recurrence, mul_add, hsame, hlo]
        _ = ν * (A + 1) * (Nat.choose A (m + 1) + Nat.choose A m) +
            (K + 1) * ((A + 1) * Nat.choose A m) := by ring
        _ = ν * (A + 1) * (Nat.choose A (m + 1) + Nat.choose A m) +
            (K + 1) * ((m + 1) * (Nat.choose A (m + 1) + Nat.choose A m)) := by rw [hbin]
        _ = A * ((ν + 1) * (Nat.choose A m + Nat.choose A (m + 1))) := by
          dsimp [A]
          ring

/-- The usual denominator-free Fuss--Catalan identity for the series itself. -/
theorem fussCatalanCoefficient_weighted (K m : ℕ) :
    (K * m + 1) * fussCatalanCoefficient K m = Nat.choose ((K + 1) * m) m := by
  have h := coeff_fussCatalanSeries_pow_weighted K m 1
  simp only [pow_one, coeff_fussCatalanSeries, one_mul] at h
  have hsub : (K + 1) * m + 1 - m = K * m + 1 := by
    calc
      _ = ((K * m + 1) + m) - m := by congr 1; ring
      _ = _ := Nat.add_sub_cancel _ _
  have hchoose := Nat.choose_mul_succ_eq ((K + 1) * m) m
  rw [hsub] at hchoose
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (K + 1) * m + 1)
  calc
    ((K + 1) * m + 1) * ((K * m + 1) * fussCatalanCoefficient K m) =
        (((K + 1) * m + 1) * fussCatalanCoefficient K m) * (K * m + 1) := by ring
    _ = Nat.choose ((K + 1) * m + 1) m * (K * m + 1) := by rw [h]
    _ = Nat.choose ((K + 1) * m) m * ((K + 1) * m + 1) := hchoose.symm
    _ = _ := by ring

/-- The conventional Fuss--Catalan binomial formula, with exact natural division. -/
theorem fussCatalanCoefficient_closed (K m : ℕ) :
    fussCatalanCoefficient K m = Nat.choose ((K + 1) * m) m / (K * m + 1) :=
  Nat.eq_div_of_mul_eq_right (by positivity : K * m + 1 ≠ 0)
    (fussCatalanCoefficient_weighted K m)

/-- Scalar extension preserves coefficients of every power. -/
lemma coeff_fussCatalanSeriesOver_pow (R : Type*) [Semiring R] (K m ν : ℕ) :
    coeff m (fussCatalanSeriesOver R K ^ ν) =
      ((coeff m (fussCatalanSeries K ^ ν) : ℕ) : R) := by
  unfold fussCatalanSeriesOver
  rw [← map_pow, coeff_map]
  rfl

/-- The power coefficient identity over any semiring, including `ℚ` and `ℝ`. -/
theorem coeff_fussCatalanSeriesOver_pow_weighted (R : Type*) [Semiring R] (K m ν : ℕ) :
    (((K + 1) * m + ν : ℕ) : R) * coeff m (fussCatalanSeriesOver R K ^ ν) =
      (ν : R) * (Nat.choose ((K + 1) * m + ν) m : R) := by
  rw [coeff_fussCatalanSeriesOver_pow]
  simpa only [Nat.cast_mul] using
    congrArg (fun n : ℕ => (n : R)) (coeff_fussCatalanSeries_pow_weighted K m ν)

/-- Closed formula for positive powers over a characteristic-zero field. -/
theorem coeff_fussCatalanSeriesOver_pow_closed (R : Type*) [Field R] [CharZero R]
    (K m ν : ℕ) (hν : 0 < ν) :
    coeff m (fussCatalanSeriesOver R K ^ ν) =
      (ν : R) * (Nat.choose ((K + 1) * m + ν) m : R) /
        (((K + 1) * m + ν : ℕ) : R) := by
  have hdpos : 0 < (K + 1) * m + ν :=
    lt_of_lt_of_le hν (Nat.le_add_left _ _)
  have hd : (((K + 1) * m + ν : ℕ) : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdpos)
  apply (eq_div_iff hd).mpr
  simpa only [mul_comm] using coeff_fussCatalanSeriesOver_pow_weighted R K m ν

end
end GinibreProducts

