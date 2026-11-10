import GinibreProducts.Series.DetDerivative
import GinibreProducts.Series.LogAlgebraGeneral
import GinibreProducts.Series.ChainMatrix
import GinibreProducts.Series.GenericCycleLog
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

/-!
# The finite matrix trace logarithm

For a formal matrix whose entries have zero constant coefficient, the
coefficientwise finite cyclic trace sum is the negative formal logarithm of
`det (1 - A)`.  This file keeps the finite cutoff explicit, so no analytic
matrix logarithm or infinite sum is required.
-/

namespace GinibreProducts

noncomputable section

open PowerSeries
open scoped PowerSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R : Type*} [CommRing R] [Algebra ℚ R]
omit [Algebra ℚ R] in

private theorem sum_Icc_one_succ_sub_one_eq_range
    (f : ℕ → R) (n : ℕ) :
    (∑ r ∈ Finset.Icc 1 (n + 1), f (r - 1)) =
      ∑ k ∈ Finset.range (n + 1), f k := by
  apply Finset.sum_bij (fun r _ => r - 1)
  · intro r hr
    simp only [Finset.mem_range]
    have h := Finset.mem_Icc.mp hr
    omega
  · intro r hr r' hr' heq
    have h := Finset.mem_Icc.mp hr
    have h' := Finset.mem_Icc.mp hr'
    omega
  · intro k hk
    refine ⟨k + 1, ?_, ?_⟩
    · apply Finset.mem_Icc.mpr
      have := Finset.mem_range.mp hk
      omega
    · omega
  · intro r hr
    rfl
omit [Algebra ℚ R] in

private def matrixGeometricSeries (A : Matrix ι ι (PowerSeries R)) :
    Matrix ι ι (PowerSeries R) :=
  matrixPowerSeriesEquiv (coefficientwiseGeometric (matrixPowerSeriesEquiv.symm A))

omit [Algebra ℚ R] in

private theorem constantCoeff_matrixPowerSeriesEquiv_symm
    (A : Matrix ι ι (PowerSeries R))
    (hA : ∀ i j, constantCoeff (A i j) = 0) :
    constantCoeff (matrixPowerSeriesEquiv.symm A) = 0 := by
  ext i j
  change coeff 0 (A i j) = 0
  simpa only [coeff_zero_eq_constantCoeff_apply] using hA i j

omit [Algebra ℚ R] in

private theorem one_sub_mul_matrixGeometricSeries
    (A : Matrix ι ι (PowerSeries R))
    (hA : ∀ i j, constantCoeff (A i j) = 0) :
    (1 - A) * matrixGeometricSeries A = 1 := by
  simpa only [matrixGeometricSeries, map_mul, map_sub, map_one, RingEquiv.apply_symm_apply]
    using congrArg (matrixPowerSeriesEquiv (A := R) (ι := ι))
      (mul_coefficientwiseGeometric _ (constantCoeff_matrixPowerSeriesEquiv_symm A hA))

omit [Algebra ℚ R] in

private theorem coeff_trace_mul_matrixGeometricSeries
    (A C : Matrix ι ι (PowerSeries R))
    (hA : ∀ i j, constantCoeff (A i j) = 0) (n : ℕ) :
    coeff n (Matrix.trace (C * matrixGeometricSeries A)) =
      ∑ k ∈ Finset.range (n + 1), coeff n (Matrix.trace (C * A ^ k)) := by
  let e := matrixPowerSeriesEquiv (A := R) (ι := ι)
  let B := e.symm A
  let D := e.symm C
  let G := coefficientwiseGeometric B
  have hB : constantCoeff B = 0 := constantCoeff_matrixPowerSeriesEquiv_symm A hA
  have hG : G * (1 - B) = 1 := coefficientwiseGeometric_mul B hB
  have horder : (n : ℕ∞) < (B ^ (n + 1)).order :=
    lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n)
      (le_order_pow_of_constantCoeff_eq_zero (n + 1) hB)
  have hfinite : G * (1 - B ^ (n + 1)) = ∑ k ∈ Finset.range (n + 1), B ^ k := by
    rw [← mul_neg_geom_sum, ← mul_assoc, hG, one_mul]
  have hcoeff : coeff n (D * G) =
      coeff n (D * ∑ k ∈ Finset.range (n + 1), B ^ k) := by
    rw [← hfinite, ← mul_assoc, coeff_mul_one_sub_of_lt_order n horder]
  have htrace (P : PowerSeries (Matrix ι ι R)) :
      Matrix.trace (coeff n P) = coeff n (Matrix.trace (e P)) := by
    simp only [Matrix.trace, Matrix.diag_apply, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (coeff n P) i i = coeff n (PowerSeries.mk fun q => (coeff q P) i i)
    simp
  have h := congrArg Matrix.trace hcoeff
  simp only [htrace, map_mul, map_sum, map_pow, B, D, RingEquiv.apply_symm_apply] at h
  rw [Finset.mul_sum, Matrix.trace_sum, map_sum] at h
  exact h


/-- The derivative of the finite cyclic trace construction is the trace of
`A'` times the formal matrix geometric inverse. -/
private theorem algebraMap_one_div_natCast_mul
    (r : ℕ) (hr : 0 < r) :
    algebraMap ℚ R (1 / (r : ℚ)) * (r : R) = 1 := by
  have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  have hrat : (1 / (r : ℚ)) * (r : ℚ) = 1 := by field_simp [hr0]
  have h := congrArg (algebraMap ℚ R) hrat
  simpa only [map_mul, map_one, map_natCast] using h

theorem derivative_genericCycleTraceLog_eq_trace_geometric
    (A : Matrix ι ι (PowerSeries R))
    (hA : ∀ i j, PowerSeries.constantCoeff (A i j) = 0) :
    d⁄dX R (genericCycleTraceLog A) =
      Matrix.trace (matrixCoeffDerivative A * matrixGeometricSeries A) := by
  apply PowerSeries.ext
  intro n
  calc
    PowerSeries.coeff n (d⁄dX R (genericCycleTraceLog A)) =
        ∑ r ∈ Finset.Icc 1 (n + 1),
          algebraMap ℚ R (1 / (r : ℚ)) *
            PowerSeries.coeff n (d⁄dX R (Matrix.trace (A ^ r))) := by
      rw [PowerSeries.coeff_derivative, coeff_genericCycleTraceLog,
        genericCycleTraceLogCoefficient]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r hr
      rw [PowerSeries.coeff_derivative]
      ring
    _ = ∑ r ∈ Finset.Icc 1 (n + 1),
          PowerSeries.coeff n
            (Matrix.trace (matrixCoeffDerivative A * A ^ (r - 1))) := by
      apply Finset.sum_congr rfl
      intro r hr
      have hr : 0 < r := by
        have := Finset.mem_Icc.mp hr
        omega
      rw [derivative_matrix_trace_pow A r hr]
      have hcast : (r : PowerSeries R) = PowerSeries.C (r : R) := by simp
      rw [hcast, PowerSeries.coeff_C_mul]
      calc
        algebraMap ℚ R (1 / (r : ℚ)) *
            ((r : R) * PowerSeries.coeff n
              (Matrix.trace (matrixCoeffDerivative A * A ^ (r - 1)))) =
            (algebraMap ℚ R (1 / (r : ℚ)) * (r : R)) *
              PowerSeries.coeff n
                (Matrix.trace (matrixCoeffDerivative A * A ^ (r - 1))) := by ring
        _ = _ := by rw [algebraMap_one_div_natCast_mul (R := R) r hr, one_mul]
    _ = ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff n
            (Matrix.trace (matrixCoeffDerivative A * A ^ k)) := by
      exact sum_Icc_one_succ_sub_one_eq_range (R := R)
        (fun k : ℕ => PowerSeries.coeff n
          (Matrix.trace (matrixCoeffDerivative A * A ^ k))) n
    _ = PowerSeries.coeff n
          (Matrix.trace (matrixCoeffDerivative A * matrixGeometricSeries A)) := by
      exact (coeff_trace_mul_matrixGeometricSeries A (matrixCoeffDerivative A) hA n).symm

/-- Formal matrix trace–log identity.  The hypothesis is exactly the
coefficientwise condition that makes the finite cyclic series meaningful. -/
theorem genericCycleTraceLog_eq_neg_logOf_det_one_sub
    (A : Matrix ι ι (PowerSeries R))
    (hA : ∀ i j, PowerSeries.constantCoeff (A i j) = 0) :
    genericCycleTraceLog A = -PowerSeries.logOf (Matrix.det (1 - A)) := by
  let B : Matrix ι ι (PowerSeries R) := 1 - A
  let G : Matrix ι ι (PowerSeries R) := matrixGeometricSeries A
  let q : PowerSeries R := Matrix.det B
  let T : PowerSeries R := Matrix.trace (matrixCoeffDerivative A * G)
  have hBG : B * G = 1 := one_sub_mul_matrixGeometricSeries A hA
  have hq1 : PowerSeries.constantCoeff q = 1 :=
    constantCoeff_det_one_sub A hA
  have hqunit : IsUnit q :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hq1]; exact isUnit_one)
  have hDB : matrixCoeffDerivative B = -matrixCoeffDerivative A := by
    ext i j
    by_cases hij : i = j <;>
      simp [B, matrixCoeffDerivative, Matrix.sub_apply, Matrix.one_apply, hij]
  have hdet : d⁄dX R q = -q * T := by
    have h := derivative_det_of_mul_eq_one B G hBG
    rw [hDB, neg_mul, Matrix.trace_neg] at h
    change d⁄dX R q = q * (-T) at h
    calc
      d⁄dX R q = q * (-T) := h
      _ = -q * T := by ring
  have hlog := Series.derivative_logOf_mul_self_general q hq1
  have hcyc : d⁄dX R (genericCycleTraceLog A) = T :=
    derivative_genericCycleTraceLog_eq_trace_geometric A hA
  have hzero : q *
      ((d⁄dX R (genericCycleTraceLog A)) +
        (d⁄dX R (PowerSeries.logOf q))) = 0 := by
    calc
      q * ((d⁄dX R (genericCycleTraceLog A)) +
          (d⁄dX R (PowerSeries.logOf q))) =
          q * T + (d⁄dX R (PowerSeries.logOf q)) * q := by
        rw [hcyc]
        ring
      _ = q * T + d⁄dX R q := by rw [hlog]
      _ = 0 := by rw [hdet]; ring
  have hsum :
      (d⁄dX R (genericCycleTraceLog A)) +
        (d⁄dX R (PowerSeries.logOf q)) = 0 :=
    hqunit.mul_right_eq_zero.mp hzero
  letI : IsAddTorsionFree R := IsAddTorsionFree.of_module_rat R
  apply PowerSeries.derivative.ext
  · calc
      d⁄dX R (genericCycleTraceLog A) =
          (d⁄dX R (genericCycleTraceLog A)) +
            (d⁄dX R (PowerSeries.logOf q)) -
              (d⁄dX R (PowerSeries.logOf q)) := by ring
      _ = -(d⁄dX R (PowerSeries.logOf q)) := by rw [hsum]; ring
      _ = d⁄dX R (-PowerSeries.logOf q) := by simp
  · change PowerSeries.constantCoeff (genericCycleTraceLog A) =
      PowerSeries.constantCoeff (-PowerSeries.logOf q)
    rw [constantCoeff_genericCycleTraceLog, map_neg,
      PowerSeries.constantCoeff_logOf hq1, neg_zero]

/-- The original rational cyclic series is the negative logarithm of the
formal determinant. -/
theorem cycleTraceLog_eq_neg_logOf_det_one_sub
    (A : Matrix ι ι (PowerSeries ℚ))
    (hA : ∀ i j, PowerSeries.constantCoeff (A i j) = 0) :
    cycleTraceLog A = -PowerSeries.logOf (Matrix.det (1 - A)) := by
  rw [← genericCycleTraceLog_eq_cycleTraceLog A]
  exact genericCycleTraceLog_eq_neg_logOf_det_one_sub A hA

/-- The marked one-face cycle is obtained by multiplying the determinant
logarithm coefficient by the exact mark factor `n/2`. -/
theorem oneFaceCycleFromTrace_eq_neg_logOf_det_one_sub
    (A : Matrix ι ι (PowerSeries ℚ))
    (hA : ∀ i j, PowerSeries.constantCoeff (A i j) = 0)
    (n : ℕ) :
    oneFaceCycleFromTrace A n =
      (n : ℚ) / 2 *
        PowerSeries.coeff n
          (-PowerSeries.logOf (Matrix.det (1 - A))) := by
  rw [oneFaceCycleFromTrace, ← coeff_cycleTraceLog,
    cycleTraceLog_eq_neg_logOf_det_one_sub A hA]

/-- The same determinant identity holds coefficientwise for the two
independent face variables.  The first coefficient is in the outer variable,
the second in its power-series coefficient ring. -/
theorem twoVariableCycleTraceLogCoefficient_eq_neg_logOf_det_one_sub
    (A : Matrix ι ι IteratedCycleSeries)
    (hA : ∀ i j, PowerSeries.constantCoeff (A i j) = 0)
    (n₁ n₂ : ℕ) :
    twoVariableCycleTraceLogCoefficient A n₁ n₂ =
      PowerSeries.coeff n₂
        (PowerSeries.coeff n₁
          (-PowerSeries.logOf (Matrix.det (1 - A)))) := by
  rw [← coeff_coeff_genericCycleTraceLog_eq_twoVariable A n₁ n₂,
    genericCycleTraceLog_eq_neg_logOf_det_one_sub A hA]

/-- The marked two-face cycle carries the manuscript's `2n₁n₂` factor. -/
theorem twoFaceCycleFromTrace_eq_neg_logOf_det_one_sub
    (A : Matrix ι ι IteratedCycleSeries)
    (hA : ∀ i j, PowerSeries.constantCoeff (A i j) = 0)
    (n₁ n₂ : ℕ) :
    twoFaceCycleFromTrace A n₁ n₂ =
      2 * (n₁ : ℚ) * (n₂ : ℚ) *
        PowerSeries.coeff n₂
          (PowerSeries.coeff n₁
            (-PowerSeries.logOf (Matrix.det (1 - A)))) := by
  rw [twoFaceCycleFromTrace,
    twoVariableCycleTraceLogCoefficient_eq_neg_logOf_det_one_sub A hA]

end

end GinibreProducts
