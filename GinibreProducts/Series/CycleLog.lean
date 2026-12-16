import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# Formal logarithms and matrix powers

The cycle count uses formal logarithm identities and vanishing low-degree
coefficients of powers of a matrix with zero constant term.
-/

namespace GinibreProducts

noncomputable section

open PowerSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : Type*} [Semiring R]

/-- An `r`-fold product of matrix entries with no constant terms has no
coefficient below degree `r`. -/
theorem coeff_matrix_pow_eq_zero_of_lt
    (A : Matrix ι ι (PowerSeries R))
    (hA : ∀ i j, PowerSeries.constantCoeff (A i j) = 0)
    (r n : ℕ) (hn : n < r) (i j : ι) :
    PowerSeries.coeff n ((A ^ r) i j) = 0 := by
  induction r generalizing n i j with
  | zero => omega
  | succ r ih =>
      rw [pow_succ, Matrix.mul_apply]
      simp only [map_sum, PowerSeries.coeff_mul]
      apply Finset.sum_eq_zero
      intro k hk
      apply Finset.sum_eq_zero
      intro pq hpq
      have hpqsum : pq.1 + pq.2 = n := Finset.mem_antidiagonal.mp hpq
      by_cases hp : pq.1 < r
      · rw [ih pq.1 hp i k, zero_mul]
      · have hq : pq.2 = 0 := by omega
        rw [hq, PowerSeries.coeff_zero_eq_constantCoeff_apply, hA k j, mul_zero]


end
end GinibreProducts

namespace GinibreProducts.Series

noncomputable section

open PowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The formal derivative of `log(1+X)` is the inverse geometric series. -/
private theorem derivative_log_mul_one_add_X_general :
    (d⁄dX R (PowerSeries.log R)) * (1 + X : R⟦X⟧) = 1 := by
  rw [PowerSeries.deriv_log]
  ext n
  cases n with
  | zero => simp
  | succ n =>
      simp only [mul_add, mul_one, map_add, coeff_succ_mul_X, coeff_mk]
      simp [pow_succ]

/-- Logarithmic differentiation over an arbitrary rational algebra. -/
theorem derivative_logOf_mul_self_general (f : R⟦X⟧)
    (hf : constantCoeff f = 1) :
    (d⁄dX R (PowerSeries.logOf f)) * f = d⁄dX R f := by
  have hs : PowerSeries.HasSubst (f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hf])
  have hone : (1 + X : R⟦X⟧).subst (f - 1) = f := by
    simp only [PowerSeries.subst_add hs, PowerSeries.subst_X hs,
      ← PowerSeries.coe_substAlgHom hs, map_one]
    ring
  have hsubst : (d⁄dX R (PowerSeries.log R)).subst (f - 1) * f = 1 := by
    have hbase := congrArg (fun p : R⟦X⟧ => p.subst (f - 1))
      (derivative_log_mul_one_add_X_general (R := R))
    rw [PowerSeries.subst_mul hs, hone] at hbase
    simpa only [← PowerSeries.coe_substAlgHom hs, map_one] using hbase
  have hderiv : d⁄dX R (f - 1) = d⁄dX R f := by simp
  rw [PowerSeries.logOf_eq, PowerSeries.derivative_subst R hs, hderiv, mul_right_comm, hsubst, one_mul]

/-- The formal logarithm commutes with a coefficient homomorphism preserving `ℚ`. -/
theorem map_logOf_general {T : Type*} [CommRing T] [Algebra ℚ T]
    (h : R →+* T) (f : R⟦X⟧) (hf : constantCoeff f = 1) :
    (PowerSeries.logOf f).map h = PowerSeries.logOf (f.map h) := by
  have hs : PowerSeries.HasSubst (f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hf])
  calc
    (PowerSeries.logOf f).map h = ((PowerSeries.log R).subst (f - 1)).map h := rfl
    _ = ((PowerSeries.log R).map h).subst ((f - 1).map h) :=
      PowerSeries.map_subst hs (PowerSeries.log R)
    _ = (PowerSeries.log T).subst (f.map h - 1) := by
      rw [PowerSeries.map_log, map_sub, map_one]
    _ = PowerSeries.logOf (f.map h) := rfl



end

end GinibreProducts.Series
