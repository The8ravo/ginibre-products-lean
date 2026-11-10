import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.LinearAlgebra.Matrix.Trace
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Formal derivatives of matrix traces and determinants

All derivatives here are coefficientwise derivatives of formal power series.
Cyclicity gives the derivative of the trace of a matrix power.
For Jacobi’s formula, apply the first-order determinant expansion over dual numbers.
-/

namespace GinibreProducts

noncomputable section

open PowerSeries
open scoped PowerSeries DualNumber

variable {R : Type*} [CommRing R]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise formal derivative of a matrix of power series. -/
def matrixCoeffDerivative (A : Matrix ι ι (PowerSeries R)) :
    Matrix ι ι (PowerSeries R) :=
  Matrix.of fun i j => d⁄dX R (A i j)
omit [Fintype ι] [DecidableEq ι] in

@[simp] theorem matrixCoeffDerivative_apply
    (A : Matrix ι ι (PowerSeries R)) (i j : ι) :
    matrixCoeffDerivative A i j = d⁄dX R (A i j) := rfl

omit [DecidableEq ι] in
/-- Matrix Leibniz rule for the entrywise formal derivative. -/
private theorem matrixCoeffDerivative_mul
    (A B : Matrix ι ι (PowerSeries R)) :
    matrixCoeffDerivative (A * B) =
      matrixCoeffDerivative A * B + A * matrixCoeffDerivative B := by
  apply Matrix.ext
  intro i j
  simp only [matrixCoeffDerivative_apply, Matrix.mul_apply, Matrix.add_apply,
    map_sum, Derivation.leibniz, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

private theorem trace_derivative_pow_mul
    (A : Matrix ι ι (PowerSeries R)) (n m : ℕ) :
    Matrix.trace (matrixCoeffDerivative (A ^ (n + 1)) * A ^ m) =
      ((n + 1 : ℕ) : PowerSeries R) *
        Matrix.trace (matrixCoeffDerivative A * A ^ (n + m)) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
      have hlast :
          Matrix.trace (A ^ (n + 1) * matrixCoeffDerivative A * A ^ m) =
            Matrix.trace (matrixCoeffDerivative A * A ^ (n + 1 + m)) := by
        rw [Matrix.trace_mul_cycle, ← pow_add, Nat.add_comm m, Matrix.trace_mul_comm]
      rw [pow_succ A (n + 1), matrixCoeffDerivative_mul, add_mul, Matrix.trace_add,
        Matrix.mul_assoc, ← pow_succ' A m, ih, hlast]
      rw [show n + (m + 1) = n + 1 + m by omega]
      push_cast
      ring

/-- The derivative of a matrix power under the trace, by cyclicity. -/
theorem derivative_matrix_trace_pow
    (A : Matrix ι ι (PowerSeries R)) (n : ℕ) (hn : 0 < n) :
    d⁄dX R (Matrix.trace (A ^ n)) =
      (n : PowerSeries R) *
        Matrix.trace (matrixCoeffDerivative A * A ^ (n - 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have htrace : d⁄dX R (Matrix.trace (A ^ (n + 1))) =
      Matrix.trace (matrixCoeffDerivative (A ^ (n + 1))) := by
    simp only [Matrix.trace, Matrix.diag_apply, map_sum, matrixCoeffDerivative_apply]
  rw [htrace]
  simpa only [pow_zero, Matrix.mul_one, Nat.add_zero, Nat.succ_sub_one,
    Nat.add_sub_cancel] using trace_derivative_pow_mul A n 0

/-- Jacobi's formula with an explicit right inverse of the matrix. -/
theorem derivative_det_of_mul_eq_one
    (B C : Matrix ι ι (PowerSeries R))
    (hBC : B * C = 1) :
    d⁄dX R B.det =
      B.det * Matrix.trace (matrixCoeffDerivative B * C) := by
  let lift : PowerSeries R →+* (PowerSeries R)[ε] :=
    { toFun := fun x => ⟨x, d⁄dX R x⟩
      map_zero' := by apply TrivSqZeroExt.ext <;> simp
      map_one' := by apply TrivSqZeroExt.ext <;> simp
      map_add' x y := by apply TrivSqZeroExt.ext <;> simp
      map_mul' := by
        intro x y
        apply TrivSqZeroExt.ext
        · rfl
        · simp [Derivation.leibniz, smul_eq_mul, mul_comm] }
  let inl : PowerSeries R →+* (PowerSeries R)[ε] :=
    TrivSqZeroExt.inlHom (PowerSeries R) (PowerSeries R)
  let M := inl.mapMatrix (C * matrixCoeffDerivative B)
  have hmatrix :
      lift.mapMatrix B =
        inl.mapMatrix B * (1 + (ε : (PowerSeries R)[ε]) • M) := by
    dsimp only [M]
    rw [mul_add, Matrix.mul_one, Matrix.mul_smul, ← map_mul, ← Matrix.mul_assoc,
      hBC, Matrix.one_mul]
    apply Matrix.ext
    intro i j
    apply TrivSqZeroExt.ext <;>
      simp [lift, inl, TrivSqZeroExt.inlHom, RingHom.mapMatrix_apply, Matrix.smul_apply,
        smul_eq_mul]
  have hdet : lift B.det = inl B.det *
      (1 + Matrix.trace M * (ε : (PowerSeries R)[ε])) := by
    rw [lift.map_det, hmatrix, Matrix.det_mul, ← inl.map_det,
      Matrix.det_one_add_smul, DualNumber.eps_pow_two, mul_zero, add_zero]
  have htrace : (Matrix.trace M).fst =
      Matrix.trace (C * matrixCoeffDerivative B) := by
    simp [M, Matrix.trace, Matrix.diag_apply, RingHom.mapMatrix_apply, inl,
      TrivSqZeroExt.inlHom, TrivSqZeroExt.fst_sum]
  have hsnd := congrArg TrivSqZeroExt.snd hdet
  simpa [lift, inl, TrivSqZeroExt.inlHom, DualNumber.snd_mul, htrace,
    Matrix.trace_mul_comm C] using hsnd

/-- A matrix congruent to the identity modulo `X` has determinant with
constant coefficient one. -/
theorem constantCoeff_det_one_sub
    (A : Matrix ι ι (PowerSeries R))
    (hA : ∀ i j, PowerSeries.constantCoeff (A i j) = 0) :
    PowerSeries.constantCoeff (Matrix.det (1 - A)) = 1 := by
  rw [RingHom.map_det, map_sub, map_one]
  have hzero : (PowerSeries.constantCoeff : PowerSeries R →+* R).mapMatrix A = 0 := by
    apply Matrix.ext
    intro i j
    exact hA i j
  rw [hzero, sub_zero, Matrix.det_one]

end

end GinibreProducts
