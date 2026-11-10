import GinibreProducts.Series.CycleLog
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

namespace GinibreProducts

open PowerSeries
open scoped Matrix PowerSeries DualNumber
noncomputable section

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

def matrixCoeffDerivative (A : Matrix ι ι (PowerSeries R)) :
    Matrix ι ι (PowerSeries R) :=
  Matrix.of fun i j => d⁄dX R (A i j)

omit [Fintype ι] [DecidableEq ι] in

@[simp] theorem matrixCoeffDerivative_apply
    (A : Matrix ι ι (PowerSeries R)) (i j : ι) :
    matrixCoeffDerivative A i j = d⁄dX R (A i j) := rfl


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


variable [Algebra ℚ R]

/-- Logarithmic differentiation of a transfer resolvent. The determinant's
constant coefficient suffices; the transfer entries may have constant terms. -/
theorem derivative_neg_log_det_one_sub (T : Matrix ι ι (PowerSeries R))
    (h₀ : PowerSeries.constantCoeff (1 - T).det = 1) :
    derivative R (-PowerSeries.logOf (1 - T).det) =
      Matrix.trace ((1 - T)⁻¹ * matrixCoeffDerivative T) := by
  let B : Matrix ι ι (PowerSeries R) := 1 - T
  have hunit : IsUnit B.det := PowerSeries.isUnit_iff_constantCoeff.mpr (h₀ ▸ isUnit_one)
  have hB : matrixCoeffDerivative B = -matrixCoeffDerivative T := by
    ext i j
    by_cases hij : i = j <;>
      simp [B, matrixCoeffDerivative, Matrix.sub_apply, Matrix.one_apply, hij]
  have hjac := derivative_det_of_mul_eq_one B B⁻¹ (Matrix.mul_nonsing_inv B hunit)
  rw [hB, Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm] at hjac
  change derivative R (-PowerSeries.logOf B.det) =
    Matrix.trace (B⁻¹ * matrixCoeffDerivative T)
  apply hunit.mul_right_cancel
  rw [map_neg, neg_mul, Series.derivative_logOf_mul_self_general B.det h₀, hjac]
  ring

theorem euler_neg_log_det_one_sub (T : Matrix ι ι (PowerSeries R))
    (h₀ : PowerSeries.constantCoeff (1 - T).det = 1) :
    X * derivative R (-PowerSeries.logOf (1 - T).det) =
      Matrix.trace ((1 - T)⁻¹ * ((X : PowerSeries R) • matrixCoeffDerivative T)) := by
  rw [derivative_neg_log_det_one_sub T h₀, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

end

end GinibreProducts
