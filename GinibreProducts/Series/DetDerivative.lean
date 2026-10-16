import GinibreProducts.Series.CyclicDerivative
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Formal derivative of a finite determinant

All derivatives here are coefficientwise derivatives of formal power series.
The row formula is valid without invertibility.  The Jacobi formula uses an
explicit right inverse, so its hypotheses remain meaningful over power series.
-/

namespace GinibreProducts

noncomputable section

open PowerSeries
open scoped PowerSeries

variable {R : Type*} [CommRing R]

private theorem derivative_finset_prod {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → PowerSeries R) :
    d⁄dX R (∏ i ∈ s, f i) =
      ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * d⁄dX R (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      have hterm (i : α) (hi : i ∈ s) :
          (∏ j ∈ (insert a s).erase i, f j) =
            f a * ∏ j ∈ s.erase i, f j := by
        have hai : a ≠ i := by
          intro h
          exact ha (h ▸ hi)
        rw [Finset.erase_insert_of_ne hai,
          Finset.prod_insert (fun h => ha (Finset.erase_subset i s h))]
      simp only [Finset.prod_insert ha, (d⁄dX R).leibniz, smul_eq_mul,
        Finset.sum_insert ha, Finset.erase_insert ha]
      rw [ih]
      have hsum :
          (∑ i ∈ s,
            (∏ j ∈ (insert a s).erase i, f j) * d⁄dX R (f i)) =
          f a * (∑ i ∈ s,
            (∏ j ∈ s.erase i, f j) * d⁄dX R (f i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hterm i hi]
        ring
      rw [hsum]
      ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem det_row_leibniz (B : Matrix ι ι (PowerSeries R)) :
    B.det = ∑ σ : Equiv.Perm ι,
      ((Equiv.Perm.sign σ : ℤ) : PowerSeries R) * ∏ i, B i (σ i) := by
  simpa only [Matrix.det_transpose, Matrix.transpose_apply] using
    (Matrix.det_apply' B.transpose)

/-- Formal differentiation of a determinant, one row at a time. -/
theorem derivative_matrix_det_eq_sum_updateRow
    (B : Matrix ι ι (PowerSeries R)) :
    d⁄dX R B.det =
      ∑ i : ι, (B.updateRow i ((matrixCoeffDerivative B) i)).det := by
  classical
  rw [det_row_leibniz]
  simp only [map_sum]
  have hsign (σ : Equiv.Perm ι) :
      d⁄dX R (((Equiv.Perm.sign σ : ℤ) : PowerSeries R)) = 0 :=
    Derivation.map_intCast (d⁄dX R) _
  simp only [(d⁄dX R).leibniz, hsign, zero_mul, mul_zero, add_zero, smul_eq_mul]
  simp_rw [derivative_finset_prod]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [det_row_leibniz]
  apply Finset.sum_congr rfl
  intro σ _
  have hprod :
      (∏ j ∈ (Finset.univ : Finset ι).erase i, B j (σ j)) *
          d⁄dX R (B i (σ i)) =
        ∏ j : ι, (B.updateRow i ((matrixCoeffDerivative B) i)) j (σ j) := by
    conv_rhs =>
      rw [← Finset.insert_erase (Finset.mem_univ i)]
      rw [Finset.prod_insert ((Finset.univ : Finset ι).notMem_erase i)]
    simp only [Matrix.updateRow_self, matrixCoeffDerivative_apply]
    have hsame :
        (∏ j ∈ (Finset.univ : Finset ι).erase i,
          (B.updateRow i ((matrixCoeffDerivative B) i)) j (σ j)) =
        ∏ j ∈ (Finset.univ : Finset ι).erase i, B j (σ j) := by
      apply Finset.prod_congr rfl
      intro j hj
      exact congrFun (Matrix.updateRow_ne (Finset.mem_erase.mp hj).1) (σ j)
    rw [hsame]
    ring
  rw [← hprod]

/-- The row derivative of a determinant is the trace pairing with the adjugate. -/
theorem derivative_matrix_det_eq_trace_adjugate
    (B : Matrix ι ι (PowerSeries R)) :
    d⁄dX R B.det =
      Matrix.trace (matrixCoeffDerivative B * B.adjugate) := by
  rw [derivative_matrix_det_eq_sum_updateRow]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Matrix.cramer_transpose_apply (A := B) (b := (matrixCoeffDerivative B) i) i]
  rw [Matrix.cramer_eq_adjugate_mulVec]
  rw [← Matrix.adjugate_transpose]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- Jacobi's formula with an explicit right inverse of the matrix. -/
theorem derivative_det_of_mul_eq_one
    (B C : Matrix ι ι (PowerSeries R))
    (hBC : B * C = 1) :
    d⁄dX R B.det =
      B.det * Matrix.trace (matrixCoeffDerivative B * C) := by
  have hadj : B.adjugate = B.det • C := by
    calc
      B.adjugate = B.adjugate * (B * C) := by rw [hBC, Matrix.mul_one]
      _ = (B.adjugate * B) * C := by rw [Matrix.mul_assoc]
      _ = B.det • C := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [derivative_matrix_det_eq_trace_adjugate, hadj,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- A matrix congruent to the identity modulo `X` has determinant with
constant coefficient one. -/
theorem constantCoeff_det_one_sub
    (A : Matrix ι ι (PowerSeries R))
    (hA : ∀ i j, PowerSeries.constantCoeff (A i j) = 0) :
    PowerSeries.constantCoeff (Matrix.det (1 - A)) = 1 := by
  have hmap :
      (PowerSeries.constantCoeff : PowerSeries R →+* R).mapMatrix (1 - A) =
        (1 : Matrix ι ι R) := by
    have hAzero :
        (PowerSeries.constantCoeff : PowerSeries R →+* R).mapMatrix A =
          (0 : Matrix ι ι R) := by
      ext i j
      simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply]
        using hA i j
    rw [map_sub, map_one, hAzero, sub_zero]
  calc
    PowerSeries.constantCoeff (Matrix.det (1 - A)) =
        Matrix.det ((PowerSeries.constantCoeff : PowerSeries R →+* R).mapMatrix
          (1 - A)) :=
      (PowerSeries.constantCoeff : PowerSeries R →+* R).map_det (1 - A)
    _ = 1 := by rw [hmap, Matrix.det_one]

/-- The determinant of a matrix congruent to the identity modulo `X` is a unit. -/
theorem isUnit_det_one_sub
    (A : Matrix ι ι (PowerSeries R))
    (hA : ∀ i j, PowerSeries.constantCoeff (A i j) = 0) :
    IsUnit (Matrix.det (1 - A)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_det_one_sub A hA]
  exact isUnit_one

end

end GinibreProducts
