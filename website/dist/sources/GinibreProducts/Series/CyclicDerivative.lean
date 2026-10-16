import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.LinearAlgebra.Matrix.Trace
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Formal derivative of a matrix trace

The entries of the matrix are formal power series over a commutative ring.  Differentiating
entrywise obeys the matrix product rule.  Cyclicity of the trace then turns the
noncommutative Leibniz sum for a matrix power into a single term.
-/

namespace GinibreProducts

noncomputable section

open PowerSeries
open scoped PowerSeries

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Entrywise formal derivative of a matrix of power series. -/
def matrixCoeffDerivative (A : Matrix ι ι (PowerSeries R)) :
    Matrix ι ι (PowerSeries R) :=
  Matrix.of fun i j => d⁄dX R (A i j)
omit [Fintype ι] [DecidableEq ι] in

@[simp] theorem matrixCoeffDerivative_apply
    (A : Matrix ι ι (PowerSeries R)) (i j : ι) :
    matrixCoeffDerivative A i j = d⁄dX R (A i j) := rfl
omit [Fintype ι] [DecidableEq ι] in

@[simp] theorem matrixCoeffDerivative_zero :
    matrixCoeffDerivative (0 : Matrix ι ι (PowerSeries R)) = 0 := by
  ext i j
  simp [matrixCoeffDerivative]
omit [Fintype ι] in

@[simp] theorem matrixCoeffDerivative_one :
    matrixCoeffDerivative (1 : Matrix ι ι (PowerSeries R)) = 0 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [matrixCoeffDerivative, Matrix.one_apply]
  · simp [matrixCoeffDerivative, Matrix.one_apply, h]
omit [Fintype ι] [DecidableEq ι] in

theorem matrixCoeffDerivative_add
    (A B : Matrix ι ι (PowerSeries R)) :
    matrixCoeffDerivative (A + B) =
      matrixCoeffDerivative A + matrixCoeffDerivative B := by
  ext i j
  simp [matrixCoeffDerivative, map_add]

omit [DecidableEq ι] in
/-- Matrix Leibniz rule for the entrywise formal derivative. -/
theorem matrixCoeffDerivative_mul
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

/-- The noncommutative Leibniz sum for a matrix power. -/
theorem matrixCoeffDerivative_pow_sum
    (A : Matrix ι ι (PowerSeries R)) (n : ℕ) :
    matrixCoeffDerivative (A ^ n) =
      ∑ i ∈ Finset.range n,
        A ^ (n - 1 - i) * matrixCoeffDerivative A * A ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', matrixCoeffDerivative_mul, ih]
      simp only [Nat.succ_sub_one, Finset.sum_range_succ]
      have hsum :
          A * (∑ i ∈ Finset.range n,
            A ^ (n - 1 - i) * matrixCoeffDerivative A * A ^ i) =
          ∑ i ∈ Finset.range n,
            A ^ (n - i) * matrixCoeffDerivative A * A ^ i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : i < n := Finset.mem_range.mp hi
        have hexp : n - 1 - i + 1 = n - i := by omega
        calc
          A * (A ^ (n - 1 - i) * matrixCoeffDerivative A * A ^ i) =
              (A * A ^ (n - 1 - i)) * matrixCoeffDerivative A * A ^ i := by
                simp only [Matrix.mul_assoc]
          _ = A ^ (n - i) * matrixCoeffDerivative A * A ^ i := by
                rw [← pow_succ', hexp]
      rw [hsum]
      simp only [Nat.sub_self, pow_zero, Matrix.one_mul]
      abel

omit [DecidableEq ι] in
/-- Formal differentiation commutes with a finite matrix trace. -/
theorem derivative_matrix_trace
    (A : Matrix ι ι (PowerSeries R)) :
    d⁄dX R (Matrix.trace A) = Matrix.trace (matrixCoeffDerivative A) := by
  simp only [Matrix.trace, Matrix.diag_apply, map_sum, matrixCoeffDerivative_apply]

/-- Each term of the trace Leibniz sum is the same by cyclicity. -/
theorem trace_power_leibniz_term
    (A : Matrix ι ι (PowerSeries R)) (n i : ℕ) (hi : i < n) :
    Matrix.trace (A ^ (n - 1 - i) * matrixCoeffDerivative A * A ^ i) =
      Matrix.trace (matrixCoeffDerivative A * A ^ (n - 1)) := by
  have hexp : i + (n - 1 - i) = n - 1 := by omega
  calc
    Matrix.trace (A ^ (n - 1 - i) * matrixCoeffDerivative A * A ^ i) =
      Matrix.trace (A ^ (n - 1 - i) * (matrixCoeffDerivative A * A ^ i)) := by
        rw [Matrix.mul_assoc]
    _ = Matrix.trace ((matrixCoeffDerivative A * A ^ i) * A ^ (n - 1 - i)) :=
      Matrix.trace_mul_comm (A ^ (n - 1 - i))
        (matrixCoeffDerivative A * A ^ i)
    _ = Matrix.trace (matrixCoeffDerivative A * A ^ (n - 1)) := by
      rw [Matrix.mul_assoc, ← pow_add, hexp]

/-- Derivative of the trace of a matrix power, with the cyclic factor `n`. -/
theorem derivative_matrix_trace_pow
    (A : Matrix ι ι (PowerSeries R)) (n : ℕ) (_hn : 0 < n) :
    d⁄dX R (Matrix.trace (A ^ n)) =
      (n : PowerSeries R) *
        Matrix.trace (matrixCoeffDerivative A * A ^ (n - 1)) := by
  rw [derivative_matrix_trace, matrixCoeffDerivative_pow_sum, Matrix.trace_sum]
  have hconst :
      (∑ i ∈ Finset.range n,
        Matrix.trace (A ^ (n - 1 - i) * matrixCoeffDerivative A * A ^ i)) =
      ∑ i ∈ Finset.range n,
        Matrix.trace (matrixCoeffDerivative A * A ^ (n - 1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact trace_power_leibniz_term A n i (Finset.mem_range.mp hi)
  rw [hconst]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end

end GinibreProducts
