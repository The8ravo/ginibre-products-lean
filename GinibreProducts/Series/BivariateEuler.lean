import GinibreProducts.Series.BivariateChain
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace GinibreProducts

noncomputable section

open PowerSeries

variable {R : Type*} [CommRing R]

private def powerSeriesEuler : PowerSeries R →+ PowerSeries R where
  toFun f := X * derivative R f
  map_zero' := by simp
  map_add' f g := by simp [mul_add]

private theorem powerSeriesEuler_mul (f g : PowerSeries R) :
    powerSeriesEuler (f * g) = powerSeriesEuler f * g + f * powerSeriesEuler g := by
  change X * derivative R (f * g) = (X * derivative R f) * g + f * (X * derivative R g)
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

/-- The Euler derivative in the inner variable, lifted to each outer coefficient. -/
def bivariateEulerV : BivariateSeries R →+ BivariateSeries R where
  toFun f := PowerSeries.mk fun i => powerSeriesEuler (coeff i f)
  map_zero' := by
    apply PowerSeries.ext
    intro i
    simp
  map_add' f g := by
    apply PowerSeries.ext
    intro i
    simp

@[simp] theorem coeff_bivariateEulerV (f : BivariateSeries R) (i : ℕ) :
    coeff i (bivariateEulerV f) = X * derivative R (coeff i f) := by
  change coeff i (PowerSeries.mk fun j => powerSeriesEuler (coeff j f)) = _
  rw [coeff_mk]
  rfl

@[simp] theorem bivariateEulerV_coeff (f : BivariateSeries R) (i j : ℕ) :
    bivariateCoeff i j (bivariateEulerV f) = (j : R) * bivariateCoeff i j f := by
  cases j with
  | zero => simp [bivariateCoeff]
  | succ j =>
      simp only [bivariateCoeff, coeff_bivariateEulerV, coeff_succ_X_mul, coeff_derivative,
        Nat.cast_succ]
      exact mul_comm _ _

@[simp] theorem bivariateEulerV_one : bivariateEulerV (1 : BivariateSeries R) = 0 := by
  apply PowerSeries.ext
  intro i
  by_cases hi : i = 0 <;> simp [coeff_one, hi]

theorem bivariateEulerV_mul (f g : BivariateSeries R) :
    bivariateEulerV (f * g) = bivariateEulerV f * g + f * bivariateEulerV g := by
  apply PowerSeries.ext
  intro i
  rw [map_add, coeff_bivariateEulerV]
  change powerSeriesEuler (coeff i (f * g)) = _
  rw [coeff_mul, coeff_mul, coeff_mul, map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [powerSeriesEuler_mul, coeff_bivariateEulerV, coeff_bivariateEulerV]
  rfl

@[simp] theorem bivariateEulerV_uMap (f : PowerSeries R) :
    bivariateEulerV (bivariateUMap f) = 0 := by
  apply PowerSeries.ext
  intro i
  simp [bivariateUMap, coeff_map]

@[simp] theorem bivariateEulerV_vMap (f : PowerSeries R) :
    bivariateEulerV (bivariateVMap f) = bivariateVMap (X * derivative R f) := by
  apply PowerSeries.ext
  intro i
  by_cases hi : i = 0 <;> simp [bivariateVMap, coeff_C, hi]

/-- The outer derivative commutes with embedding a one-variable series. -/
theorem derivative_bivariateUMap (F : PowerSeries R) :
    derivative (PowerSeries R) (bivariateUMap F) = bivariateUMap (derivative R F) := by
  ext n
  simp [bivariateUMap, coeff_derivative]

variable {ι : Type*}

def matrixEulerV (A : Matrix ι ι (BivariateSeries R)) : Matrix ι ι (BivariateSeries R) :=
  fun i j => bivariateEulerV (A i j)

@[simp] theorem matrixEulerV_apply (A : Matrix ι ι (BivariateSeries R)) (i j : ι) :
    matrixEulerV A i j = bivariateEulerV (A i j) := rfl

variable [Fintype ι]

theorem matrixEulerV_mul (A B : Matrix ι ι (BivariateSeries R)) :
    matrixEulerV (A * B) = matrixEulerV A * B + A * matrixEulerV B := by
  apply Matrix.ext
  intro i j
  simp only [matrixEulerV_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    bivariateEulerV_mul, Finset.sum_add_distrib]

theorem matrixEulerV_trace (A : Matrix ι ι (BivariateSeries R)) :
    bivariateEulerV A.trace = (matrixEulerV A).trace := by
  simp [Matrix.trace]

variable [DecidableEq ι]

omit [Fintype ι] in
@[simp] theorem matrixEulerV_one :
    matrixEulerV (1 : Matrix ι ι (BivariateSeries R)) = 0 := by
  apply Matrix.ext
  intro i j
  by_cases hij : i = j <;> simp [hij]

omit [Fintype ι] in
@[simp] theorem matrixEulerV_one_sub (A : Matrix ι ι (BivariateSeries R)) :
    matrixEulerV (1 - A) = -matrixEulerV A := by
  apply Matrix.ext
  intro i j
  by_cases hij : i = j <;> simp [hij]

/-- Differentiate the resolvent using its two inverse identities. -/
theorem matrixEulerV_inv_one_sub (T : Matrix ι ι (BivariateSeries R))
    (h : IsUnit (1 - T).det) :
    matrixEulerV ((1 - T)⁻¹) = (1 - T)⁻¹ * matrixEulerV T * (1 - T)⁻¹ := by
  have hd := congrArg matrixEulerV (Matrix.mul_nonsing_inv (1 - T) h)
  have hdiff : (1 - T) * matrixEulerV ((1 - T)⁻¹) = matrixEulerV T * (1 - T)⁻¹ := by
    simpa only [matrixEulerV_mul, matrixEulerV_one_sub, matrixEulerV_one, neg_mul,
      ← sub_eq_neg_add, sub_eq_zero] using hd
  rw [mul_assoc, ← hdiff, ← mul_assoc, Matrix.nonsing_inv_mul _ h, one_mul]

end

end GinibreProducts