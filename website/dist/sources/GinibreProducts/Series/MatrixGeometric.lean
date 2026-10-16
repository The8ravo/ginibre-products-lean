import GinibreProducts.Series.ChainMatrix
import GinibreProducts.Series.CycleVanishing
import Lean.Elab.Tactic.Omega

/-!
# Coefficientwise geometric series of a formal matrix

The formal matrix geometric series is transported from the noncommutative
power-series construction in `ChainMatrix`. Each requested coefficient is a
finite sum. The cutoff lemma below allows a larger finite geometric sum to be
used when multiplying or tracing matrices.
-/

namespace GinibreProducts

noncomputable section

variable {R ι : Type*} [Ring R] [Fintype ι] [DecidableEq ι]

/-- Formal matrix geometric series, with a finite coefficient formula. -/
def matrixGeometricSeries (A : Matrix ι ι (PowerSeries R)) :
    Matrix ι ι (PowerSeries R) :=
  matrixPowerSeriesEquiv
    (coefficientwiseGeometric (matrixPowerSeriesEquiv.symm A))

private theorem constantCoeff_symm_matrix_eq_zero
    (A : Matrix ι ι (PowerSeries R))
    (hA : ∀ i j, PowerSeries.constantCoeff (A i j) = 0) :
    PowerSeries.constantCoeff (matrixPowerSeriesEquiv.symm A) = 0 := by
  ext i j
  change PowerSeries.coeff 0 (A i j) = 0
  simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hA i j

/-- Right geometric inverse. -/
theorem matrixGeometricSeries_mul_one_sub
    (A : Matrix ι ι (PowerSeries R))
    (hA : ∀ i j, PowerSeries.constantCoeff (A i j) = 0) :
    matrixGeometricSeries A * (1 - A) = 1 := by
  have h := congrArg (matrixPowerSeriesEquiv (A := R) (ι := ι))
    (coefficientwiseGeometric_mul (matrixPowerSeriesEquiv.symm A)
      (constantCoeff_symm_matrix_eq_zero A hA))
  simpa only [map_mul, map_sub, map_one, RingEquiv.apply_symm_apply,
    matrixGeometricSeries] using h

/-- Left geometric inverse. -/
theorem one_sub_mul_matrixGeometricSeries
    (A : Matrix ι ι (PowerSeries R))
    (hA : ∀ i j, PowerSeries.constantCoeff (A i j) = 0) :
    (1 - A) * matrixGeometricSeries A = 1 := by
  have h := congrArg (matrixPowerSeriesEquiv (A := R) (ι := ι))
    (mul_coefficientwiseGeometric (matrixPowerSeriesEquiv.symm A)
      (constantCoeff_symm_matrix_eq_zero A hA))
  simpa only [map_mul, map_sub, map_one, RingEquiv.apply_symm_apply,
    matrixGeometricSeries] using h

/-- Degree `n` uses precisely powers `0, ..., n`. -/
theorem coeff_matrixGeometricSeries
    (A : Matrix ι ι (PowerSeries R)) (n : ℕ) (i j : ι) :
    PowerSeries.coeff n (matrixGeometricSeries A i j) =
      PowerSeries.coeff n ((∑ k ∈ Finset.range (n + 1), A ^ k) i j) := by
  change PowerSeries.coeff n
      (PowerSeries.mk (fun q =>
        (PowerSeries.coeff q
          (coefficientwiseGeometric (matrixPowerSeriesEquiv.symm A))) i j)) = _
  rw [PowerSeries.coeff_mk, coefficientwiseGeometric, PowerSeries.coeff_mk]
  simp only [map_sum, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k hk
  have hpow : matrixPowerSeriesEquiv
      ((matrixPowerSeriesEquiv.symm A) ^ k) = A ^ k := by simp
  have hc := congrArg (fun M : Matrix ι ι (PowerSeries R) =>
    PowerSeries.coeff n (M i j)) hpow
  have hcoeff (F : PowerSeries (Matrix ι ι R)) :
      PowerSeries.coeff n ((matrixPowerSeriesEquiv F) i j) =
        (PowerSeries.coeff n F) i j := by
    change PowerSeries.coeff n
      (PowerSeries.mk (fun q => (PowerSeries.coeff q F) i j)) = _
    simp
  rw [hcoeff] at hc
  exact hc

/-- Any cutoff at least as large as the degree gives the same coefficient. -/
theorem coeff_matrixGeometricSeries_eq_sum_range_of_le
    (A : Matrix ι ι (PowerSeries R))
    (hA : ∀ i j, PowerSeries.constantCoeff (A i j) = 0)
    (q n : ℕ) (hqn : q ≤ n) (i j : ι) :
    PowerSeries.coeff q (matrixGeometricSeries A i j) =
      PowerSeries.coeff q ((∑ k ∈ Finset.range (n + 1), A ^ k) i j) := by
  rw [coeff_matrixGeometricSeries A q i j]
  simp only [Matrix.sum_apply, map_sum]
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hqn))
  intro k hk hkq
  exact coeff_matrix_pow_eq_zero_of_lt A hA k q
    (by have : q + 1 ≤ k := Nat.le_of_not_gt fun h => hkq (Finset.mem_range.mpr h)
        omega) i j

end
end GinibreProducts
