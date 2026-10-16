import GinibreProducts.Series.CycleVanishing

/-!
# The cyclic trace sum over a rational algebra

The coefficient of each outer degree is a finite sum.  Rational division by
the number of blocks is mapped into the coefficient ring before multiplying
the trace coefficient.  This also applies when the coefficient ring is itself
a power-series ring, keeping the two face variables independent.
-/

namespace GinibreProducts

noncomputable section

open PowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The degree-`n` coefficient of the cyclic trace sum over a rational
algebra.  When every entry has zero constant coefficient, a block contributes
positive outer degree and the cutoff at `n` contains every term. -/
def genericCycleTraceLogCoefficient
    (A : Matrix ι ι (PowerSeries R)) (n : ℕ) : R :=
  ∑ r ∈ Finset.Icc 1 n,
    algebraMap ℚ R (1 / (r : ℚ)) *
      PowerSeries.coeff n (Matrix.trace (A ^ r))

/-- The formal cyclic trace sum with coefficients in a rational algebra. -/
def genericCycleTraceLog
    (A : Matrix ι ι (PowerSeries R)) : PowerSeries R :=
  PowerSeries.mk (genericCycleTraceLogCoefficient A)

@[simp] theorem coeff_genericCycleTraceLog
    (A : Matrix ι ι (PowerSeries R)) (n : ℕ) :
    PowerSeries.coeff n (genericCycleTraceLog A) =
      genericCycleTraceLogCoefficient A n := by
  simp [genericCycleTraceLog]

@[simp] theorem genericCycleTraceLogCoefficient_zero
    (A : Matrix ι ι (PowerSeries R)) :
    genericCycleTraceLogCoefficient A 0 = 0 := by
  simp [genericCycleTraceLogCoefficient]

@[simp] theorem constantCoeff_genericCycleTraceLog
    (A : Matrix ι ι (PowerSeries R)) :
    PowerSeries.constantCoeff (genericCycleTraceLog A) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp

/-- For zero-constant entries, extending the finite cutoff cannot change the
coefficient at degree `n`. -/
theorem genericCycleTraceLogCoefficient_eq_sum_Icc_of_le
    (A : Matrix ι ι (PowerSeries R))
    (hA : ∀ i j, PowerSeries.constantCoeff (A i j) = 0)
    (n m : ℕ) (hnm : n ≤ m) :
    genericCycleTraceLogCoefficient A n =
      ∑ r ∈ Finset.Icc 1 m,
        algebraMap ℚ R (1 / (r : ℚ)) *
          PowerSeries.coeff n (Matrix.trace (A ^ r)) := by
  unfold genericCycleTraceLogCoefficient
  apply Finset.sum_subset (Finset.Icc_subset_Icc_right hnm)
  intro r hrm hrn
  have hrlo : 1 ≤ r := (Finset.mem_Icc.mp hrm).1
  have hrhi : ¬r ≤ n := by
    intro h
    exact hrn (Finset.mem_Icc.mpr ⟨hrlo, h⟩)
  have hnr : n < r := by omega
  rw [coeff_trace_matrix_pow_eq_zero_of_lt A hA r n hnr, mul_zero]

/-- Over `ℚ`, the generic construction is the original cyclic trace sum. -/
theorem genericCycleTraceLog_eq_cycleTraceLog
    (A : Matrix ι ι (PowerSeries ℚ)) :
    genericCycleTraceLog A = cycleTraceLog A := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_genericCycleTraceLog, coeff_cycleTraceLog]
  unfold genericCycleTraceLogCoefficient cycleTraceLogCoefficient
  apply Finset.sum_congr rfl
  intro r hr
  simp only [Algebra.algebraMap_self_apply]
  ring

/-- In an iterated series, the inner coefficient of the generic outer trace
sum is exactly the two-variable coefficient used for the real cycle. -/
theorem coeff_coeff_genericCycleTraceLog_eq_twoVariable
    (A : Matrix ι ι IteratedCycleSeries) (n₁ n₂ : ℕ) :
    PowerSeries.coeff n₂ (PowerSeries.coeff n₁ (genericCycleTraceLog A)) =
      twoVariableCycleTraceLogCoefficient A n₁ n₂ := by
  rw [coeff_genericCycleTraceLog]
  unfold genericCycleTraceLogCoefficient twoVariableCycleTraceLogCoefficient
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [PowerSeries.algebraMap_eq, PowerSeries.coeff_C_mul]
  simp only [div_eq_mul_inv, one_div]
  ring

end

end GinibreProducts
