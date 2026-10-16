import GinibreProducts.Series.CycleLog

/-!
# Finite degree of cyclic matrix series

When every entry of a formal matrix `A` has zero constant coefficient, each
factor contributes at least one degree.  Hence the degree-`n` coefficient of
`A ^ r`, entrywise and after taking the trace, vanishes for `n < r`.  This
justifies the finite cycle sums in `CycleLog` without an analytic convergence
assumption.
-/

namespace GinibreProducts

noncomputable section

variable {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]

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

/-- The cycle trace of length `r` starts in degree `r`. -/
theorem coeff_trace_matrix_pow_eq_zero_of_lt
    (A : Matrix ι ι (PowerSeries R))
    (hA : ∀ i j, PowerSeries.constantCoeff (A i j) = 0)
    (r n : ℕ) (hn : n < r) :
    PowerSeries.coeff n (Matrix.trace (A ^ r)) = 0 := by
  simp only [Matrix.trace, map_sum]
  exact Finset.sum_eq_zero fun i _ => coeff_matrix_pow_eq_zero_of_lt A hA r n hn i i

/-- Once the cutoff reaches degree `n`, further cycles contribute zero to
that coefficient.  Thus the finite definition in `CycleLog` is independent of
the chosen sufficiently large cutoff. -/
theorem cycleTraceLogCoefficient_eq_sum_Icc_of_le
    (A : Matrix ι ι (PowerSeries ℚ))
    (hA : ∀ i j, PowerSeries.constantCoeff (A i j) = 0)
    (n m : ℕ) (hnm : n ≤ m) :
    cycleTraceLogCoefficient A n =
      ∑ r ∈ Finset.Icc 1 m,
        PowerSeries.coeff n (Matrix.trace (A ^ r)) / (r : ℚ) := by
  unfold cycleTraceLogCoefficient
  apply Finset.sum_subset (Finset.Icc_subset_Icc_right hnm)
  intro r hrm hrn
  have hrlo : 1 ≤ r := (Finset.mem_Icc.mp hrm).1
  have hrhi : ¬r ≤ n := by
    intro h
    exact hrn (Finset.mem_Icc.mpr ⟨hrlo, h⟩)
  have hnr : n < r := by omega
  rw [coeff_trace_matrix_pow_eq_zero_of_lt A hA r n hnr, zero_div]

end

end GinibreProducts
