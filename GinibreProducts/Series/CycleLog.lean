import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# Formal logarithms and cyclic block sums

The coefficient of degree `n` receives contributions from at most `n`
nonempty blocks.  We therefore define the trace logarithm coefficientwise by
a finite sum.  The factors `1/r`, `1/(2r)`, and `2/r` keep the manuscript's
marked-cut conventions visible.  The geometric identifications of cut chains
with Möbius and annular Wick gluings are separate statements.
-/

namespace GinibreProducts

noncomputable section

open PowerSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The degree-`n` coefficient of the formal cyclic trace sum
`∑_{r≥1} Tr(A^r)/r`.  For a matrix with zero constant entries, all omitted
terms `r>n` vanish. -/
def cycleTraceLogCoefficient (A : Matrix ι ι (PowerSeries ℚ)) (n : ℕ) : ℚ :=
  ∑ r ∈ Finset.Icc 1 n, PowerSeries.coeff n (Matrix.trace (A ^ r)) / (r : ℚ)

@[simp] theorem cycleTraceLogCoefficient_zero
    (A : Matrix ι ι (PowerSeries ℚ)) : cycleTraceLogCoefficient A 0 = 0 := by
  simp [cycleTraceLogCoefficient]

/-- A one-face cycle with `r` lower turns has `2r` marked cuts. -/
def oneFaceCutWeight (n r : ℕ) (w : ℚ) : ℚ :=
  (n : ℚ) * w / (2 * (r : ℚ))

/-- A two-face cycle with `r` lower turns has `r` cuts on the first
face and two real orientation classes. -/
def twoFaceCutWeight (n₁ n₂ r : ℕ) (w : ℚ) : ℚ :=
  2 * (n₁ : ℚ) * (n₂ : ℚ) * w / (r : ℚ)

/-- The coefficient-level one-face marked cycle series. -/
def oneFaceCycleFromTrace (A : Matrix ι ι (PowerSeries ℚ)) (n : ℕ) : ℚ :=
  (n : ℚ) / 2 * cycleTraceLogCoefficient A n

/-- This finite formula keeps the factor `n/(2r)` per cut chain. -/
theorem oneFaceCycleFromTrace_eq_cut_sum
    (A : Matrix ι ι (PowerSeries ℚ)) (n : ℕ) :
    oneFaceCycleFromTrace A n =
      ∑ r ∈ Finset.Icc 1 n,
        oneFaceCutWeight n r
          (PowerSeries.coeff n (Matrix.trace (A ^ r))) := by
  simp only [oneFaceCycleFromTrace, cycleTraceLogCoefficient,
    oneFaceCutWeight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  ring

/-- Bivariate series are represented as power series in `u` whose
coefficients are power series in `v`.  In the actual chain matrix every block
contains a factor `uv`, so at fixed `u` degree only finitely many turns
contribute. -/
abbrev IteratedCycleSeries := PowerSeries (PowerSeries ℚ)

/-- The `u^n₁v^n₂` coefficient of the formal cyclic trace sum. -/
def twoVariableCycleTraceLogCoefficient
    (A : Matrix ι ι IteratedCycleSeries) (n₁ n₂ : ℕ) : ℚ :=
  ∑ r ∈ Finset.Icc 1 n₁,
    PowerSeries.coeff n₂
      (PowerSeries.coeff n₁ (Matrix.trace (A ^ r))) / (r : ℚ)

/-- The two-face cycle coefficient before identifying chains with real
annular Wick gluings. -/
def twoFaceCycleFromTrace
    (A : Matrix ι ι IteratedCycleSeries) (n₁ n₂ : ℕ) : ℚ :=
  2 * (n₁ : ℚ) * (n₂ : ℚ) *
    twoVariableCycleTraceLogCoefficient A n₁ n₂

/-- The factor `2n₁n₂/r` records the two real orientation classes,
both face marks, and one of `r` marked cuts on face one. -/
theorem twoFaceCycleFromTrace_eq_cut_sum
    (A : Matrix ι ι IteratedCycleSeries) (n₁ n₂ : ℕ) :
    twoFaceCycleFromTrace A n₁ n₂ =
      ∑ r ∈ Finset.Icc 1 n₁,
        twoFaceCutWeight n₁ n₂ r
          (PowerSeries.coeff n₂
            (PowerSeries.coeff n₁ (Matrix.trace (A ^ r)))) := by
  simp only [twoFaceCycleFromTrace, twoVariableCycleTraceLogCoefficient,
    twoFaceCutWeight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  ring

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

/-- The cycle trace of length `r` starts in degree `r`. -/
theorem coeff_trace_matrix_pow_eq_zero_of_lt
    (A : Matrix ι ι (PowerSeries R))
    (hA : ∀ i j, PowerSeries.constantCoeff (A i j) = 0)
    (r n : ℕ) (hn : n < r) :
    PowerSeries.coeff n (Matrix.trace (A ^ r)) = 0 := by
  simp only [Matrix.trace, map_sum]
  exact Finset.sum_eq_zero fun i _ => coeff_matrix_pow_eq_zero_of_lt A hA r n hn i i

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


/-- Substitution at a zero-constant series commutes with the formal logarithm. -/
theorem logOf_subst_general (f a : R⟦X⟧)
    (hf : constantCoeff f = 1) (ha : constantCoeff a = 0) :
    PowerSeries.logOf (f.subst a) = (PowerSeries.logOf f).subst a := by
  have hsa : PowerSeries.HasSubst a :=
    PowerSeries.HasSubst.of_constantCoeff_zero' ha
  have hsf : PowerSeries.HasSubst (f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hf])
  have hsub : f.subst a - 1 = (f - 1).subst a := by
    simp only [← PowerSeries.coe_substAlgHom hsa, map_sub, map_one]
  rw [PowerSeries.logOf_eq, PowerSeries.logOf_eq, hsub]
  exact (PowerSeries.subst_comp_subst_apply hsf hsa (PowerSeries.log R)).symm
variable [IsAddTorsionFree R] [IsDomain R]

/-- `logOf` is additive on products with constant coefficient one. -/
theorem logOf_mul_general (f g : R⟦X⟧)
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    PowerSeries.logOf (f * g) =
      PowerSeries.logOf f + PowerSeries.logOf g := by
  have hfg : constantCoeff (f * g) = 1 := by simp [hf, hg]
  have hne : f * g ≠ 0 := by
    intro h
    simpa [hfg] using congrArg (PowerSeries.constantCoeff : R⟦X⟧ →+* R) h
  apply PowerSeries.derivative.ext
  · apply mul_right_cancel₀ hne
    rw [map_add, derivative_logOf_mul_self_general (f * g) hfg]
    have hderiv : d⁄dX R (f * g) = (d⁄dX R f) * g + f * (d⁄dX R g) := by
      simpa only [smul_eq_mul, mul_comm, add_comm] using (d⁄dX R).leibniz f g
    rw [hderiv]
    symm
    calc
      (d⁄dX R (PowerSeries.logOf f) + d⁄dX R (PowerSeries.logOf g)) * (f * g) =
          ((d⁄dX R (PowerSeries.logOf f)) * f) * g +
            f * ((d⁄dX R (PowerSeries.logOf g)) * g) := by ring
      _ = _ := by rw [derivative_logOf_mul_self_general f hf, derivative_logOf_mul_self_general g hg]
  · simp [PowerSeries.constantCoeff_logOf, hfg, hf, hg]

/-- Natural powers become repeated addition under the formal logarithm. -/
private theorem logOf_pow_general (f : R⟦X⟧) (hf : constantCoeff f = 1) (K : ℕ) :
    PowerSeries.logOf (f ^ K) = K • PowerSeries.logOf f := by
  induction K with
  | zero =>
      simp [PowerSeries.logOf_eq, PowerSeries.subst_zero_of_constantCoeff_zero]
  | succ K ih =>
      rw [pow_succ, logOf_mul_general (f ^ K) f (by simp [hf]) hf, ih, succ_nsmul]

/-- The same power identity with the rational scalar action. -/
theorem logOf_pow_general_rat (f : R⟦X⟧) (hf : constantCoeff f = 1) (K : ℕ) :
    PowerSeries.logOf (f ^ K) = (K : ℚ) • PowerSeries.logOf f := by
  rw [logOf_pow_general f hf K]
  exact (Nat.cast_smul_eq_nsmul ℚ K (PowerSeries.logOf f)).symm

end

end GinibreProducts.Series
