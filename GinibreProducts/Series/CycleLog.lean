import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# Formal cyclic block sums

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

/-- The formal cyclic trace sum, constructed without analytic convergence. -/
def cycleTraceLog (A : Matrix ι ι (PowerSeries ℚ)) : PowerSeries ℚ :=
  PowerSeries.mk (cycleTraceLogCoefficient A)

@[simp] theorem coeff_cycleTraceLog (A : Matrix ι ι (PowerSeries ℚ)) (n : ℕ) :
    PowerSeries.coeff n (cycleTraceLog A) = cycleTraceLogCoefficient A n := by
  simp [cycleTraceLog]

@[simp] theorem cycleTraceLogCoefficient_zero
    (A : Matrix ι ι (PowerSeries ℚ)) : cycleTraceLogCoefficient A 0 = 0 := by
  simp [cycleTraceLogCoefficient]

@[simp] theorem constantCoeff_cycleTraceLog
    (A : Matrix ι ι (PowerSeries ℚ)) :
    PowerSeries.constantCoeff (cycleTraceLog A) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp

/-- The first nonzero degree has exactly one block. -/
theorem cycleTraceLogCoefficient_one
    (A : Matrix ι ι (PowerSeries ℚ)) :
    cycleTraceLogCoefficient A 1 =
      PowerSeries.coeff 1 (Matrix.trace A) := by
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

end
end GinibreProducts
