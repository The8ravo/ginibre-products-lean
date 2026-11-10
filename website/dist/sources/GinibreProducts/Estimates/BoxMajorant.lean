import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Separable quarter-power majorants on genuine finite-dimensional boxes. -/

set_option autoImplicit false
open scoped BigOperators
open Set MeasureTheory

namespace GinibreProducts.Estimates
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The product of the one-coordinate singularities, extended by zero outside
the positive open box. -/
def boxQuarterKernel (L : I → ℝ) (z : I → ℝ) : ℝ :=
  ∏ i, (Ioo (0 : ℝ) (L i)).indicator (fun t : ℝ => t ^ (-3 / 4 : ℝ)) (z i)
omit [DecidableEq I] in

theorem integrable_boxQuarterKernel (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) :
    Integrable (boxQuarterKernel L) := by
  apply Integrable.fintype_prod
  intro i
  rw [integrable_indicator_iff measurableSet_Ioo]
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (hL i)).mp
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -3 / 4))
omit [DecidableEq I] in

theorem integral_boxQuarterKernel (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) :
    (∫ z : I → ℝ, boxQuarterKernel L z) = ∏ i, 4 * (L i) ^ (1 / 4 : ℝ) := by
  unfold boxQuarterKernel
  rw [integral_fintype_prod_volume_eq_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [integral_indicator measurableSet_Ioo]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hL i),
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(3 : ℝ) / 4))]
  norm_num
  ring
omit [DecidableEq I] in

theorem boxQuarterKernel_of_mem (L : I → ℝ) {z : I → ℝ}
    (hz : ∀ i, z i ∈ Ioo (0 : ℝ) (L i)) :
    boxQuarterKernel L z = ∏ i, (z i) ^ (-3 / 4 : ℝ) := by
  unfold boxQuarterKernel
  exact Finset.prod_congr rfl (fun i _ => indicator_of_mem (hz i) _)
omit [DecidableEq I] in

theorem boxQuarterKernel_nonneg (L : I → ℝ) (z : I → ℝ) :
    0 ≤ boxQuarterKernel L z := by
  apply Finset.prod_nonneg
  intro i _
  by_cases hi : z i ∈ Ioo (0 : ℝ) (L i)
  · rw [indicator_of_mem hi]
    exact Real.rpow_nonneg hi.1.le _
  · rw [indicator_of_notMem hi]

/-- Shortening one side of the box gives exactly a fourth-root factor. -/
theorem integral_boxQuarterKernel_update (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
    (i : I) {η : ℝ} (hη : 0 ≤ η) :
    (∫ z : I → ℝ, boxQuarterKernel (Function.update L i η) z) =
      (4 * η ^ (1 / 4 : ℝ)) *
        ∏ j ∈ Finset.univ.erase i, 4 * (L j) ^ (1 / 4 : ℝ) := by
  have hu : ∀ j, 0 ≤ Function.update L i η j := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa using hη
    · simpa [Function.update_of_ne hj] using hL j
  rw [integral_boxQuarterKernel _ hu]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

end
end GinibreProducts.Estimates
