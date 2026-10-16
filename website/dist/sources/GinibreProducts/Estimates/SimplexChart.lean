import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Changes of omitted simplex coordinate

Replacing one retained coordinate by the omitted coordinate is an affine
involution with absolute determinant one.  The statement allows a sum over
any finite set of coordinates, so the same map applies to one face inside
a product of face simplices without changing coordinates of other faces.
-/

set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace GinibreProducts.Estimates
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Exchange coordinate `i` with the coordinate omitted from a simplex whose
retained coordinates are `s` and whose perimeter is `L`. -/
def simplexChartSwap (s : Finset I) (i : I) (L : ℝ) (z : I → ℝ) : I → ℝ :=
  Function.update z i (L - ∑ j ∈ s, z j)
omit [Fintype I] in

@[simp] theorem simplexChartSwap_pivot (s : Finset I) (i : I) (L : ℝ) (z : I → ℝ) :
    simplexChartSwap s i L z i = L - ∑ j ∈ s, z j := by
  simp [simplexChartSwap]
omit [Fintype I] in

@[simp] theorem simplexChartSwap_other (s : Finset I) (i : I) (L : ℝ)
    (z : I → ℝ) {j : I} (hj : j ≠ i) :
    simplexChartSwap s i L z j = z j := by
  simp [simplexChartSwap, hj]
omit [Fintype I] in

theorem sum_simplexChartSwap (s : Finset I) (i : I) (hi : i ∈ s)
    (L : ℝ) (z : I → ℝ) :
    (∑ j ∈ s, simplexChartSwap s i L z j) = L - z i := by
  have hz : (∑ j ∈ s, z j) = z i + ∑ j ∈ s \ {i}, z j := by
    simpa using (Finset.sum_update_of_mem hi z (z i))
  rw [simplexChartSwap, Finset.sum_update_of_mem hi]
  linarith

omit [Fintype I] in

theorem simplexChartSwap_involutive (s : Finset I) (i : I) (hi : i ∈ s) (L : ℝ) :
    Function.Involutive (simplexChartSwap s i L) := by
  intro z
  ext j
  by_cases hj : j = i
  · subst j
    simp [sum_simplexChartSwap s i hi]
  · simp [hj]

/-- The linear part of a change of omitted coordinate. -/
def simplexChartLinear (s : Finset I) (i : I) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun := simplexChartSwap s i 0
  map_add' z w := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [Finset.sum_add_distrib, add_comm]
    · simp [hj]
  map_smul' c z := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [Finset.mul_sum, smul_eq_mul]
    · simp [hj]

omit [Fintype I] in

@[simp] theorem simplexChartLinear_apply (s : Finset I) (i : I) (z : I → ℝ) :
    simplexChartLinear s i z = simplexChartSwap s i 0 z := rfl

omit [Fintype I] in

theorem simplexChartLinear_comp_self (s : Finset I) (i : I) (hi : i ∈ s) :
    (simplexChartLinear s i).comp (simplexChartLinear s i) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  exact simplexChartSwap_involutive s i hi 0 z

omit [Fintype I] in

theorem simplexChartLinear_det_mul_self (s : Finset I) (i : I) (hi : i ∈ s) :
    LinearMap.det (simplexChartLinear s i) *
      LinearMap.det (simplexChartLinear s i) = 1 := by
  rw [← LinearMap.det_comp, simplexChartLinear_comp_self s i hi, LinearMap.det_id]

omit [Fintype I] in

theorem simplexChartLinear_abs_det (s : Finset I) (i : I) (hi : i ∈ s) :
    |LinearMap.det (simplexChartLinear s i)| = 1 := by
  rcases mul_self_eq_one_iff.mp (simplexChartLinear_det_mul_self s i hi) with h | h <;>
    simp [h]

omit [Fintype I] in

theorem simplexChartSwap_eq_translate (s : Finset I) (i : I) (L : ℝ) (z : I → ℝ) :
    simplexChartSwap s i L z = Pi.single i L + simplexChartLinear s i z := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [sub_eq_add_neg]
  · simp [hj]

/-- A change of omitted coordinate as a linear equivalence. -/
def simplexChartLinearEquiv (s : Finset I) (i : I) (hi : i ∈ s) :
    (I → ℝ) ≃ₗ[ℝ] (I → ℝ) where
  __ := simplexChartLinear s i
  invFun := simplexChartLinear s i
  left_inv := simplexChartSwap_involutive s i hi 0
  right_inv := simplexChartSwap_involutive s i hi 0

/-- The actual affine equivalence between two choices of omitted side. -/
def simplexChartAffineEquiv (s : Finset I) (i : I) (hi : i ∈ s) (L : ℝ) :
    (I → ℝ) ≃ᵃ[ℝ] (I → ℝ) :=
  (simplexChartLinearEquiv s i hi).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ (I → ℝ) (Pi.single i L))

omit [Fintype I] in

@[simp] theorem simplexChartAffineEquiv_apply (s : Finset I) (i : I)
    (hi : i ∈ s) (L : ℝ) (z : I → ℝ) :
    simplexChartAffineEquiv s i hi L z = simplexChartSwap s i L z := by
  exact (simplexChartSwap_eq_translate s i L z).symm

theorem measurePreserving_simplexChartLinear (s : Finset I) (i : I) (hi : i ∈ s) :
    MeasurePreserving (simplexChartLinear s i) := by
  have hd := simplexChartLinear_abs_det s i hi
  have hn : LinearMap.det (simplexChartLinear s i) ≠ 0 := by
    intro hz
    simp [hz] at hd
  refine ⟨(simplexChartLinear s i).continuous_of_finiteDimensional.measurable, ?_⟩
  simpa [abs_inv, hd] using Real.map_linearMap_volume_pi_eq_smul_volume_pi hn

theorem measurePreserving_simplexChartSwap (s : Finset I) (i : I)
    (hi : i ∈ s) (L : ℝ) : MeasurePreserving (simplexChartSwap s i L) := by
  have h := (measurePreserving_add_left (volume : Measure (I → ℝ)) (Pi.single i L)).comp
    (measurePreserving_simplexChartLinear s i hi)
  simpa only [Function.comp_def, ← simplexChartSwap_eq_translate] using h

/-- The measurable equivalence underlying the affine chart change. -/
def simplexChartMeasurableEquiv (s : Finset I) (i : I) (hi : i ∈ s) (L : ℝ) :
    (I → ℝ) ≃ᵐ (I → ℝ) where
  toFun := simplexChartSwap s i L
  invFun := simplexChartSwap s i L
  left_inv := simplexChartSwap_involutive s i hi L
  right_inv := simplexChartSwap_involutive s i hi L
  measurable_toFun := (measurePreserving_simplexChartSwap s i hi L).measurable
  measurable_invFun := (measurePreserving_simplexChartSwap s i hi L).measurable

@[simp] theorem simplexChartMeasurableEquiv_apply (s : Finset I) (i : I)
    (hi : i ∈ s) (L : ℝ) (z : I → ℝ) :
    simplexChartMeasurableEquiv s i hi L z = simplexChartSwap s i L z := rfl

/-- All side lengths of a simplex, including its omitted side. -/
def simplexSideLength (L : ℝ) (z : I → ℝ) : Option I → ℝ
  | none => L - ∑ i, z i
  | some i => z i

theorem simplexSideLength_chartSwap (i : I) (L : ℝ) (z : I → ℝ) (j : Option I) :
    simplexSideLength L (simplexChartSwap Finset.univ i L z) j =
      simplexSideLength L z ((Equiv.swap none (some i)) j) := by
  cases j with
  | none => simp [simplexSideLength, sum_simplexChartSwap _ _ (Finset.mem_univ i)]
  | some j =>
    by_cases hj : j = i
    · subst j
      simp [simplexSideLength]
    · simp [simplexSideLength, hj, Equiv.swap_apply_def]

theorem simplexChartSwap_mem_simplex_iff (i : I) (L : ℝ) (z : I → ℝ) :
    (∀ j : Option I, 0 ≤ simplexSideLength L (simplexChartSwap Finset.univ i L z) j) ↔
      ∀ j : Option I, 0 ≤ simplexSideLength L z j := by
  simp only [simplexSideLength_chartSwap]
  exact (Equiv.swap none (some i)).forall_congr_right
    (q := fun j => 0 ≤ simplexSideLength L z j)

theorem simplexChartSwap_mem_positive_simplex_iff (i : I) (L : ℝ) (z : I → ℝ) :
    (∀ j : Option I, 0 < simplexSideLength L (simplexChartSwap Finset.univ i L z) j) ↔
      ∀ j : Option I, 0 < simplexSideLength L z j := by
  simp only [simplexSideLength_chartSwap]
  exact (Equiv.swap none (some i)).forall_congr_right
    (q := fun j => 0 < simplexSideLength L z j)

end
end GinibreProducts.Estimates
