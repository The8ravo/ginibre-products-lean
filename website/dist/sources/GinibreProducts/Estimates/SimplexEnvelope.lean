import GinibreProducts.Estimates.SimplexChart
import GinibreProducts.Estimates.BoxMajorant
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs

/-! The actual omitted-coordinate Dirichlet majorant on a simplex.

The proof covers the positive simplex by finitely many choices of a largest
side.  In each chart the omitted side is bounded away from zero, and the
remaining singularities have an integrable product majorant on a box. -/

set_option autoImplicit false
open scoped BigOperators
open Set MeasureTheory

namespace GinibreProducts.Estimates
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def simplexQuarterEnvelope (L : ℝ) (z : I → ℝ) : ℝ := by
  classical
  exact if ∀ j : Option I, 0 < simplexSideLength L z j then
    ∏ j : Option I, (simplexSideLength L z j) ^ (-3 / 4 : ℝ)
  else 0

def simplexPivotChartEquiv (p : Option I) : (I → ℝ) ≃ᵐ (I → ℝ) :=
  match p with
  | none => MeasurableEquiv.refl _
  | some i => simplexChartMeasurableEquiv Finset.univ i (Finset.mem_univ i) 1

def simplexPivotChart (p : Option I) (z : I → ℝ) : I → ℝ :=
  simplexPivotChartEquiv p z

def simplexPivotPerm (p : Option I) : Option I ≃ Option I :=
  match p with
  | none => Equiv.refl _
  | some i => Equiv.swap none (some i)

def simplexPivotLower (I : Type*) [Fintype I] : ℝ :=
  ((Fintype.card I : ℝ) + 1)⁻¹

theorem simplexPivotLower_pos (I : Type*) [Fintype I] : 0 < simplexPivotLower I := by
  dsimp [simplexPivotLower]
  positivity

@[simp] theorem simplexPivotChart_none (z : I → ℝ) : simplexPivotChart none z = z := rfl

@[simp] theorem simplexPivotChart_some (i : I) (z : I → ℝ) :
    simplexPivotChart (some i) z = simplexChartSwap Finset.univ i 1 z := rfl

theorem measurePreserving_simplexPivotChart (p : Option I) :
    MeasurePreserving (simplexPivotChart (I := I) p) := by
  cases p with
  | none => exact MeasurePreserving.id volume
  | some i => exact measurePreserving_simplexChartSwap Finset.univ i (Finset.mem_univ i) 1

theorem simplexSideLength_pivotChart (p j : Option I) (z : I → ℝ) :
    simplexSideLength 1 (simplexPivotChart p z) j =
      simplexSideLength 1 z (simplexPivotPerm p j) := by
  cases p with
  | none => rfl
  | some i => exact simplexSideLength_chartSwap i 1 z j

@[simp] theorem simplexSideLength_pivotChart_none (p : Option I) (z : I → ℝ) :
    simplexSideLength 1 (simplexPivotChart p z) none = simplexSideLength 1 z p := by
  rw [simplexSideLength_pivotChart]
  cases p <;> simp [simplexPivotPerm]

theorem simplexPivotChart_positive (p : Option I) {z : I → ℝ}
    (hz : ∀ j : Option I, 0 < simplexSideLength 1 z j) :
    ∀ j : Option I, 0 < simplexSideLength 1 (simplexPivotChart p z) j := by
  intro j
  rw [simplexSideLength_pivotChart]
  exact hz _
omit [DecidableEq I] in

theorem sum_simplexSideLength (L : ℝ) (z : I → ℝ) :
    (∑ j : Option I, simplexSideLength L z j) = L := by
  simp [Fintype.sum_option, simplexSideLength]

omit [DecidableEq I] in

theorem exists_simplexPivot (z : I → ℝ) :
    ∃ p : Option I, simplexPivotLower I ≤ simplexSideLength 1 z p := by
  by_contra h
  have hsmall : ∀ p : Option I, simplexSideLength 1 z p < simplexPivotLower I := by
    simpa only [not_exists, not_le] using h
  have hsumlt := Finset.sum_lt_sum
    (s := Finset.univ)
    (fun p _ => (hsmall p).le)
    ⟨none, Finset.mem_univ _, hsmall none⟩
  have hc : ((Fintype.card I : ℝ) + 1) ≠ 0 := by positivity
  have hsumc : (∑ _p : Option I, simplexPivotLower I) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, simplexPivotLower]
    exact mul_inv_cancel₀ hc
  rw [sum_simplexSideLength, hsumc] at hsumlt
  exact (lt_irrefl _ hsumlt)
omit [DecidableEq I] in

theorem simplexPositive_mem_unitBox {z : I → ℝ}
    (hz : ∀ j : Option I, 0 < simplexSideLength 1 z j) :
    ∀ i : I, z i ∈ Ioo (0 : ℝ) 1 := by
  intro i
  have hsumlt : (∑ j : I, z j) < 1 := by
    have h := hz none
    dsimp [simplexSideLength] at h
    linarith
  have hisum : z i ≤ ∑ j : I, z j :=
    Finset.single_le_sum (fun j _ => (hz (some j)).le) (Finset.mem_univ i)
  exact ⟨hz (some i), hisum.trans_lt hsumlt⟩

theorem simplexQuarterProduct_pivotChart (p : Option I) (z : I → ℝ) :
    (∏ j : Option I, (simplexSideLength 1 (simplexPivotChart p z) j) ^ (-3 / 4 : ℝ)) =
      ∏ j : Option I, (simplexSideLength 1 z j) ^ (-3 / 4 : ℝ) := by
  simp_rw [simplexSideLength_pivotChart]
  exact (simplexPivotPerm p).prod_comp
    (fun j : Option I => (simplexSideLength 1 z j) ^ (-3 / 4 : ℝ))
omit [DecidableEq I] in

theorem simplexQuarterEnvelope_nonneg (L : ℝ) (z : I → ℝ) :
    0 ≤ simplexQuarterEnvelope L z := by
  classical
  unfold simplexQuarterEnvelope
  split_ifs with hz
  · exact Finset.prod_nonneg (fun j _ => Real.rpow_nonneg (hz j).le _)
  · exact le_rfl
omit [DecidableEq I] in

theorem continuous_simplexSideLength (L : ℝ) (j : Option I) :
    Continuous (fun z : I → ℝ => simplexSideLength L z j) := by
  cases j with
  | none => dsimp [simplexSideLength]; fun_prop
  | some i => exact continuous_apply i

omit [DecidableEq I] in

theorem measurableSet_simplexPositive (L : ℝ) :
    MeasurableSet {z : I → ℝ | ∀ j : Option I, 0 < simplexSideLength L z j} := by
  have heq : {z : I → ℝ | ∀ j : Option I, 0 < simplexSideLength L z j} =
      ⋂ j : Option I, {z : I → ℝ | 0 < simplexSideLength L z j} := by
    ext z
    simp
  rw [heq]
  apply MeasurableSet.iInter
  intro j
  exact measurableSet_lt measurable_const (continuous_simplexSideLength L j).measurable

omit [DecidableEq I] in

theorem measurable_simplexQuarterEnvelope (L : ℝ) :
    Measurable (simplexQuarterEnvelope (I := I) L) := by
  classical
  unfold simplexQuarterEnvelope
  apply Measurable.ite (measurableSet_simplexPositive L)
  · apply Finset.measurable_fun_prod
    intro j _
    exact (continuous_simplexSideLength L j).measurable.pow_const _
  · exact measurable_const

theorem simplexQuarterEnvelope_le_pivot {z : I → ℝ}
    (hz : ∀ j : Option I, 0 < simplexSideLength 1 z j) (p : Option I)
    (hp : simplexPivotLower I ≤ simplexSideLength 1 z p) :
    simplexQuarterEnvelope 1 z ≤ (simplexPivotLower I) ^ (-3 / 4 : ℝ) *
      boxQuarterKernel (fun _ : I => 1) (simplexPivotChart p z) := by
  classical
  have hzc := simplexPivotChart_positive p hz
  have hbox := simplexPositive_mem_unitBox hzc
  have hprod := simplexQuarterProduct_pivotChart p z
  have hpow : (simplexSideLength 1 (simplexPivotChart p z) none) ^ (-3 / 4 : ℝ) ≤
      (simplexPivotLower I) ^ (-3 / 4 : ℝ) := by
    rw [simplexSideLength_pivotChart_none]
    exact Real.rpow_le_rpow_of_nonpos (simplexPivotLower_pos I) hp (by norm_num)
  rw [simplexQuarterEnvelope, if_pos hz, ← hprod, Fintype.prod_option]
  rw [boxQuarterKernel_of_mem _ hbox]
  exact mul_le_mul_of_nonneg_right hpow
    (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hbox i).1.le _))

theorem simplexQuarterEnvelope_le_boxSum (z : I → ℝ) :
    simplexQuarterEnvelope 1 z ≤ (simplexPivotLower I) ^ (-3 / 4 : ℝ) *
      ∑ p : Option I, boxQuarterKernel (fun _ : I => 1) (simplexPivotChart p z) := by
  classical
  by_cases hz : ∀ j : Option I, 0 < simplexSideLength 1 z j
  · obtain ⟨p, hp⟩ := exists_simplexPivot z
    refine (simplexQuarterEnvelope_le_pivot hz p hp).trans ?_
    apply mul_le_mul_of_nonneg_left
    · exact Finset.single_le_sum
        (fun q _ => boxQuarterKernel_nonneg (fun _ : I => (1 : ℝ))
          (simplexPivotChart q z)) (Finset.mem_univ p)
    · exact Real.rpow_nonneg (simplexPivotLower_pos I).le _
  · rw [simplexQuarterEnvelope, if_neg hz]
    apply mul_nonneg (Real.rpow_nonneg (simplexPivotLower_pos I).le _)
    exact Finset.sum_nonneg (fun p _ => boxQuarterKernel_nonneg _ _)

theorem integrable_boxQuarterKernel_pivotChart (p : Option I) :
    Integrable (fun z : I → ℝ => boxQuarterKernel (fun _ : I => 1) (simplexPivotChart p z)) := by
  exact (measurePreserving_simplexPivotChart p).integrable_comp_of_integrable
    (integrable_boxQuarterKernel _ (fun _ => zero_le_one))

theorem integrable_simplexQuarterEnvelope :
    Integrable (simplexQuarterEnvelope (I := I) 1) := by
  have hsum : Integrable (fun z : I → ℝ =>
      ∑ p : Option I, boxQuarterKernel (fun _ : I => 1) (simplexPivotChart p z)) :=
    integrable_finsetSum Finset.univ (fun p _ => integrable_boxQuarterKernel_pivotChart p)
  refine (hsum.const_mul ((simplexPivotLower I) ^ (-3 / 4 : ℝ))).mono'
    (measurable_simplexQuarterEnvelope 1).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (simplexQuarterEnvelope_nonneg 1 z)]
  exact simplexQuarterEnvelope_le_boxSum z

end
end GinibreProducts.Estimates
