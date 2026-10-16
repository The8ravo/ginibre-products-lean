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

theorem integral_boxQuarterKernel_pivotChart (p : Option I) :
    (∫ z : I → ℝ, boxQuarterKernel (fun _ : I => 1) (simplexPivotChart p z)) =
      (4 : ℝ) ^ Fintype.card I := by
  rw [(measurePreserving_simplexPivotChart p).integral_comp
    (simplexPivotChartEquiv p).measurableEmbedding (boxQuarterKernel (fun _ : I => 1))]
  rw [integral_boxQuarterKernel _ (fun _ => zero_le_one)]
  simp

theorem integral_simplexQuarterEnvelope_le :
    (∫ z : I → ℝ, simplexQuarterEnvelope 1 z) ≤
      (simplexPivotLower I) ^ (-3 / 4 : ℝ) *
        (Fintype.card (Option I) : ℝ) * (4 : ℝ) ^ Fintype.card I := by
  have hsum : Integrable (fun z : I → ℝ =>
      ∑ p : Option I, boxQuarterKernel (fun _ : I => 1) (simplexPivotChart p z)) :=
    integrable_finsetSum Finset.univ (fun p _ => integrable_boxQuarterKernel_pivotChart p)
  have heq : (∫ z : I → ℝ,
      ∑ p : Option I, boxQuarterKernel (fun _ : I => 1) (simplexPivotChart p z)) =
      (Fintype.card (Option I) : ℝ) * (4 : ℝ) ^ Fintype.card I := by
    rw [integral_finsetSum Finset.univ (fun p _ => integrable_boxQuarterKernel_pivotChart p)]
    simp_rw [integral_boxQuarterKernel_pivotChart]
    simp [nsmul_eq_mul]
  calc
    (∫ z : I → ℝ, simplexQuarterEnvelope 1 z) ≤
        ∫ z : I → ℝ, (simplexPivotLower I) ^ (-3 / 4 : ℝ) *
          ∑ p : Option I, boxQuarterKernel (fun _ : I => 1) (simplexPivotChart p z) :=
      integral_mono integrable_simplexQuarterEnvelope
        (hsum.const_mul ((simplexPivotLower I) ^ (-3 / 4 : ℝ))) simplexQuarterEnvelope_le_boxSum
    _ = _ := by rw [integral_const_mul, heq]; ring

/-- Restrict the actual envelope to a boundary strip of the positive simplex.
Strict inequality agrees with the open boxes used for its majorants. -/
def simplexQuarterBoundaryEnvelope (η : ℝ) (z : I → ℝ) : ℝ := by
  classical
  exact if ∃ j : Option I, simplexSideLength 1 z j < η then simplexQuarterEnvelope 1 z else 0

def simplexBoundaryBoxSum (η : ℝ) (z : I → ℝ) : ℝ :=
  ∑ p : Option I, ∑ i : I,
    boxQuarterKernel (Function.update (fun _ : I => (1 : ℝ)) i η) (simplexPivotChart p z)

theorem simplexBoundaryBoxSum_nonneg (η : ℝ) (z : I → ℝ) :
    0 ≤ simplexBoundaryBoxSum η z := by
  exact Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun i _ => boxQuarterKernel_nonneg _ _))

omit [DecidableEq I] in

theorem measurableSet_simplexSmallSide (η : ℝ) :
    MeasurableSet {z : I → ℝ | ∃ j : Option I, simplexSideLength 1 z j < η} := by
  have heq : {z : I → ℝ | ∃ j : Option I, simplexSideLength 1 z j < η} =
      ⋃ j : Option I, {z : I → ℝ | simplexSideLength 1 z j < η} := by
    ext z
    simp
  rw [heq]
  apply MeasurableSet.iUnion
  intro j
  exact measurableSet_lt (continuous_simplexSideLength 1 j).measurable measurable_const

omit [DecidableEq I] in

theorem measurable_simplexQuarterBoundaryEnvelope (η : ℝ) :
    Measurable (simplexQuarterBoundaryEnvelope (I := I) η) := by
  classical
  exact Measurable.ite (measurableSet_simplexSmallSide η)
    (measurable_simplexQuarterEnvelope 1) measurable_const

theorem integrable_simplexQuarterBoundaryEnvelope (η : ℝ) :
    Integrable (simplexQuarterBoundaryEnvelope (I := I) η) := by
  classical
  have h := (integrable_simplexQuarterEnvelope (I := I)).indicator
    (measurableSet_simplexSmallSide (I := I) η)
  have heq : {z : I → ℝ | ∃ j : Option I, simplexSideLength 1 z j < η}.indicator
      (simplexQuarterEnvelope 1) = simplexQuarterBoundaryEnvelope η := by
    funext z
    simp only [Set.indicator_apply, Set.mem_setOf_eq, simplexQuarterBoundaryEnvelope]
  exact heq ▸ h

theorem simplexPivotChart_has_small_coordinate {z : I → ℝ} {η : ℝ}
    (hs : ∃ j : Option I, simplexSideLength 1 z j < η) (p : Option I)
    (hp : simplexPivotLower I ≤ simplexSideLength 1 z p) (hη : η < simplexPivotLower I) :
    ∃ i : I, simplexPivotChart p z i < η := by
  obtain ⟨t, ht⟩ := hs
  cases p with
  | none =>
    cases t with
    | none => exact False.elim (by linarith)
    | some i => exact ⟨i, ht⟩
  | some k =>
    cases t with
    | none =>
      refine ⟨k, ?_⟩
      simpa only [simplexPivotChart_some, simplexChartSwap_pivot, simplexSideLength] using ht
    | some i =>
      by_cases hi : i = k
      · subst i
        exact False.elim (by linarith)
      · refine ⟨i, ?_⟩
        simpa only [simplexPivotChart_some, simplexChartSwap_other Finset.univ k 1 z hi,
          simplexSideLength] using ht

theorem simplexQuarterBoundaryEnvelope_le_boxSum (η : ℝ) (hη : η < simplexPivotLower I)
    (z : I → ℝ) :
    simplexQuarterBoundaryEnvelope η z ≤
      (simplexPivotLower I) ^ (-3 / 4 : ℝ) * simplexBoundaryBoxSum η z := by
  classical
  have hc : 0 ≤ (simplexPivotLower I) ^ (-3 / 4 : ℝ) :=
    Real.rpow_nonneg (simplexPivotLower_pos I).le _
  by_cases hs : ∃ j : Option I, simplexSideLength 1 z j < η
  · rw [simplexQuarterBoundaryEnvelope, if_pos hs]
    by_cases hz : ∀ j : Option I, 0 < simplexSideLength 1 z j
    · obtain ⟨p, hp⟩ := exists_simplexPivot z
      obtain ⟨i, hi⟩ := simplexPivotChart_has_small_coordinate hs p hp hη
      have hbox := simplexPositive_mem_unitBox (simplexPivotChart_positive p hz)
      have hsmall : ∀ j : I, simplexPivotChart p z j ∈
          Ioo (0 : ℝ) (Function.update (fun _ : I => (1 : ℝ)) i η j) := by
        intro j
        by_cases hj : j = i
        · subst j
          simpa using (show simplexPivotChart p z i ∈ Ioo (0 : ℝ) η from ⟨(hbox i).1, hi⟩)
        · simpa only [Function.update_of_ne hj] using hbox j
      have hb := simplexQuarterEnvelope_le_pivot hz p hp
      rw [boxQuarterKernel_of_mem _ hbox, ← boxQuarterKernel_of_mem _ hsmall] at hb
      refine hb.trans (mul_le_mul_of_nonneg_left ?_ hc)
      have hisum :
          boxQuarterKernel (Function.update (fun _ : I => (1 : ℝ)) i η) (simplexPivotChart p z) ≤
            ∑ j : I, boxQuarterKernel (Function.update (fun _ : I => (1 : ℝ)) j η)
              (simplexPivotChart p z) :=
        Finset.single_le_sum (fun j _ => boxQuarterKernel_nonneg
          (Function.update (fun _ : I => (1 : ℝ)) j η) (simplexPivotChart p z)) (Finset.mem_univ i)
      refine hisum.trans ?_
      exact Finset.single_le_sum
        (fun q _ => Finset.sum_nonneg (fun j _ => boxQuarterKernel_nonneg
          (Function.update (fun _ : I => (1 : ℝ)) j η) (simplexPivotChart q z))) (Finset.mem_univ p)
    · rw [simplexQuarterEnvelope, if_neg hz]
      exact mul_nonneg hc (simplexBoundaryBoxSum_nonneg η z)
  · rw [simplexQuarterBoundaryEnvelope, if_neg hs]
    exact mul_nonneg hc (simplexBoundaryBoxSum_nonneg η z)
omit [Fintype I] in

private theorem unitBoxUpdate_nonneg (i : I) {η : ℝ} (hη : 0 ≤ η) :
    ∀ j : I, 0 ≤ Function.update (fun _ : I => (1 : ℝ)) i η j := by
  intro j
  by_cases hj : j = i
  · subst j
    simpa using hη
  · simp only [Function.update_of_ne hj]
    norm_num

theorem integrable_boxQuarterKernel_pivotChart_update (p : Option I) (i : I)
    {η : ℝ} (hη : 0 ≤ η) :
    Integrable (fun z : I → ℝ =>
      boxQuarterKernel (Function.update (fun _ : I => (1 : ℝ)) i η) (simplexPivotChart p z)) :=
  (measurePreserving_simplexPivotChart p).integrable_comp_of_integrable
    (integrable_boxQuarterKernel _ (unitBoxUpdate_nonneg i hη))

theorem integrable_simplexBoundaryBoxSum {η : ℝ} (hη : 0 ≤ η) :
    Integrable (simplexBoundaryBoxSum (I := I) η) :=
  integrable_finsetSum Finset.univ (fun p _ => integrable_finsetSum Finset.univ
    (fun i _ => integrable_boxQuarterKernel_pivotChart_update p i hη))

theorem integral_boxQuarterKernel_pivotChart_update (p : Option I) (i : I)
    {η : ℝ} (hη : 0 ≤ η) :
    (∫ z : I → ℝ,
      boxQuarterKernel (Function.update (fun _ : I => (1 : ℝ)) i η) (simplexPivotChart p z)) =
      (4 : ℝ) ^ Fintype.card I * η ^ (1 / 4 : ℝ) := by
  rw [(measurePreserving_simplexPivotChart p).integral_comp
    (simplexPivotChartEquiv p).measurableEmbedding
    (boxQuarterKernel (Function.update (fun _ : I => (1 : ℝ)) i η))]
  rw [integral_boxQuarterKernel_update _ (fun _ => zero_le_one) i hη]
  simp only [Real.one_rpow, mul_one]
  calc
    (4 * η ^ (1 / 4 : ℝ)) * ∏ j ∈ Finset.univ.erase i, (4 : ℝ) =
        η ^ (1 / 4 : ℝ) * (4 * ∏ j ∈ Finset.univ.erase i, (4 : ℝ)) := by ring
    _ = η ^ (1 / 4 : ℝ) * ∏ _j : I, (4 : ℝ) := by
      rw [Finset.mul_prod_erase Finset.univ (fun _ : I => (4 : ℝ)) (Finset.mem_univ i)]
    _ = (4 : ℝ) ^ Fintype.card I * η ^ (1 / 4 : ℝ) := by simp [mul_comm]

theorem integral_simplexBoundaryBoxSum {η : ℝ} (hη : 0 ≤ η) :
    (∫ z : I → ℝ, simplexBoundaryBoxSum η z) =
      (Fintype.card (Option I) : ℝ) * (Fintype.card I : ℝ) * (4 : ℝ) ^ Fintype.card I *
        η ^ (1 / 4 : ℝ) := by
  have hp (p : Option I) :
      (∫ z : I → ℝ, ∑ i : I,
        boxQuarterKernel (Function.update (fun _ : I => (1 : ℝ)) i η) (simplexPivotChart p z)) =
        ∑ _i : I, (4 : ℝ) ^ Fintype.card I * η ^ (1 / 4 : ℝ) := by
    rw [integral_finsetSum Finset.univ
      (fun i _ => integrable_boxQuarterKernel_pivotChart_update p i hη)]
    apply Finset.sum_congr rfl
    intro i _
    exact integral_boxQuarterKernel_pivotChart_update p i hη
  unfold simplexBoundaryBoxSum
  rw [integral_finsetSum Finset.univ (fun p _ => integrable_finsetSum Finset.univ
    (fun i _ => integrable_boxQuarterKernel_pivotChart_update p i hη))]
  simp_rw [hp]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The genuine simplex boundary integral tends to zero at an explicit
fourth-root rate.  The dimension is allowed to be any finite cardinal. -/
theorem integral_simplexQuarterBoundaryEnvelope_le {η : ℝ}
    (hη : 0 ≤ η) (hη' : η < simplexPivotLower I) :
    (∫ z : I → ℝ, simplexQuarterBoundaryEnvelope η z) ≤
      ((simplexPivotLower I) ^ (-3 / 4 : ℝ) *
        (Fintype.card (Option I) : ℝ) * (Fintype.card I : ℝ) * (4 : ℝ) ^ Fintype.card I) *
          η ^ (1 / 4 : ℝ) := by
  have hm := (integrable_simplexBoundaryBoxSum (I := I) hη).const_mul
    ((simplexPivotLower I) ^ (-3 / 4 : ℝ))
  calc
    (∫ z : I → ℝ, simplexQuarterBoundaryEnvelope η z) ≤
        ∫ z : I → ℝ, (simplexPivotLower I) ^ (-3 / 4 : ℝ) * simplexBoundaryBoxSum η z :=
      integral_mono (integrable_simplexQuarterBoundaryEnvelope η) hm
        (simplexQuarterBoundaryEnvelope_le_boxSum η hη')
    _ = _ := by
      rw [integral_const_mul, integral_simplexBoundaryBoxSum hη]
      ring

end
end GinibreProducts.Estimates
