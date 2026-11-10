import GinibreProducts.Estimates.FaceEnvelope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp

/-! The actual product-face boundary has uniformly small integral on every
compact positive perimeter window.  Faces with no free side are included. -/

set_option autoImplicit false
open scoped BigOperators Topology
open Filter MeasureTheory

namespace GinibreProducts.Estimates
noncomputable section

section SimplexBoundary

variable {I : Type*} [Fintype I]

private def simplexQuarterClosedBoundaryEnvelope (L η : ℝ) (z : I → ℝ) : ℝ := by
  classical
  exact if ∃ j : Option I, simplexSideLength L z j ≤ η then simplexQuarterEnvelope L z else 0

private theorem simplexQuarterClosedBoundaryEnvelope_nonneg (L η : ℝ) (z : I → ℝ) :
    0 ≤ simplexQuarterClosedBoundaryEnvelope L η z := by
  unfold simplexQuarterClosedBoundaryEnvelope
  split_ifs
  · exact simplexQuarterEnvelope_nonneg L z
  · exact le_rfl

private theorem integrable_simplexQuarterClosedBoundaryEnvelope [DecidableEq I]
    {L : ℝ} (hL : 0 < L) (η : ℝ) :
    Integrable (simplexQuarterClosedBoundaryEnvelope (I := I) L η) := by
  classical
  have hs : MeasurableSet {z : I → ℝ | ∃ j : Option I, simplexSideLength L z j ≤ η} := by
    rw [Set.setOf_exists]
    exact MeasurableSet.iUnion fun j =>
      measurableSet_le (continuous_simplexSideLength L j).measurable measurable_const
  refine ((integrable_simplexQuarterEnvelope_of_pos (I := I) hL).indicator hs).congr ?_
  exact Eventually.of_forall fun z => by
    simp only [Set.indicator_apply, Set.mem_setOf_eq, simplexQuarterClosedBoundaryEnvelope]

private theorem integral_closedBoundary_scaling {L η : ℝ} (hL : 0 < L) :
    (∫ z : I → ℝ, simplexQuarterClosedBoundaryEnvelope L η z) =
      L ^ ((Fintype.card I : ℝ) / 4 - 3 / 4) *
        ∫ z : I → ℝ, simplexQuarterClosedBoundaryEnvelope 1 (η / L) z := by
  classical
  have hscaled (z : I → ℝ) :
      simplexQuarterClosedBoundaryEnvelope L η (L • z) =
        L ^ simplexQuarterHomogeneity I * simplexQuarterClosedBoundaryEnvelope 1 (η / L) z := by
    have hsmall : (∃ j : Option I, simplexSideLength L (L • z) j ≤ η) ↔
        ∃ j : Option I, simplexSideLength 1 z j ≤ η / L := by
      simp only [simplexSideLength_smul, le_div_iff₀ hL, mul_comm L]
    by_cases h : ∃ j : Option I, simplexSideLength 1 z j ≤ η / L
    · simp only [simplexQuarterClosedBoundaryEnvelope, hsmall, if_pos h, simplexQuarterEnvelope_smul hL]
    · simp only [simplexQuarterClosedBoundaryEnvelope, hsmall, if_neg h, mul_zero]
  have hfun : (simplexQuarterClosedBoundaryEnvelope (I := I) L η) =
      fun z => L ^ simplexQuarterHomogeneity I *
        simplexQuarterClosedBoundaryEnvelope 1 (η / L) (L⁻¹ • z) :=
    funext fun z => by simpa only [smul_smul, mul_inv_cancel₀ hL.ne', one_smul] using hscaled (L⁻¹ • z)
  rw [hfun]
  exact integral_simplexHomogeneousPullback _ hL

private theorem closedBoundary_mono (L : ℝ) {η η' : ℝ} (hη : η ≤ η') (z : I → ℝ) :
    simplexQuarterClosedBoundaryEnvelope L η z ≤ simplexQuarterClosedBoundaryEnvelope L η' z := by
  classical
  by_cases h : ∃ j : Option I, simplexSideLength L z j ≤ η
  · have h' : ∃ j : Option I, simplexSideLength L z j ≤ η' := by
      obtain ⟨j, hj⟩ := h
      exact ⟨j, hj.trans hη⟩
    simp [simplexQuarterClosedBoundaryEnvelope, h, h']
  · rw [simplexQuarterClosedBoundaryEnvelope, if_neg h]
    exact simplexQuarterClosedBoundaryEnvelope_nonneg _ _ _

/-- The boundary restriction converges pointwise to zero because the envelope
vanishes wherever a side is nonpositive. -/
private theorem tendsto_integral_closedBoundary [DecidableEq I] :
    Tendsto (fun η : ℝ => ∫ z : I → ℝ, simplexQuarterClosedBoundaryEnvelope 1 η z)
      (𝓝 0) (𝓝 0) := by
  suffices Tendsto (fun η : ℝ => ∫ z : I → ℝ, simplexQuarterClosedBoundaryEnvelope 1 η z)
      (𝓝 0) (𝓝 (∫ _z : I → ℝ, (0 : ℝ))) by simpa using this
  refine tendsto_integral_filter_of_dominated_convergence (simplexQuarterEnvelope 1)
    (Eventually.of_forall fun η => (integrable_simplexQuarterClosedBoundaryEnvelope one_pos η).aestronglyMeasurable)
    (Eventually.of_forall fun η => Eventually.of_forall fun z => ?_)
    integrable_simplexQuarterEnvelope (Eventually.of_forall fun z => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (simplexQuarterClosedBoundaryEnvelope_nonneg _ _ _)]
    unfold simplexQuarterClosedBoundaryEnvelope
    split_ifs
    · exact le_rfl
    · exact simplexQuarterEnvelope_nonneg _ _
  · classical
    apply tendsto_const_nhds.congr'
    by_cases hz : ∀ j : Option I, 0 < simplexSideLength 1 z j
    · have hs : ∀ᶠ η : ℝ in 𝓝 0, ∀ j : Option I, η < simplexSideLength 1 z j :=
        eventually_all.mpr fun j => Iio_mem_nhds (hz j)
      filter_upwards [hs] with η hη
      have hn : ¬ ∃ j : Option I, simplexSideLength 1 z j ≤ η := by
        rintro ⟨j, hj⟩
        exact (hη j).not_ge hj
      simp [simplexQuarterClosedBoundaryEnvelope, hn]
    · exact Eventually.of_forall fun η => by
        simp [simplexQuarterClosedBoundaryEnvelope, simplexQuarterEnvelope, hz]

end SimplexBoundary

variable {Face : Type*} [Fintype Face] [DecidableEq Face]

omit [Fintype Face] [DecidableEq Face] in

private theorem continuous_sideLength (d : Face → ℕ) (x : Face → ℝ) (σ : FaceSide d) :
    Continuous (fun z : FreeSide d → ℝ => sideLength d x z σ) := by
  rcases σ with ⟨f, i⟩
  cases i <;> simp only [sideLength] <;> fun_prop

def sidePowerBoundaryEnvelope (d : Face → ℕ) (x : Face → ℝ)
    (η : ℝ) (z : FreeSide d → ℝ) : ℝ := by
  classical
  exact if ∃ σ : FaceSide d, sideLength d x z σ ≤ η then sidePowerEnvelope d x z else 0

omit [DecidableEq Face] in

theorem measurableSet_sideLength_small (d : Face → ℕ) (x : Face → ℝ) (η : ℝ) :
    MeasurableSet {z : FreeSide d → ℝ | ∃ σ : FaceSide d, sideLength d x z σ ≤ η} := by
  rw [Set.setOf_exists]
  exact MeasurableSet.iUnion fun σ =>
    measurableSet_le (continuous_sideLength d x σ).measurable measurable_const

omit [DecidableEq Face] in
theorem integrable_sidePowerBoundaryEnvelope (d : Face → ℕ) (x : Face → ℝ)
    (hx : ∀ f, 0 < x f) (η : ℝ) :
    Integrable (sidePowerBoundaryEnvelope d x η) := by
  classical
  refine ((integrable_sidePowerEnvelope d x hx).indicator
    (measurableSet_sideLength_small d x η)).congr ?_
  exact Filter.Eventually.of_forall (fun z => by
    simp only [Set.indicator_apply, Set.mem_setOf_eq, sidePowerBoundaryEnvelope])

def markedFaceBoundaryFactor (d : Face → ℕ) (x : Face → ℝ) (η : ℝ)
    (k f : Face) (w : Fin (d f) → ℝ) : ℝ := by
  classical
  exact if f = k then simplexQuarterClosedBoundaryEnvelope (x f) η w
    else simplexQuarterEnvelope (x f) w

def markedFaceBoundaryEnvelope (d : Face → ℕ) (x : Face → ℝ) (η : ℝ)
    (k : Face) (z : FreeSide d → ℝ) : ℝ :=
  ∏ f, markedFaceBoundaryFactor d x η k f (fun i => z ⟨f, i⟩)
omit [Fintype Face] in

theorem markedFaceBoundaryFactor_nonneg (d : Face → ℕ) (x : Face → ℝ) (η : ℝ)
    (k f : Face) (w : Fin (d f) → ℝ) :
    0 ≤ markedFaceBoundaryFactor d x η k f w := by
  unfold markedFaceBoundaryFactor
  split_ifs
  · exact simplexQuarterClosedBoundaryEnvelope_nonneg _ _ _
  · exact simplexQuarterEnvelope_nonneg _ _
omit [Fintype Face] in

theorem integrable_markedFaceBoundaryFactor (d : Face → ℕ) (x : Face → ℝ)
    (hx : ∀ f, 0 < x f) (η : ℝ) (k f : Face) :
    Integrable (markedFaceBoundaryFactor d x η k f) := by
  classical
  by_cases hf : f = k
  · exact (integrable_simplexQuarterClosedBoundaryEnvelope (I := Fin (d f)) (hx f) η).congr
      (Filter.Eventually.of_forall fun w => by simp only [markedFaceBoundaryFactor, if_pos hf])
  · exact (integrable_simplexQuarterEnvelope_of_pos (I := Fin (d f)) (hx f)).congr
      (Filter.Eventually.of_forall fun w => by simp only [markedFaceBoundaryFactor, if_neg hf])

theorem integrable_markedFaceBoundaryEnvelope (d : Face → ℕ) (x : Face → ℝ)
    (hx : ∀ f, 0 < x f) (η : ℝ) (k : Face) :
    Integrable (markedFaceBoundaryEnvelope d x η k) := by
  have hprod : Integrable (fun w : (f : Face) → Fin (d f) → ℝ =>
      ∏ f, markedFaceBoundaryFactor d x η k f (w f)) :=
    Integrable.fintype_prod_dep (fun f => integrable_markedFaceBoundaryFactor d x hx η k f)
  exact (measurePreserving_piCurry (ι := Face) (κ := fun f => Fin (d f))).integrable_comp_of_integrable
    hprod

theorem integral_markedFaceBoundaryEnvelope (d : Face → ℕ) (x : Face → ℝ)
    (η : ℝ) (k : Face) :
    (∫ z, markedFaceBoundaryEnvelope d x η k z) =
      ∏ f, ∫ w : Fin (d f) → ℝ, markedFaceBoundaryFactor d x η k f w := by
  calc
    (∫ z, markedFaceBoundaryEnvelope d x η k z) =
        ∫ w : (f : Face) → Fin (d f) → ℝ, ∏ f, markedFaceBoundaryFactor d x η k f (w f) :=
      (measurePreserving_piCurry (ι := Face) (κ := fun f => Fin (d f))).integral_comp'
        (fun w : (f : Face) → Fin (d f) → ℝ => ∏ f, markedFaceBoundaryFactor d x η k f (w f))
    _ = _ := integral_fintype_prod_volume_eq_prod _

theorem sidePowerBoundaryEnvelope_le_sum (d : Face → ℕ) (x : Face → ℝ)
    (η : ℝ) (z : FreeSide d → ℝ) :
    sidePowerBoundaryEnvelope d x η z ≤ ∑ k, markedFaceBoundaryEnvelope d x η k z := by
  classical
  have hn (k : Face) : 0 ≤ markedFaceBoundaryEnvelope d x η k z :=
    Finset.prod_nonneg (fun f _ => markedFaceBoundaryFactor_nonneg d x η k f _)
  by_cases hs : ∃ σ : FaceSide d, sideLength d x z σ ≤ η
  · obtain ⟨⟨k, j⟩, hj⟩ := hs
    have hsmall : ∃ j : Option (Fin (d k)),
        simplexSideLength (x k) (fun i => z ⟨k, i⟩) j ≤ η :=
      ⟨j, by simpa only [sideLength_eq_simplexSideLength] using hj⟩
    have heq : markedFaceBoundaryEnvelope d x η k z = sidePowerEnvelope d x z := by
      rw [sidePowerEnvelope_eq_prod_simplexQuarterEnvelope]
      apply Finset.prod_congr rfl
      intro f _
      by_cases hf : f = k
      · subst f
        simp [markedFaceBoundaryFactor, simplexQuarterClosedBoundaryEnvelope, hsmall]
      · simp only [markedFaceBoundaryFactor, if_neg hf]
    rw [sidePowerBoundaryEnvelope, if_pos ⟨⟨k, j⟩, hj⟩, ← heq]
    exact Finset.single_le_sum (fun k _ => hn k) (Finset.mem_univ k)
  · rw [sidePowerBoundaryEnvelope, if_neg hs]
    exact Finset.sum_nonneg (fun k _ => hn k)

/-- On a compact positive perimeter window, facewise rescaling bounds the
boundary integral by finitely many unit-simplex boundary integrals. -/
theorem eventually_uniform_sidePowerBoundary_small (d : Face → ℕ)
    (ε M : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ η in 𝓝 (0 : ℝ), ∀ x : Face → ℝ, (∀ f, ε ≤ x f ∧ x f ≤ M) → 0 ≤ η →
      (∫ z, sidePowerBoundaryEnvelope d x η z) < δ := by
  classical
  let e (f : Face) : ℝ := (d f : ℝ) / 4 - 3 / 4
  let P (f : Face) : ℝ := max (ε ^ e f) (M ^ e f)
  let U (f : Face) : ℝ := ∫ z : Fin (d f) → ℝ, simplexQuarterEnvelope 1 z
  let C (f : Face) : ℝ := P f * (1 + U f)
  let B (f : Face) (η : ℝ) : ℝ :=
    ∫ z : Fin (d f) → ℝ, simplexQuarterClosedBoundaryEnvelope 1 (η / ε) z
  have hP (f : Face) : 0 ≤ P f := (Real.rpow_nonneg hε.le _).trans (le_max_left _ _)
  have hU (f : Face) : 0 ≤ U f := integral_nonneg (simplexQuarterEnvelope_nonneg _)
  have hB (f : Face) (η : ℝ) : 0 ≤ B f η :=
    integral_nonneg (simplexQuarterClosedBoundaryEnvelope_nonneg _ _)
  have ht (f : Face) : Tendsto (B f) (𝓝 0) (𝓝 0) :=
    (tendsto_integral_closedBoundary (I := Fin (d f))).comp
      (by simpa only [zero_div, id_eq] using (tendsto_id : Tendsto (fun η : ℝ => η) (𝓝 0) (𝓝 0)).div_const ε)
  have ht' : Tendsto (fun η => (∏ f, C f) * ∑ f, B f η) (𝓝 0) (𝓝 0) := by
    simpa only [Finset.sum_const_zero, mul_zero] using
      (tendsto_finsetSum Finset.univ (fun f _ => ht f)).const_mul (∏ f, C f)
  filter_upwards [ht'.eventually (Iio_mem_nhds hδ)] with η hsmall x hx hη
  have hpos (f : Face) := hε.trans_le (hx f).1
  have hpow (f : Face) : x f ^ e f ≤ P f := by
    rcases le_total 0 (e f) with he | he
    · exact (Real.rpow_le_rpow (hpos f).le (hx f).2 he).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hε (hx f).1 he).trans (le_max_left _ _)
  have hfactor (k f : Face) :
      (∫ w : Fin (d f) → ℝ, markedFaceBoundaryFactor d x η k f w) ≤
        C f * (if f = k then B f η else 1) := by
    by_cases hf : f = k
    · simp only [markedFaceBoundaryFactor, if_pos hf]
      rw [integral_closedBoundary_scaling (hpos f), Fintype.card_fin]
      have hwidth : η / x f ≤ η / ε := div_le_div_of_nonneg_left hη hε (hx f).1
      have hb : (∫ z : Fin (d f) → ℝ, simplexQuarterClosedBoundaryEnvelope 1 (η / x f) z) ≤ B f η :=
        integral_mono (integrable_simplexQuarterClosedBoundaryEnvelope one_pos _)
          (integrable_simplexQuarterClosedBoundaryEnvelope one_pos _) (closedBoundary_mono 1 hwidth)
      exact mul_le_mul ((hpow f).trans (le_mul_of_one_le_right (hP f) (by linarith [hU f])))
        hb (integral_nonneg (simplexQuarterClosedBoundaryEnvelope_nonneg _ _))
        (mul_nonneg (hP f) (by linarith [hU f]))
    · simp only [markedFaceBoundaryFactor, if_neg hf, mul_one]
      rw [integral_simplexQuarterEnvelope_scaling (hpos f), Fintype.card_fin]
      exact (mul_le_mul_of_nonneg_right (hpow f) (hU f)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (hP f))
  have hmarked (k : Face) :
      (∫ z, markedFaceBoundaryEnvelope d x η k z) ≤ (∏ f, C f) * B k η := by
    rw [integral_markedFaceBoundaryEnvelope]
    calc
      _ ≤ ∏ f, C f * (if f = k then B f η else 1) :=
        Finset.prod_le_prod (fun f _ => integral_nonneg (markedFaceBoundaryFactor_nonneg d x η k f))
          (fun f _ => hfactor k f)
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  calc
    _ ≤ ∫ z, ∑ k, markedFaceBoundaryEnvelope d x η k z :=
      integral_mono (integrable_sidePowerBoundaryEnvelope d x hpos η)
        (integrable_finsetSum Finset.univ (fun k _ => integrable_markedFaceBoundaryEnvelope d x hpos η k))
        (sidePowerBoundaryEnvelope_le_sum d x η)
    _ = ∑ k, ∫ z, markedFaceBoundaryEnvelope d x η k z :=
      integral_finsetSum Finset.univ (fun k _ => integrable_markedFaceBoundaryEnvelope d x hpos η k)
    _ ≤ ∑ k : Face, (∏ f, C f) * B k η := Finset.sum_le_sum (fun k _ => hmarked k)
    _ < δ := by rw [← Finset.mul_sum]; exact hsmall

end
end GinibreProducts.Estimates
