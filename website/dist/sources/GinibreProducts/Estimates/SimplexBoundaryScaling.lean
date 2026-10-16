import GinibreProducts.Estimates.SimplexScaling
import GinibreProducts.Estimates.PositivePowerBounds

/-! Absolute boundary widths and compact positive perimeter bounds for the
actual omitted-coordinate simplex envelope. -/

set_option autoImplicit false
open scoped BigOperators
open Set MeasureTheory

namespace GinibreProducts.Estimates
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def simplexEnvelopeBound (I : Type*) [Fintype I] : ℝ :=
  (simplexPivotLower I) ^ (-3 / 4 : ℝ) *
    (Fintype.card (Option I) : ℝ) * (4 : ℝ) ^ Fintype.card I

def simplexBoundaryBound (I : Type*) [Fintype I] : ℝ :=
  simplexEnvelopeBound I * (Fintype.card I : ℝ)

theorem simplexEnvelopeBound_nonneg (I : Type*) [Fintype I] : 0 ≤ simplexEnvelopeBound I := by
  dsimp [simplexEnvelopeBound]
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (simplexPivotLower_pos I).le _)
    (Nat.cast_nonneg _)) (pow_nonneg (by norm_num) _)

theorem simplexBoundaryBound_nonneg (I : Type*) [Fintype I] : 0 ≤ simplexBoundaryBound I :=
  mul_nonneg (simplexEnvelopeBound_nonneg I) (Nat.cast_nonneg _)

def simplexQuarterClosedBoundaryEnvelope (L η : ℝ) (z : I → ℝ) : ℝ := by
  classical
  exact if ∃ j : Option I, simplexSideLength L z j ≤ η then simplexQuarterEnvelope L z else 0

omit [DecidableEq I] in

theorem measurableSet_simplexClosedSmallSide (L η : ℝ) :
    MeasurableSet {z : I → ℝ | ∃ j : Option I, simplexSideLength L z j ≤ η} := by
  have heq : {z : I → ℝ | ∃ j : Option I, simplexSideLength L z j ≤ η} =
      ⋃ j : Option I, {z : I → ℝ | simplexSideLength L z j ≤ η} := by
    ext z
    simp
  rw [heq]
  exact MeasurableSet.iUnion (fun j =>
    measurableSet_le (continuous_simplexSideLength L j).measurable measurable_const)

theorem integrable_simplexQuarterClosedBoundaryEnvelope {L : ℝ} (hL : 0 < L) (η : ℝ) :
    Integrable (simplexQuarterClosedBoundaryEnvelope (I := I) L η) := by
  classical
  have h := (integrable_simplexQuarterEnvelope_of_pos (I := I) hL).indicator
    (measurableSet_simplexClosedSmallSide (I := I) L η)
  have heq : {z : I → ℝ | ∃ j : Option I, simplexSideLength L z j ≤ η}.indicator
      (simplexQuarterEnvelope L) = simplexQuarterClosedBoundaryEnvelope L η := by
    funext z
    simp only [Set.indicator_apply, Set.mem_setOf_eq, simplexQuarterClosedBoundaryEnvelope]
  exact heq ▸ h

omit [DecidableEq I] in

theorem simplexQuarterBoundaryEnvelope_nonneg (η : ℝ) (z : I → ℝ) :
    0 ≤ simplexQuarterBoundaryEnvelope η z := by
  classical
  unfold simplexQuarterBoundaryEnvelope
  split_ifs
  · exact simplexQuarterEnvelope_nonneg _ _
  · exact le_rfl

omit [DecidableEq I] in

theorem simplexQuarterClosedBoundaryEnvelope_nonneg (L η : ℝ) (z : I → ℝ) :
    0 ≤ simplexQuarterClosedBoundaryEnvelope L η z := by
  classical
  unfold simplexQuarterClosedBoundaryEnvelope
  split_ifs
  · exact simplexQuarterEnvelope_nonneg _ _
  · exact le_rfl
omit [DecidableEq I] in

theorem simplexQuarterClosedBoundaryEnvelope_eq_zero_of_nonpos (L : ℝ) {η : ℝ}
    (hη : η ≤ 0) : simplexQuarterClosedBoundaryEnvelope (I := I) L η = 0 := by
  classical
  funext z
  by_cases hz : ∀ j : Option I, 0 < simplexSideLength L z j
  · have hs : ¬ ∃ j : Option I, simplexSideLength L z j ≤ η := by
      rintro ⟨j, hj⟩
      exact not_le_of_gt (hz j) (hj.trans hη)
    simp only [simplexQuarterClosedBoundaryEnvelope, if_neg hs, Pi.zero_apply]
  · simp only [simplexQuarterClosedBoundaryEnvelope, simplexQuarterEnvelope, if_neg hz,
      ite_self, Pi.zero_apply]

omit [DecidableEq I] in

theorem simplexQuarterClosedBoundaryEnvelope_le_scaledOpen {L η : ℝ}
    (hL : 0 < L) (hη : 0 < η) (z : I → ℝ) :
    simplexQuarterClosedBoundaryEnvelope L η z ≤
      L ^ simplexQuarterHomogeneity I *
        simplexQuarterBoundaryEnvelope (2 * η / L) (L⁻¹ • z) := by
  classical
  have hside (j : Option I) :
      simplexSideLength L z j = L * simplexSideLength 1 (L⁻¹ • z) j := by
    have h := simplexSideLength_smul L (L⁻¹ • z) j
    simpa only [smul_smul, mul_inv_cancel₀ hL.ne', one_smul] using h
  by_cases hs : ∃ j : Option I, simplexSideLength L z j ≤ η
  · obtain ⟨j, hj⟩ := hs
    have ht : simplexSideLength 1 (L⁻¹ • z) j < 2 * η / L := by
      apply (lt_div_iff₀ hL).mpr
      rw [hside j] at hj
      nlinarith
    have hsmall : ∃ j : Option I, simplexSideLength 1 (L⁻¹ • z) j < 2 * η / L := ⟨j, ht⟩
    rw [simplexQuarterClosedBoundaryEnvelope, if_pos ⟨j, hj⟩,
      simplexQuarterBoundaryEnvelope, if_pos hsmall, simplexQuarterEnvelope_eq_unit hL]
  · rw [simplexQuarterClosedBoundaryEnvelope, if_neg hs]
    exact mul_nonneg (Real.rpow_nonneg hL.le _)
      (simplexQuarterBoundaryEnvelope_nonneg _ _)

theorem integral_simplexQuarterClosedBoundaryEnvelope_le {L η : ℝ}
    (hL : 0 < L) (hη : 0 ≤ η) (hsmall : 2 * η / L < simplexPivotLower I) :
    (∫ z : I → ℝ, simplexQuarterClosedBoundaryEnvelope L η z) ≤
      L ^ ((Fintype.card I : ℝ) / 4 - 3 / 4) *
        (simplexBoundaryBound I * (2 * η / L) ^ (1 / 4 : ℝ)) := by
  by_cases heq : η = 0
  · subst η
    rw [simplexQuarterClosedBoundaryEnvelope_eq_zero_of_nonpos L le_rfl]
    simp
  · have hηpos : 0 < η := lt_of_le_of_ne hη (Ne.symm heq)
    have hscaled := ((integrable_simplexQuarterBoundaryEnvelope (I := I) (2 * η / L)).comp_smul
      (inv_ne_zero hL.ne')).const_mul (L ^ simplexQuarterHomogeneity I)
    have hunit := integral_simplexQuarterBoundaryEnvelope_le (I := I)
      (div_nonneg (mul_nonneg (by norm_num) hη) hL.le) hsmall
    have hunit' : (∫ z : I → ℝ, simplexQuarterBoundaryEnvelope (2 * η / L) z) ≤
        simplexBoundaryBound I * (2 * η / L) ^ (1 / 4 : ℝ) := by
      dsimp [simplexBoundaryBound, simplexEnvelopeBound]
      nlinarith [hunit]
    calc
      (∫ z : I → ℝ, simplexQuarterClosedBoundaryEnvelope L η z) ≤
          ∫ z : I → ℝ, L ^ simplexQuarterHomogeneity I *
            simplexQuarterBoundaryEnvelope (2 * η / L) (L⁻¹ • z) :=
        integral_mono (integrable_simplexQuarterClosedBoundaryEnvelope hL η) hscaled
          (simplexQuarterClosedBoundaryEnvelope_le_scaledOpen hL hηpos)
      _ = L ^ ((Fintype.card I : ℝ) / 4 - 3 / 4) *
          ∫ z : I → ℝ, simplexQuarterBoundaryEnvelope (2 * η / L) z :=
        integral_simplexHomogeneousPullback _ hL
      _ ≤ _ := mul_le_mul_of_nonneg_left hunit' (Real.rpow_nonneg hL.le _)

end
end GinibreProducts.Estimates
