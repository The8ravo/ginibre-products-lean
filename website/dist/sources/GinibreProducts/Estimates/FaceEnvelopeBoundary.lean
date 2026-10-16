import GinibreProducts.Estimates.FaceEnvelope
import GinibreProducts.Estimates.SimplexBoundaryScaling
import GinibreProducts.Estimates.GraphIntegralTopology

/-! The actual product-face boundary has uniformly small integral on every
compact positive perimeter window.  Faces with no free side are included. -/

set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace GinibreProducts.Estimates
noncomputable section

variable {Face : Type*} [Fintype Face] [DecidableEq Face]

def sidePowerBoundaryEnvelope (d : Face → ℕ) (x : Face → ℝ)
    (η : ℝ) (z : FreeSide d → ℝ) : ℝ := by
  classical
  exact if ∃ σ : FaceSide d, sideLength d x z σ ≤ η then sidePowerEnvelope d x z else 0

omit [DecidableEq Face] in

theorem measurableSet_sideLength_small (d : Face → ℕ) (x : Face → ℝ) (η : ℝ) :
    MeasurableSet {z : FreeSide d → ℝ | ∃ σ : FaceSide d, sideLength d x z σ ≤ η} := by
  have heq : {z : FreeSide d → ℝ | ∃ σ : FaceSide d, sideLength d x z σ ≤ η} =
      ⋃ σ : FaceSide d, {z : FreeSide d → ℝ | sideLength d x z σ ≤ η} := by
    ext z
    simp
  rw [heq]
  exact MeasurableSet.iUnion (fun σ =>
    measurableSet_le (continuous_sideLength d x σ).measurable measurable_const)

omit [DecidableEq Face] in

theorem integrable_sidePowerBoundaryEnvelope (d : Face → ℕ) (x : Face → ℝ)
    (hx : ∀ f, 0 < x f) (η : ℝ) :
    Integrable (sidePowerBoundaryEnvelope d x η) := by
  classical
  have h := (integrable_sidePowerEnvelope d x hx).indicator
    (measurableSet_sideLength_small d x η)
  have heq : {z : FreeSide d → ℝ | ∃ σ : FaceSide d, sideLength d x z σ ≤ η}.indicator
      (sidePowerEnvelope d x) = sidePowerBoundaryEnvelope d x η := by
    funext z
    simp only [Set.indicator_apply, Set.mem_setOf_eq, sidePowerBoundaryEnvelope]
  exact heq ▸ h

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
  · have heq : markedFaceBoundaryFactor d x η k f =
        simplexQuarterClosedBoundaryEnvelope (x f) η := by
      funext w
      simp [markedFaceBoundaryFactor, hf]
    rw [heq]
    exact integrable_simplexQuarterClosedBoundaryEnvelope (I := Fin (d f)) (hx f) η
  · have heq : markedFaceBoundaryFactor d x η k f =
        simplexQuarterEnvelope (x f) := by
      funext w
      simp [markedFaceBoundaryFactor, hf]
    rw [heq]
    exact integrable_simplexQuarterEnvelope_of_pos (I := Fin (d f)) (hx f)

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

/-- A single constant bounds both the full simplex envelope and its closed
boundary envelope, after extracting the fourth root of the boundary width. -/
theorem exists_uniform_simplexEnvelope_bounds (I : Type*) [Fintype I] [DecidableEq I]
    (ε M : ℝ) (hε : 0 < ε) (_hεM : ε ≤ M) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ L : ℝ, ε ≤ L → L ≤ M →
      (∫ z : I → ℝ, simplexQuarterEnvelope L z) ≤ U ∧
      ∀ η : ℝ, 0 ≤ η → 2 * η / L < simplexPivotLower I →
        (∫ z : I → ℝ, simplexQuarterClosedBoundaryEnvelope L η z) ≤
          U * η ^ (1 / 4 : ℝ) := by
  let e : ℝ := (Fintype.card I : ℝ) / 4 - 3 / 4
  let P : ℝ := max (ε ^ e) (M ^ e)
  let Q : ℝ := 2 * ε ^ (-(1 / 4 : ℝ))
  have hP : 0 ≤ P := (Real.rpow_nonneg hε.le e).trans (le_max_left _ _)
  have hQ : 0 ≤ Q := mul_nonneg (by norm_num) (Real.rpow_nonneg hε.le _)
  have hA := simplexEnvelopeBound_nonneg I
  have hB := simplexBoundaryBound_nonneg I
  refine ⟨P * (simplexEnvelopeBound I + simplexBoundaryBound I * Q),
    mul_nonneg hP (add_nonneg hA (mul_nonneg hB hQ)), ?_⟩
  intro L hL hLM
  have hLpos : 0 < L := hε.trans_le hL
  have hpow : L ^ e ≤ P := rpow_le_max_endpoints e hε hL hLM
  constructor
  · calc
      _ ≤ L ^ e * simplexEnvelopeBound I := integral_simplexQuarterEnvelope_of_pos_le hLpos
      _ ≤ P * simplexEnvelopeBound I := mul_le_mul_of_nonneg_right hpow hA
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hB hQ)) hP
  · intro η hη hsmall
    have hηpow : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hη _
    calc
      _ ≤ L ^ e * (simplexBoundaryBound I * (2 * η / L) ^ (1 / 4 : ℝ)) :=
        integral_simplexQuarterClosedBoundaryEnvelope_le hLpos hη hsmall
      _ ≤ P * (simplexBoundaryBound I * (Q * η ^ (1 / 4 : ℝ))) :=
        mul_le_mul hpow
          (mul_le_mul_of_nonneg_left (quarter_div_le_uniform hε hL hη) hB)
          (mul_nonneg hB (Real.rpow_nonneg (by positivity) _)) hP
      _ ≤ (P * (simplexEnvelopeBound I + simplexBoundaryBound I * Q)) * η ^ (1 / 4 : ℝ) := by
        have h : (P * (simplexBoundaryBound I * Q)) * η ^ (1 / 4 : ℝ) ≤
            (P * (simplexEnvelopeBound I + simplexBoundaryBound I * Q)) * η ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) hP) hηpow
        convert h using 1 ; ring

/-- Uniform control of the genuine face-boundary integral, including one-side
faces and the empty family of faces. -/
theorem exists_uniform_sidePowerBoundary_bound (d : Face → ℕ)
    (ε M : ℝ) (hε : 0 < ε) (hεM : ε ≤ M) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
      ∀ x : Face → ℝ, (∀ f, ε ≤ x f ∧ x f ≤ M) →
        ∀ η : ℝ, 0 < η → η ≤ δ →
          (∫ z, sidePowerBoundaryEnvelope d x η z) ≤ C * η ^ (1 / 4 : ℝ) := by
  classical
  choose U hU hbounds using fun f : Face =>
    exists_uniform_simplexEnvelope_bounds (Fin (d f)) ε M hε hεM
  let D : ℝ := 1 + ∑ f, (d f : ℝ)
  have hD : 0 < D := by
    dsimp [D]
    positivity
  have hdim (f : Face) : (d f : ℝ) + 1 ≤ D := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun f : Face => (d f : ℝ))
      (fun f _ => Nat.cast_nonneg (d f)) (Finset.mem_univ f)
    dsimp [D]
    linarith
  refine ⟨(Fintype.card Face : ℝ) * ∏ f, U f, ε / (4 * D),
    mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg (fun f _ => hU f)),
    div_pos hε (mul_pos (by norm_num) hD), ?_⟩
  intro x hx η hη hηδ
  have hxpos : ∀ f, 0 < x f := fun f => hε.trans_le (hx f).1
  have hsmall (f : Face) : 2 * η / x f < simplexPivotLower (Fin (d f)) := by
    simpa only [simplexPivotLower, Fintype.card_fin] using
      small_cutoff_div_lt_pivot hε (hx f).1 hD
        (by positivity : 0 < (d f : ℝ) + 1) (hdim f) hη.le hηδ
  have hfactor (k f : Face) :
      (∫ w : Fin (d f) → ℝ, markedFaceBoundaryFactor d x η k f w) ≤
        U f * (if f = k then η ^ (1 / 4 : ℝ) else 1) := by
    by_cases hf : f = k
    · simp only [markedFaceBoundaryFactor, if_pos hf]
      exact (hbounds f (x f) (hx f).1 (hx f).2).2 η hη.le (hsmall f)
    · simp only [markedFaceBoundaryFactor, if_neg hf, mul_one]
      exact (hbounds f (x f) (hx f).1 (hx f).2).1
  have hmarked (k : Face) :
      (∫ z, markedFaceBoundaryEnvelope d x η k z) ≤
        (∏ f, U f) * η ^ (1 / 4 : ℝ) := by
    rw [integral_markedFaceBoundaryEnvelope]
    calc
      _ ≤ ∏ f, U f * (if f = k then η ^ (1 / 4 : ℝ) else 1) :=
        Finset.prod_le_prod
          (fun f _ => integral_nonneg (markedFaceBoundaryFactor_nonneg d x η k f))
          (fun f _ => hfactor k f)
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  have hsum := integral_mono (integrable_sidePowerBoundaryEnvelope d x hxpos η)
    (integrable_finsetSum Finset.univ (fun k _ => integrable_markedFaceBoundaryEnvelope d x hxpos η k))
    (sidePowerBoundaryEnvelope_le_sum d x η)
  calc
    _ ≤ ∫ z, ∑ k, markedFaceBoundaryEnvelope d x η k z := hsum
    _ = ∑ k, ∫ z, markedFaceBoundaryEnvelope d x η k z :=
      integral_finsetSum Finset.univ (fun k _ => integrable_markedFaceBoundaryEnvelope d x hxpos η k)
    _ ≤ ∑ _k : Face, (∏ f, U f) * η ^ (1 / 4 : ℝ) :=
      Finset.sum_le_sum (fun k _ => hmarked k)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end
end GinibreProducts.Estimates
