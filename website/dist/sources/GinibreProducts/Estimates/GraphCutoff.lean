import GinibreProducts.Estimates.GraphIntegralTopology
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Continuous cutoffs for moving graph fibers

Each side length is cut off continuously between `η` and `2 * η`.  Clipping
the denominator keeps the kernel continuous on the whole coordinate space.
A nonnegative edge regularization is included as a genuine varying parameter.
-/

set_option autoImplicit false
open scoped BigOperators NNReal
open MeasureTheory

namespace GinibreProducts.Estimates
noncomputable section

/-- A continuous ramp which is zero through `η` and one from `2 * η`. -/
def sideCutoff (η t : ℝ) : ℝ := max 0 (min 1 (t / η - 1))

theorem continuous_sideCutoff (η : ℝ) : Continuous (sideCutoff η) :=
  continuous_const.max
    (continuous_const.min ((continuous_id.div_const η).sub continuous_const))

theorem sideCutoff_nonneg (η t : ℝ) : 0 ≤ sideCutoff η t := le_max_left _ _

theorem sideCutoff_le_one (η t : ℝ) : sideCutoff η t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem sideCutoff_eq_zero {η t : ℝ} (hη : 0 < η) (ht : t ≤ η) :
    sideCutoff η t = 0 := by
  have hd : t / η ≤ 1 := (div_le_one hη).mpr ht
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem sideCutoff_eq_one {η t : ℝ} (hη : 0 < η) (ht : 2 * η ≤ t) :
    sideCutoff η t = 1 := by
  have hd : (2 : ℝ) ≤ t / η := (le_div_iff₀ hη).mpr ht
  have ha : 1 ≤ t / η - 1 := by linarith
  unfold sideCutoff
  rw [min_eq_left ha, max_eq_right zero_le_one]

theorem lt_of_sideCutoff_ne_zero {η t : ℝ} (hη : 0 < η)
    (ht : sideCutoff η t ≠ 0) : η < t := by
  by_contra h
  exact ht (sideCutoff_eq_zero hη (le_of_not_gt h))

variable {Face Edge : Type*} [Fintype Face] [DecidableEq Face]
  [Fintype Edge] [DecidableEq Edge]

/-- Simultaneous continuous cutoff on every side occurrence. -/
def graphSideCutoff (d : Face → ℕ) (η : ℝ) (x : Face → ℝ)
    (z : FreeSide d → ℝ) : ℝ :=
  ∏ σ : FaceSide d, sideCutoff η (sideLength d x z σ)

omit [DecidableEq Face] in

theorem continuous_joint_graphSideCutoff (d : Face → ℕ) (η : ℝ) :
    Continuous (fun p : (Face → ℝ) × (FreeSide d → ℝ) =>
      graphSideCutoff d η p.1 p.2) := by
  exact continuous_finsetProd _
    (fun σ _ => (continuous_sideCutoff η).comp (continuous_joint_sideLength d σ))
omit [DecidableEq Face] in

theorem graphSideCutoff_nonneg (d : Face → ℕ) (η : ℝ) (x : Face → ℝ)
    (z : FreeSide d → ℝ) : 0 ≤ graphSideCutoff d η x z :=
  Finset.prod_nonneg (fun _σ _ => sideCutoff_nonneg _ _)
omit [DecidableEq Face] in

theorem graphSideCutoff_le_one (d : Face → ℕ) (η : ℝ) (x : Face → ℝ)
    (z : FreeSide d → ℝ) : graphSideCutoff d η x z ≤ 1 :=
  Finset.prod_le_one (fun _σ _ => sideCutoff_nonneg _ _)
    (fun _σ _ => sideCutoff_le_one _ _)
omit [DecidableEq Face] in

theorem sideLength_gt_of_graphSideCutoff_ne_zero (d : Face → ℕ)
    {η : ℝ} (hη : 0 < η) (x : Face → ℝ) {z : FreeSide d → ℝ}
    (hz : graphSideCutoff d η x z ≠ 0) (σ : FaceSide d) :
    η < sideLength d x z σ :=
  lt_of_sideCutoff_ne_zero hη
    ((Finset.prod_ne_zero_iff.mp hz) σ (Finset.mem_univ σ))
omit [DecidableEq Face] in

theorem graphSideCutoff_eq_one (d : Face → ℕ) {η : ℝ} (hη : 0 < η)
    (x : Face → ℝ) {z : FreeSide d → ℝ}
    (hz : ∀ σ : FaceSide d, 2 * η ≤ sideLength d x z σ) :
    graphSideCutoff d η x z = 1 := by
  apply Finset.prod_eq_one
  intro σ _
  exact sideCutoff_eq_one hη (hz σ)

/-- The literal graph kernel with the small nonnegative edge regularization. -/
def regularizedRawGraphKernel (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    (τ : ℝ≥0) (x : Face → ℝ) (z : FreeSide d → ℝ) : ℝ :=
  (∏ f, sideLength d x z ⟨f, none⟩) *
    ∏ e, (sideLength d x z (S.sides (e, false)) +
      sideLength d x z (S.sides (e, true)) + (τ : ℝ)) ^ (-3 / 2 : ℝ)

/-- A globally continuous clipped extension of the regularized kernel. -/
def regularizedClippedGraphKernel (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (η : ℝ) (τ : ℝ≥0)
    (x : Face → ℝ) (z : FreeSide d → ℝ) : ℝ :=
  (∏ f, sideLength d x z ⟨f, none⟩) *
    ∏ e, (max η (sideLength d x z (S.sides (e, false))) +
      max η (sideLength d x z (S.sides (e, true))) + (τ : ℝ)) ^ (-3 / 2 : ℝ)
omit [DecidableEq Face] [DecidableEq Edge] in

@[simp] theorem regularizedRawGraphKernel_zero (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (x : Face → ℝ) (z : FreeSide d → ℝ) :
    regularizedRawGraphKernel d S 0 x z = rawGraphKernel d S x z := by
  simp [regularizedRawGraphKernel, rawGraphKernel]
omit [DecidableEq Face] [DecidableEq Edge] in

theorem continuous_joint_regularizedClippedGraphKernel (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) {η : ℝ} (hη : 0 < η) :
    Continuous (fun p : ℝ≥0 × ((Face → ℝ) × (FreeSide d → ℝ)) =>
      regularizedClippedGraphKernel d S η p.1 p.2.1 p.2.2) := by
  have hs (σ : FaceSide d) : Continuous
      (fun p : ℝ≥0 × ((Face → ℝ) × (FreeSide d → ℝ)) =>
        sideLength d p.2.1 p.2.2 σ) :=
    (continuous_joint_sideLength d σ).comp continuous_snd
  apply Continuous.mul
  · exact continuous_finsetProd _ (fun f _ => hs ⟨f, none⟩)
  · apply continuous_finsetProd
    intro e _
    apply Continuous.rpow_const
    · exact ((continuous_const.max (hs (S.sides (e, false)))).add
        (continuous_const.max (hs (S.sides (e, true))))).add
          (continuous_subtype_val.comp continuous_fst)
    · intro p
      exact Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg
        (add_pos (lt_of_lt_of_le hη (le_max_left _ _))
          (lt_of_lt_of_le hη (le_max_left _ _))) p.1.property))

/-- The continuous kernel used in the fixed-box Riemann theorem. -/
def gatedGraphKernel (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    (η : ℝ) (τ : ℝ≥0) (x : Face → ℝ) (z : FreeSide d → ℝ) : ℝ :=
  graphSideCutoff d η x z * regularizedClippedGraphKernel d S η τ x z

/-- The specialization at zero edge regularization. -/
def graphCutoffKernel (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    (η : ℝ) (x : Face → ℝ) (z : FreeSide d → ℝ) : ℝ :=
  gatedGraphKernel d S η 0 x z

omit [DecidableEq Edge] [DecidableEq Face] in

theorem continuous_joint_gatedGraphKernel (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) {η : ℝ} (hη : 0 < η) :
    Continuous (fun p : ℝ≥0 × ((Face → ℝ) × (FreeSide d → ℝ)) =>
      gatedGraphKernel d S η p.1 p.2.1 p.2.2) :=
  ((continuous_joint_graphSideCutoff d η).comp continuous_snd).mul
    (continuous_joint_regularizedClippedGraphKernel d S hη)

omit [DecidableEq Face] [DecidableEq Edge] in

set_option maxHeartbeats 1000000 in
theorem continuous_joint_graphCutoffKernel (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) {η : ℝ} (hη : 0 < η) :
    Continuous (fun p : (Face → ℝ) × (FreeSide d → ℝ) =>
      graphCutoffKernel d S η p.1 p.2) := by
  have hzero : Continuous (fun p : (Face → ℝ) × (FreeSide d → ℝ) =>
      ((0 : ℝ≥0), p)) := continuous_const.prodMk continuous_id
  exact (continuous_joint_gatedGraphKernel d S hη).comp hzero
omit [DecidableEq Face] [DecidableEq Edge] in

theorem sideLength_gt_of_gatedGraphKernel_ne_zero (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) {η : ℝ} (hη : 0 < η) (τ : ℝ≥0)
    (x : Face → ℝ) {z : FreeSide d → ℝ} (hz : gatedGraphKernel d S η τ x z ≠ 0)
    (σ : FaceSide d) : η < sideLength d x z σ := by
  apply sideLength_gt_of_graphSideCutoff_ne_zero d hη x _ σ
  exact (mul_ne_zero_iff.mp hz).1

omit [DecidableEq Edge] [DecidableEq Face] in

theorem support_gatedGraphKernel_subset_positiveFaceFiber (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) {η : ℝ} (hη : 0 < η) (τ : ℝ≥0)
    (x : Face → ℝ) :
    Function.support (gatedGraphKernel d S η τ x) ⊆ positiveFaceFiber d x := by
  intro z hz σ
  exact hη.trans (sideLength_gt_of_gatedGraphKernel_ne_zero d S hη τ x hz σ)

omit [DecidableEq Face] [DecidableEq Edge] in

theorem gatedGraphKernel_eq_zero_of_not_positiveFaceFiber (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) {η : ℝ} (hη : 0 < η) (τ : ℝ≥0)
    (x : Face → ℝ) {z : FreeSide d → ℝ} (hz : z ∉ positiveFaceFiber d x) :
    gatedGraphKernel d S η τ x z = 0 := by
  by_contra hn
  exact hz (support_gatedGraphKernel_subset_positiveFaceFiber d S hη τ x hn)

omit [DecidableEq Face] [DecidableEq Edge] in

theorem support_gatedGraphKernel_subset_coordinateBox (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) {η : ℝ} (hη : 0 < η) (τ : ℝ≥0)
    (x : Face → ℝ) {M : ℝ} (hM : 0 ≤ M) (hx : ∀ f, x f ≤ M) :
    Function.support (gatedGraphKernel d S η τ x) ⊆
      Set.Icc (fun _ : FreeSide d => 0) (fun _ => 2 * M + 1) := by
  intro z hz
  have hpos := support_gatedGraphKernel_subset_positiveFaceFiber d S hη τ x hz
  have hsimplex := positiveFaceFiber_subset_faceSimplex d x hpos
  refine ⟨fun q => (hpos ⟨q.1, some q.2⟩).le, fun q => ?_⟩
  have hle := sideLength_le_perimeter d x hsimplex ⟨q.1, some q.2⟩
  exact hle.trans ((hx q.1).trans (by linarith))
omit [DecidableEq Face] [DecidableEq Edge] in

theorem regularizedClippedGraphKernel_eq_regularizedRawGraphKernel (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (η : ℝ) (τ : ℝ≥0) (x : Face → ℝ)
    {z : FreeSide d → ℝ} (hz : ∀ σ : FaceSide d, η ≤ sideLength d x z σ) :
    regularizedClippedGraphKernel d S η τ x z = regularizedRawGraphKernel d S τ x z := by
  unfold regularizedClippedGraphKernel regularizedRawGraphKernel
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  rw [max_eq_right (hz (S.sides (e, false))), max_eq_right (hz (S.sides (e, true)))]

omit [DecidableEq Face] [DecidableEq Edge] in

theorem gatedGraphKernel_eq_regularizedRawGraphKernel (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) {η : ℝ} (hη : 0 < η) (τ : ℝ≥0)
    (x : Face → ℝ) {z : FreeSide d → ℝ}
    (hz : ∀ σ : FaceSide d, 2 * η ≤ sideLength d x z σ) :
    gatedGraphKernel d S η τ x z = regularizedRawGraphKernel d S τ x z := by
  rw [gatedGraphKernel, graphSideCutoff_eq_one d hη x hz, one_mul]
  apply regularizedClippedGraphKernel_eq_regularizedRawGraphKernel
  intro σ
  exact (show η ≤ 2 * η by linarith).trans (hz σ)

omit [DecidableEq Face] [DecidableEq Edge] in

theorem graphCutoffKernel_eq_rawGraphKernel (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) {η : ℝ} (hη : 0 < η)
    (x : Face → ℝ) {z : FreeSide d → ℝ}
    (hz : ∀ σ : FaceSide d, 2 * η ≤ sideLength d x z σ) :
    graphCutoffKernel d S η x z = rawGraphKernel d S x z := by
  exact (gatedGraphKernel_eq_regularizedRawGraphKernel d S hη 0 x hz).trans
    (regularizedRawGraphKernel_zero d S x z)

end
end GinibreProducts.Estimates
