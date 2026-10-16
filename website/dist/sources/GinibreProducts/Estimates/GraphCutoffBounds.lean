import GinibreProducts.Estimates.GraphCutoff
import GinibreProducts.Estimates.GraphKernelBounds

/-! Pointwise cutoff comparison for the literal graph kernels. -/

set_option autoImplicit false
open scoped BigOperators NNReal

namespace GinibreProducts.Estimates
noncomputable section

variable {Face Edge : Type*} [Fintype Face] [DecidableEq Face]
  [Fintype Edge] [DecidableEq Edge]
omit [DecidableEq Face] [DecidableEq Edge] in

theorem regularizedRawGraphKernel_nonneg_of_mem_faceSimplex
    (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d) (τ : ℝ≥0)
    (x : Face → ℝ) {z : FreeSide d → ℝ} (hz : z ∈ faceSimplex d x) :
    0 ≤ regularizedRawGraphKernel d S τ x z := by
  have hs := (mem_faceSimplex_iff_sideLength_nonneg d x z).mp hz
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun f _ => hs ⟨f, none⟩)
  · exact Finset.prod_nonneg (fun e _ => Real.rpow_nonneg
      (add_nonneg (add_nonneg (hs _) (hs _)) τ.property) _)

omit [DecidableEq Face] [DecidableEq Edge] in

/-- The clipped denominators may be replaced by the literal denominators
wherever the side cutoff is nonzero; where it vanishes the equality is exact
as well. -/
theorem gatedGraphKernel_eq_cutoff_mul_regularizedRawGraphKernel
    (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    {η : ℝ} (hη : 0 < η) (τ : ℝ≥0) (x : Face → ℝ)
    (z : FreeSide d → ℝ) :
    gatedGraphKernel d S η τ x z =
      graphSideCutoff d η x z * regularizedRawGraphKernel d S τ x z := by
  by_cases h : graphSideCutoff d η x z = 0
  · simp [gatedGraphKernel, h]
  · rw [gatedGraphKernel,
      regularizedClippedGraphKernel_eq_regularizedRawGraphKernel]
    intro σ
    exact (sideLength_gt_of_graphSideCutoff_ne_zero d hη x h σ).le

omit [DecidableEq Face] [DecidableEq Edge] in

theorem gatedGraphKernel_nonneg_of_mem_faceSimplex
    (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    {η : ℝ} (hη : 0 < η) (τ : ℝ≥0) (x : Face → ℝ)
    {z : FreeSide d → ℝ} (hz : z ∈ faceSimplex d x) :
    0 ≤ gatedGraphKernel d S η τ x z := by
  rw [gatedGraphKernel_eq_cutoff_mul_regularizedRawGraphKernel d S hη]
  exact mul_nonneg (graphSideCutoff_nonneg d η x z)
    (regularizedRawGraphKernel_nonneg_of_mem_faceSimplex d S τ x hz)

omit [DecidableEq Face] [DecidableEq Edge] in

theorem gatedGraphKernel_le_regularizedRawGraphKernel
    (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    {η : ℝ} (hη : 0 < η) (τ : ℝ≥0) (x : Face → ℝ)
    {z : FreeSide d → ℝ} (hz : z ∈ faceSimplex d x) :
    gatedGraphKernel d S η τ x z ≤ regularizedRawGraphKernel d S τ x z := by
  rw [gatedGraphKernel_eq_cutoff_mul_regularizedRawGraphKernel d S hη]
  exact mul_le_of_le_one_left
    (regularizedRawGraphKernel_nonneg_of_mem_faceSimplex d S τ x hz)
    (graphSideCutoff_le_one d η x z)

omit [DecidableEq Face] [DecidableEq Edge] in

/-- Removing the cutoff changes only points with a side at most `2η`.
This statement permits zero side lengths and is therefore suitable for the
actual discrete lattice. -/
theorem regularizedRawGraphKernel_sub_gatedGraphKernel_le_boundary
    (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    {η : ℝ} (hη : 0 < η) (τ : ℝ≥0) (x : Face → ℝ)
    {z : FreeSide d → ℝ} (hz : z ∈ faceSimplex d x) :
    regularizedRawGraphKernel d S τ x z - gatedGraphKernel d S η τ x z ≤
      if ∃ σ : FaceSide d, sideLength d x z σ ≤ 2 * η
      then regularizedRawGraphKernel d S τ x z else 0 := by
  classical
  split_ifs with h
  · exact sub_le_self _ (gatedGraphKernel_nonneg_of_mem_faceSimplex d S hη τ x hz)
  · have hs : ∀ σ : FaceSide d, 2 * η ≤ sideLength d x z σ := by
      intro σ
      exact (lt_of_not_ge (fun hσ => h ⟨σ, hσ⟩)).le
    rw [gatedGraphKernel_eq_regularizedRawGraphKernel d S hη τ x hs, sub_self]

omit [DecidableEq Face] [DecidableEq Edge] in

theorem graphCutoffKernel_nonneg (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) {η : ℝ} (hη : 0 < η)
    (x : Face → ℝ) (z : FreeSide d → ℝ) :
    0 ≤ graphCutoffKernel d S η x z := by
  by_cases hz : z ∈ positiveFaceFiber d x
  · exact gatedGraphKernel_nonneg_of_mem_faceSimplex d S hη 0 x
      (positiveFaceFiber_subset_faceSimplex d x hz)
  · rw [graphCutoffKernel,
      gatedGraphKernel_eq_zero_of_not_positiveFaceFiber d S hη 0 x hz]

omit [DecidableEq Face] [DecidableEq Edge] in

theorem graphCutoffKernel_le_graphIntegrand (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) {η : ℝ} (hη : 0 < η)
    (x : Face → ℝ) (z : FreeSide d → ℝ) :
    graphCutoffKernel d S η x z ≤ graphIntegrand d S x z := by
  by_cases hz : z ∈ positiveFaceFiber d x
  · rw [graphIntegrand, if_pos hz, ← regularizedRawGraphKernel_zero d S x z]
    exact gatedGraphKernel_le_regularizedRawGraphKernel d S hη 0 x
      (positiveFaceFiber_subset_faceSimplex d x hz)
  · rw [graphIntegrand, if_neg hz, graphCutoffKernel,
      gatedGraphKernel_eq_zero_of_not_positiveFaceFiber d S hη 0 x hz]

omit [DecidableEq Face] [DecidableEq Edge] in

/-- The integral cutoff error has the same genuine singular envelope and a
thin-side indicator.  Its integral is controlled separately by the simplex
chart boundary estimate. -/
theorem graphIntegrand_sub_graphCutoffKernel_le_boundaryEnvelope
    (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    {η : ℝ} (hη : 0 < η) (x : Face → ℝ) (z : FreeSide d → ℝ) :
    graphIntegrand d S x z - graphCutoffKernel d S η x z ≤
      if ∃ σ : FaceSide d, sideLength d x z σ ≤ 2 * η
      then (∏ f, x f) * sidePowerEnvelope d x z else 0 := by
  classical
  by_cases hz : z ∈ positiveFaceFiber d x
  · rw [graphIntegrand, if_pos hz]
    have hb := regularizedRawGraphKernel_sub_gatedGraphKernel_le_boundary
      d S hη 0 x (positiveFaceFiber_subset_faceSimplex d x hz)
    rw [regularizedRawGraphKernel_zero] at hb
    apply hb.trans
    split_ifs
    · exact rawGraphKernel_le_sidePowerEnvelope d S x hz
    · exact le_rfl
  · simp [graphIntegrand, sidePowerEnvelope, hz, graphCutoffKernel,
      gatedGraphKernel_eq_zero_of_not_positiveFaceFiber d S hη 0 x hz]

end
end GinibreProducts.Estimates
