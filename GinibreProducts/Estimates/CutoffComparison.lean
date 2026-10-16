import GinibreProducts.Estimates.CutoffLatticeBridge
import GinibreProducts.Estimates.GraphCutoffBounds
import GinibreProducts.Estimates.GraphLatticeBoundary
import GinibreProducts.Estimates.SideSumScaling

/-! The cutoff error is bounded by the actual singular boundary side sum. -/

set_option autoImplicit false
open scoped BigOperators NNReal

namespace GinibreProducts.Estimates
noncomputable section

variable {Face Edge : Type*} [Fintype Face] [DecidableEq Face]
  [Fintype Edge] [DecidableEq Edge]

omit [DecidableEq Edge] in

/-- Exact rescaled-kernel representation of the literal restricted lattice
sum, including all zero side counts. -/
theorem normalizedGraphBoundarySideSum_eq_rescaledKernel_sum
    (d n : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    {a : ℝ} (ha : 0 < a) (η : ℝ) :
    normalizedGraphBoundarySideSum d S a η n =
      a ^ (-(Fintype.card (FreeSide d) : ℝ)) *
        ∑ m : AdmissibleFaceCounts d n,
          if ∃ σ : FaceSide d,
            sideLength d (fun f => (n f : ℝ) / a)
              (rescaledFaceCounts d n a m) σ ≤ 2 * η
          then regularizedRawGraphKernel d S
            (NNReal.mk (1 / a) (one_div_pos.mpr ha).le)
            (fun f => (n f : ℝ) / a) (rescaledFaceCounts d n a m)
          else 0 := by
  classical
  unfold normalizedGraphBoundarySideSum
  have hsum :
      (∑ m : LiteralSideCounts d n,
        if ∃ σ : FaceSide d, (m.val σ : ℝ) / a ≤ 2 * η
        then (∏ f, (m.val ⟨f, none⟩ : ℝ)) *
          ∏ e, graphEdgeWeight (m.val (S.sides (e, false)) + m.val (S.sides (e, true)))
        else 0) =
      ∑ m : AdmissibleFaceCounts d n,
        if ∃ σ : FaceSide d, (sideCount d n m σ : ℝ) / a ≤ 2 * η
        then (∏ f, (sideCount d n m ⟨f, none⟩ : ℝ)) *
          ∏ e, graphEdgeWeight
            (sideCount d n m (S.sides (e, false)) + sideCount d n m (S.sides (e, true)))
        else 0 := by
    exact ((sideCountFiberEquiv d n).sum_comp (fun m : LiteralSideCounts d n =>
      if ∃ σ : FaceSide d, (m.val σ : ℝ) / a ≤ 2 * η
      then (∏ f, (m.val ⟨f, none⟩ : ℝ)) *
        ∏ e, graphEdgeWeight (m.val (S.sides (e, false)) + m.val (S.sides (e, true)))
      else 0)).symm
  rw [hsum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [sideLength_rescaledFaceCounts]
  split_ifs
  · exact (normalized_regularizedRawGraphKernel_rescaledFaceCounts d S n ha m).symm
  · simp

omit [DecidableEq Edge] in

/-- The cutoff does not exceed the literal normalized lattice sum. -/
theorem normalizedGraphSideSum_sub_cutoff_nonneg
    (d n : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    {a η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    0 ≤ normalizedGraphSideSum d S a n -
      normalizedCutoffGraphSideSum d S η
        (NNReal.mk (1 / a) (one_div_pos.mpr ha).le) a n := by
  rw [normalizedGraphSideSum_eq_rescaledKernel_sum d S n ha,
    normalizedCutoffGraphSideSum, ← mul_sub, ← Finset.sum_sub_distrib]
  apply mul_nonneg (Real.rpow_nonneg ha.le _)
  apply Finset.sum_nonneg
  intro m _
  exact sub_nonneg.mpr (gatedGraphKernel_le_regularizedRawGraphKernel d S hη _ _
    (rescaledFaceCounts_mem_faceSimplex d n ha m))

omit [DecidableEq Edge] in

/-- The normalized cutoff error is bounded by the actual weighted lattice
mass in the thin-side boundary. -/
theorem abs_normalizedGraphSideSum_sub_cutoff_le_boundary
    (d n : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    {a η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    |normalizedGraphSideSum d S a n -
      normalizedCutoffGraphSideSum d S η
        (NNReal.mk (1 / a) (one_div_pos.mpr ha).le) a n| ≤
      normalizedGraphBoundarySideSum d S a η n := by
  rw [abs_of_nonneg (normalizedGraphSideSum_sub_cutoff_nonneg d n S ha hη),
    normalizedGraphSideSum_eq_rescaledKernel_sum d S n ha,
    normalizedCutoffGraphSideSum, ← mul_sub, ← Finset.sum_sub_distrib,
    normalizedGraphBoundarySideSum_eq_rescaledKernel_sum d n S ha η]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ha.le _)
  apply Finset.sum_le_sum
  intro m _
  exact regularizedRawGraphKernel_sub_gatedGraphKernel_le_boundary d S hη _ _
    (rescaledFaceCounts_mem_faceSimplex d n ha m)

end
end GinibreProducts.Estimates
