import GinibreProducts.Main.DefectTails
import GinibreProducts.Ribbon.RetainedEndpointKernel
import GinibreProducts.Limits.RetainedEndpointSector

/-! The exact normalized positive Wick terms in the endpoint representation. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.RetainedDiagramComparison
noncomputable section

open Ribbon.ActualMapClass Ribbon.RetainedTracePacket
open Ribbon.TraceRetainedClassFibre DefectTruncation

/-- The normalized contribution of one retained marked diagram. -/
def diagramTerm {s h : ℕ} (hs : 0 < s) (hh : 0 < h)
    (q : RetainedMapIndex s h) (N K : ℕ) (n : Fin s → ℕ) : ℝ :=
  if hK : 0 < K then
    if hn : ∀ j, 0 < n j then
      (lambda K)⁻¹ ^ (∑ j, n j) *
        ((Nat.card (Fibre hs hK hn hh q) : ℝ) * (N : ℝ) ^ (-(h : ℤ)))
    else 0
  else 0

/-- The original positive defect splits by actual retained marked diagrams. -/
theorem defectTerm_eq_sum_diagramTerms {s h N K : ℕ} {n : Fin s → ℕ}
    (hs : 0 < s) (hh : 0 < h) (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    defectTerm N K n (h : ℤ) = ∑ q : RetainedMapIndex s h, diagramTerm hs hh q N K n := by
  simp only [defectTerm, connectedGraphDefectCount_eq_sum_classFibres hs hK hn hh,
    Nat.cast_sum, diagramTerm, dif_pos hK, dif_pos hn, Finset.sum_mul, Finset.mul_sum]

/-- The count of an actual retained marked diagram is given by the
endpoint-assignment coefficients, with its original normalization. -/
theorem diagramTerm_eq_endpointDiagramCount {s h N K : ℕ} [NeZero K] {n : Fin s → ℕ}
    (hs : 0 < s) (hh : 0 < h) (hK : 0 < K) (hn : ∀ j, 0 < n j)
    (q : RetainedMapIndex s h) :
    diagramTerm hs hh q N K n =
      (lambda K)⁻¹ ^ (∑ j, n j) *
        (endpointDiagramCount (K := K) q n * (N : ℝ) ^ (-(h : ℤ))) := by
  simp only [diagramTerm, dif_pos hK, dif_pos hn]
  rw [natCard_fibre_eq_endpointDiagramCount q hs hh n hK hn]

/-- Every positive defect in the connected expansion is a sum of the
endpoint-assignment coefficients of the retained diagrams. -/
theorem defectTerm_eq_sum_endpointDiagramCounts {s h N K : ℕ} [NeZero K] {n : Fin s → ℕ}
    (hs : 0 < s) (hh : 0 < h) (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    defectTerm N K n (h : ℤ) =
      ∑ q : RetainedMapIndex s h, (lambda K)⁻¹ ^ (∑ j, n j) *
        (endpointDiagramCount (K := K) q n * (N : ℝ) ^ (-(h : ℤ))) := by
  rw [defectTerm_eq_sum_diagramTerms hs hh hK hn]
  exact Finset.sum_congr rfl fun q _ => diagramTerm_eq_endpointDiagramCount hs hh hK hn q

open Estimates Limits.RetainedGraphIntegral

local instance actualEdgeFintype {s h : ℕ} (q : RetainedMapIndex s h) :
    Fintype (representative q).map.Edge := Fintype.ofFinite _

theorem diagramTerm_eq_endpointSectors {s h N K : ℕ} [NeZero K] {n : Fin s → ℕ}
    (hs : 0 < s) (hh : 0 < h) (hK : 0 < K) (hn : ∀ j, 0 < n j)
    (q : RetainedMapIndex s h) :
    diagramTerm hs hh q N K n = (N : ℝ) ^ (-(h : ℝ)) *
      ∑ J : Finset (representative q).map.Edge,
        ∑ m : LiteralSideCounts (sideDimensions (representative q)) n,
          endpointSectorCoefficient q K J n m := by
  have hp : (N : ℝ) ^ (-(h : ℤ)) = (N : ℝ) ^ (-(h : ℝ)) := by
    rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
  rw [diagramTerm_eq_endpointDiagramCount hs hh hK hn q, hp, ← mul_assoc,
    endpointDiagramCount_eq_absorbed]
  change (rho K ^ (∑ j, n j) * absorbedEndpointDiagramCount (K := K) q n) * _ = _
  rw [weighted_absorbedEndpointDiagramCount_eq_sectors]
  exact mul_comm _ _

end

end GinibreProducts.RetainedDiagramComparison
