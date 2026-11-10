import GinibreProducts.Ribbon.RetainedEndpointKernel
import GinibreProducts.Series.RetainedCornerAbsorption

/-! The exact endpoint diagram coefficient with every mark kept separate. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.RetainedTracePacket
noncomputable section
attribute [local instance] Classical.propDecidable

open ActualMapClass EdgeSubdivisionColors PowerSeries
open GinibreProducts.Series.GradedFiniteProducts

variable {s h K : ℕ} (q : RetainedMapIndex s h)
local notation "P" => presentation q

local instance endpointAbsorbHalfedgeFintype :
    Fintype (representative q).map.Halfedge :=
  (representative q).map.toMultigraph.dartFintype

def endpointSideLabel : (P).Pair × Bool → Fin s :=
  sideLabel q ∘ pairSideRows q

@[simp] theorem endpointSideLabel_diagramMark (r : Fin s) :
    endpointSideLabel q (diagramMark q r) = r := by
  unfold endpointSideLabel diagramMark
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  exact faceLabels_mark q r

theorem diagramMark_injective : Function.Injective (diagramMark q) := by
  intro i j hij
  simpa only [endpointSideLabel_diagramMark] using congrArg (endpointSideLabel q) hij

def endpointCornerSeries (A : EndpointAssignment P K) (p : (P).Pair × Bool) : PowerSeries ℝ :=
  PowerSeries.map (Nat.castRingHom ℝ) (retainedSeries q A p)

def endpointEdgeSeries (A : EndpointAssignment P K) (e : (P).Pair) : BivariateSeries ℝ :=
  edgeKernel K (A.state ((P).pairEndpoint e false)) (A.state ((P).pairEndpoint e true))

def attachedEndpointEdgeSeries (A : EndpointAssignment P K) (e : (P).Pair) : BivariateSeries ℝ :=
  absorbedEdgeKernel (diagramMark q) (endpointCornerSeries q A) (endpointEdgeSeries q A) e

variable (n : Fin s → ℕ)

/-- A face allocation has one explicit marked-corner degree and independent
degrees for each actual strip side. -/
abbrev MarkedSideAllocation :=
  FiberAllocation (Sum.elim id (endpointSideLabel q)) n

def absorbedEndpointDiagramCount : ℝ :=
  ∑ A : EndpointAssignment P K, ∑ m : MarkedSideAllocation q n,
    (∏ r, coeff (m.val (.inl r)) (endpointCornerSeries q A (diagramMark q r))) *
      ∏ e : (P).Pair, bivariateCoeff (m.val (.inr (e, false))) (m.val (.inr (e, true)))
        (attachedEndpointEdgeSeries q A e)

theorem endpointDiagramCount_eq_absorbed :
    endpointDiagramCount (K := K) q n = absorbedEndpointDiagramCount (K := K) q n := by
  classical
  unfold endpointDiagramCount absorbedEndpointDiagramCount
  apply Finset.sum_congr rfl
  intro A _
  have hlabel : retainedAllocationLabel (diagramMark q) (endpointSideLabel q) =
      Sum.elim id (endpointSideLabel q) := by
    funext p
    cases p with
    | inl r => exact endpointSideLabel_diagramMark q r
    | inr p => rfl
  have hh := sum_absorb_retainedCorners (diagramMark q) (diagramMark_injective q)
    (endpointSideLabel q) n (endpointCornerSeries q A) (endpointEdgeSeries q A)
  rw [hlabel] at hh
  simp only [partLabel, endpointSideLabel, cornerCoefficient, endpointCornerSeries,
    PowerSeries.coeff_map, Nat.coe_castRingHom, endpointEdgeSeries, attachedEndpointEdgeSeries] at hh ⊢
  convert hh using 1 <;> congr

/-- The original Wick fibre has the exact endpoint count with its marked
corners separate from both sides of every edge. -/
theorem natCard_fibre_eq_absorbedEndpointDiagramCount [NeZero K]
    (hs : 0 < s) (hh : 0 < h) (hK : 0 < K) (hn : ∀ r, 0 < n r) :
    (Nat.card (TraceRetainedClassFibre.Fibre hs hK hn hh q) : ℝ) =
      absorbedEndpointDiagramCount (K := K) q n :=
  (natCard_fibre_eq_endpointDiagramCount q hs hh n hK hn).trans
    (endpointDiagramCount_eq_absorbed (K := K) q n)

end
end GinibreProducts.Ribbon.RetainedTracePacket
