import GinibreProducts.Ribbon.RetainedEndpointAbsorption
import GinibreProducts.Limits.RetainedEndpointSideCoordinates
import GinibreProducts.Estimates.EndpointKernel
import Mathlib.Data.Fintype.Powerset

/-! Exact normalized sectors of the retained endpoint reconstruction. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits.RetainedGraphIntegral
noncomputable section
attribute [local instance] Classical.propDecidable

open Ribbon ActualMapClass RetainedTracePacket EdgeSubdivisionColors Estimates PowerSeries
open GinibreProducts.Series.GradedFiniteProducts

variable {s h K : ℕ} (q : RetainedMapIndex s h)

local notation "A" => representative q
local notation "P" => presentation q
local notation "d" => sideDimensions (representative q)

local instance sectorHalfedgeFintype : Fintype (A).map.Halfedge :=
  (A).map.toMultigraph.dartFintype
local instance sectorActualEdgeFintype : Fintype (A).map.Edge := Fintype.ofFinite _
local instance sectorActualEdgeDecidableEq : DecidableEq (A).map.Edge := Classical.decEq _

variable {n : Fin s → ℕ}

def endpointSideGrade (m : LiteralSideCounts d n) (p : (P).Pair × Bool) : ℕ :=
  let i := pairSideCoordinate q p
  m.val ⟨i.1, some i.2⟩

private theorem sum_grades (m : LiteralSideCounts d n) :
    (∑ r, m.val ⟨r, none⟩) +
      ∑ e : (P).Pair, (endpointSideGrade q m (e, false) + endpointSideGrade q m (e, true)) =
      ∑ r, n r := by
  classical
  have hpair : (∑ e : (P).Pair,
      (endpointSideGrade q m (e, false) + endpointSideGrade q m (e, true))) =
      ∑ p : (P).Pair × Bool, endpointSideGrade q m p := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, add_comm]
  rw [hpair]
  have hside : (∑ p : (P).Pair × Bool, endpointSideGrade q m p) =
      ∑ i : FreeSide d, m.val ⟨i.1, some i.2⟩ := by
    apply Fintype.sum_equiv (pairSideCoordinate q)
    intro p
    rfl
  rw [hside, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  simpa only [Fintype.sum_option] using m.property r

def weightedMarkedCorner (X : EndpointAssignment P K) (r : Fin s) (k : ℕ) : ℝ :=
  rho K ^ k * coeff k (endpointCornerSeries q X (diagramMark q r))

def attachedModeSeries (X : EndpointAssignment P K) (regular : Bool) (e : (P).Pair) :
    BivariateSeries ℝ :=
  absorbedEdgeKernel (diagramMark q) (endpointCornerSeries q X)
    (fun f =>
      let u := X.state ((P).pairEndpoint f false)
      let v := X.state ((P).pairEndpoint f true)
      if regular then edgeRegular K u v else edgeSingular K u v) e

theorem attachedModeSeries_add (X : EndpointAssignment P K) (e : (P).Pair) :
    attachedModeSeries q X true e + attachedModeSeries q X false e =
      attachedEndpointEdgeSeries q X e := by
  unfold attachedModeSeries attachedEndpointEdgeSeries absorbedEdgeKernel endpointEdgeSeries
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [← mul_add, ← edgeKernel_split]

private theorem weightedTerm_add (r : ℝ) (f g : BivariateSeries ℝ) (p : ℕ × ℕ) :
    bivariateWeightedTerm r (f + g) p =
      bivariateWeightedTerm r f p + bivariateWeightedTerm r g p := by
  simp only [bivariateWeightedTerm, bivariateCoeff, map_add, add_mul]

def endpointSectorCoefficient (K : ℕ) (J : Finset (A).map.Edge) (n : Fin s → ℕ)
    (m : LiteralSideCounts d n) : ℝ :=
  ∑ X : EndpointAssignment P K,
    (∏ r, weightedMarkedCorner q X r (m.val ⟨r, none⟩)) *
      ∏ e : (P).Pair, bivariateWeightedTerm (rho K)
        (attachedModeSeries q X (decide (pairToActualEdge q e ∈ J)) e)
        (endpointSideGrade q m (e, false), endpointSideGrade q m (e, true))

private theorem sum_sector_edge_products (X : EndpointAssignment P K) (m : LiteralSideCounts d n) :
    (∑ J : Finset (A).map.Edge, ∏ e : (P).Pair, bivariateWeightedTerm (rho K)
      (attachedModeSeries q X (decide (pairToActualEdge q e ∈ J)) e)
      (endpointSideGrade q m (e, false), endpointSideGrade q m (e, true))) =
      ∏ e : (P).Pair, bivariateWeightedTerm (rho K) (attachedEndpointEdgeSeries q X e)
        (endpointSideGrade q m (e, false), endpointSideGrade q m (e, true)) := by
  classical
  let a := pairToActualEdge q
  let F (e : (A).map.Edge) (b : Bool) := bivariateWeightedTerm (rho K)
    (attachedModeSeries q X b (a.symm e))
    (endpointSideGrade q m (a.symm e, false), endpointSideGrade q m (a.symm e, true))
  calc
    _ = ∑ J : Finset (A).map.Edge, ∏ e, J.piecewise (fun e => F e true) (fun e => F e false) e := by
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [← a.prod_comp (J.piecewise (fun e => F e true) (fun e => F e false))]
      refine Finset.prod_congr rfl fun p _ => ?_
      by_cases hp : pairToActualEdge q p ∈ J <;> simp [F, a, Finset.piecewise, hp]
    _ = _ := by
      simp_rw [Finset.prod_piecewise, Finset.univ_inter, ← Finset.compl_eq_univ_sdiff]
      rw [← Fintype.prod_add, ← a.prod_comp (fun e => F e true + F e false)]
      simp only [F, Equiv.symm_apply_apply, ← weightedTerm_add, attachedModeSeries_add]

set_option maxHeartbeats 1200000 in
/-- Expanding the normalized endpoint count into all regular-edge sets
does not change the actual Wick coefficient or remove any marked corner. -/
theorem weighted_absorbedEndpointDiagramCount_eq_sectors (n : Fin s → ℕ) :
    rho K ^ (∑ r, n r) * absorbedEndpointDiagramCount (K := K) q n =
      ∑ J : Finset (A).map.Edge, ∑ m : LiteralSideCounts d n,
        endpointSectorCoefficient q K J n m := by
  classical
  let X := EndpointAssignment P K
  have hswap :
      (∑ J : Finset (A).map.Edge, ∑ m : LiteralSideCounts d n, endpointSectorCoefficient q K J n m) =
        ∑ x : X, ∑ m : LiteralSideCounts d n,
          (∏ r, weightedMarkedCorner q x r (m.val ⟨r, none⟩)) *
            ∏ e : (P).Pair, bivariateWeightedTerm (rho K) (attachedEndpointEdgeSeries q x e)
              (endpointSideGrade q m (e, false), endpointSideGrade q m (e, true)) := by
    unfold endpointSectorCoefficient
    let marked (x : X) (m : LiteralSideCounts d n) :=
      ∏ r, weightedMarkedCorner q x r (m.val ⟨r, none⟩)
    let mode (x : X) (m : LiteralSideCounts d n) (J : Finset (A).map.Edge) :=
      ∏ e : (P).Pair, bivariateWeightedTerm (rho K)
        (attachedModeSeries q x (decide (pairToActualEdge q e ∈ J)) e)
        (endpointSideGrade q m (e, false), endpointSideGrade q m (e, true))
    let full (x : X) (m : LiteralSideCounts d n) :=
      ∏ e : (P).Pair, bivariateWeightedTerm (rho K) (attachedEndpointEdgeSeries q x e)
        (endpointSideGrade q m (e, false), endpointSideGrade q m (e, true))
    change (∑ J, ∑ m, ∑ x, marked x m * mode x m J) = ∑ x, ∑ m, marked x m * full x m
    calc
      _ = ∑ m, ∑ J, ∑ x, marked x m * mode x m J := Finset.sum_comm
      _ = ∑ m, ∑ x, marked x m * full x m := by
        apply Finset.sum_congr rfl
        intro m _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.mul_sum, show (∑ J, mode x m J) = full x m from
          sum_sector_edge_products q x m]
      _ = _ := Finset.sum_comm
  rw [hswap, absorbedEndpointDiagramCount]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  let e : MarkedSideAllocation q n ≃ LiteralSideCounts d n := endpointSideAllocationEquiv q n
  symm
  apply Fintype.sum_equiv e.symm
  intro m
  let g := fun p : (P).Pair × Bool => endpointSideGrade q m p
  let c := fun r : Fin s => coeff (m.val ⟨r, none⟩) (endpointCornerSeries q x (diagramMark q r))
  let w := fun p : (P).Pair => bivariateCoeff (g (p, false)) (g (p, true))
    (attachedEndpointEdgeSeries q x p)
  have hpow : rho K ^ (∑ r, m.val ⟨r, none⟩) *
      rho K ^ (∑ p, (g (p, false) + g (p, true))) = rho K ^ (∑ r, n r) := by
    rw [← pow_add, show (∑ r, m.val ⟨r, none⟩) +
      (∑ p, (g (p, false) + g (p, true))) = ∑ r, n r from sum_grades q m]
  change (∏ r, rho K ^ (m.val ⟨r, none⟩) * c r) *
      (∏ p, w p * rho K ^ (g (p, false) + g (p, true))) = _
  simp only [e, endpointSideAllocationEquiv_symm_mark, endpointSideAllocationEquiv_symm_side]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  change (rho K ^ (∑ r, m.val ⟨r, none⟩) * ∏ r, c r) *
    ((∏ p, w p) * rho K ^ (∑ p, (g (p, false) + g (p, true)))) =
      rho K ^ (∑ r, n r) * ((∏ r, c r) * ∏ p, w p)
  calc
    _ = (rho K ^ (∑ r, m.val ⟨r, none⟩) * rho K ^ (∑ p, (g (p, false) + g (p, true)))) *
        ((∏ r, c r) * ∏ p, w p) := by ring
    _ = _ := by rw [hpow]

end
end GinibreProducts.Limits.RetainedGraphIntegral
