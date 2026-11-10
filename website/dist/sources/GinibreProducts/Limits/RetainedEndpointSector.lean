import GinibreProducts.Ribbon.RetainedEndpointAbsorption
import GinibreProducts.Limits.RetainedGraphCoordinates
import GinibreProducts.Estimates.EndpointKernel
import Mathlib.Data.Fintype.Powerset

/-! Exact retained endpoint coefficients in face coordinates. -/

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

local instance sectorHalfedgeFintype : Fintype (A).map.Halfedge :=
  (A).map.toMultigraph.dartFintype
local instance sectorActualEdgeFintype : Fintype (A).map.Edge := Fintype.ofFinite _
local instance sectorActualEdgeDecidableEq : DecidableEq (A).map.Edge := Classical.decEq _

/-- Recover the original side from a pair and its Boolean side occurrence. -/
def pairSideToActual : (P).Pair × Bool ≃ (A).map.Side :=
  (MarkedSideIncidence.sideEquiv P).trans (presentationChart q).sideEquiv.symm

def pairToActualEdge : (P).Pair ≃ (A).map.Edge :=
  (P).edgeEquiv.symm.trans (presentationChart q).edgeEquiv.symm

@[simp] theorem sideEdge_pairSideToActual (p : (P).Pair × Bool) :
    (A).map.sideEdge (pairSideToActual q p) = pairToActualEdge q p.1 := by
  apply ((presentationChart q).edgeEquiv.trans (P).edgeEquiv).injective
  simp only [Equiv.trans_apply, pairToActualEdge, Equiv.apply_symm_apply,
    (presentationChart q).sideEdge_compat]
  simp [pairSideToActual]

/-- The side used in reconstruction is a free coordinate of the lattice. -/
def pairSideCoordinate : (P).Pair × Bool ≃ FreeSide (sideDimensions A) :=
  (pairSideToActual q).trans (sideCoordinates A)

theorem pairSideCoordinate_face (p : (P).Pair × Bool) :
    (pairSideCoordinate q p).1 = sideLabel q (pairSideRows q p) := by
  rw [pairSideCoordinate, Equiv.trans_apply, sideCoordinates_face]
  let σ := pairSideToActual q p
  let e := presentationChart q
  have hs : e.sideEquiv σ =
      Quotient.mk (P).flagMap.sideSetoid (pairSideRows q p).val := by
    simpa only [σ, e, pairSideToActual, pairSideRows, Equiv.trans_apply,
      Equiv.apply_symm_apply, FaceOrientation.sideStartEquiv_symm_apply] using
      ((markedPresentationOrientation q).sideStartEquiv.symm_apply_apply
        (MarkedSideIncidence.sideEquiv P p)).symm
  have hf : e.faceEquiv ((A).map.sideFace σ) =
      Quotient.mk (P).flagMap.faceSetoid (pairSideRows q p).val := by
    rw [e.sideFace_compat, hs]
    rfl
  rw [sideLabel, ← hf]
  apply (faceLabels q).symm.injective
  rw [Equiv.symm_apply_apply]
  change Quotient.mk (P).flagMap.faceSetoid (e.equiv ((A).marks (sideFace A σ))) =
    e.faceEquiv ((A).map.sideFace σ)
  rw [← e.faceEquiv_mk]
  exact congrArg e.faceEquiv
    (((A).map.markedFaceEquiv (A).marks (A).distinctMarks (A).everyFaceMarked).symm_apply_apply _)

/-- Keep the endpoint chart's choice of side order, indexed by actual edges. -/
def endpointSideIncidence : ((A).map.Edge × Bool) ≃ FreeSide (sideDimensions A) :=
  ((pairToActualEdge q).symm.prodCongr (Equiv.refl Bool)).trans (pairSideCoordinate q)

theorem endpointSideIncidence_same_edge (p : (A).map.Edge × Bool) :
    ((retainedIncidence A).symm (endpointSideIncidence q p)).1 = p.1 := by
  rw [← edgeSideEquiv_edge A ((retainedIncidence A).symm (endpointSideIncidence q p))]
  rcases p with ⟨e, i⟩
  simp [retainedIncidence, endpointSideIncidence, pairSideCoordinate]

/-- Add exactly one coordinate per mark, without identifying it with a side. -/
def actualSideOrMarkEquiv :
    ((P).Pair × Bool) ⊕ Fin s ≃ FaceSide (sideDimensions A) where
  toFun
    | Sum.inl p => let a := pairSideCoordinate q p; ⟨a.1, some a.2⟩
    | Sum.inr r => ⟨r, none⟩
  invFun
    | ⟨r, none⟩ => Sum.inr r
    | ⟨r, some i⟩ => Sum.inl ((pairSideCoordinate q).symm ⟨r, i⟩)
  left_inv := by
    rintro (p | r)
    · exact congrArg (Sum.inl (β := Fin s)) ((pairSideCoordinate q).symm_apply_apply p)
    · rfl
  right_inv := by
    rintro ⟨r, (_ | i)⟩
    · rfl
    · exact congrArg (fun b : FreeSide (sideDimensions A) =>
        (⟨b.1, some b.2⟩ : FaceSide (sideDimensions A)))
        ((pairSideCoordinate q).apply_symm_apply ⟨r, i⟩)

private def faceOptionFiberEquiv {d : Fin s → ℕ} (r : Fin s) :
    Option (Fin (d r)) ≃ {i : FaceSide d // i.1 = r} where
  toFun i := ⟨⟨r, i⟩, rfl⟩
  invFun := by rintro ⟨⟨_, i⟩, rfl⟩; exact i
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨_, i⟩, rfl⟩; rfl

private theorem fiberTotal_eq_optionTotal {d : Fin s → ℕ}
    (m : FaceSide d → ℕ) (r : Fin s) :
    (∑ i : {i : FaceSide d // i.1 = r}, m i.val) =
      ∑ i : Option (Fin (d r)), m ⟨r, i⟩ := by
  classical
  exact ((faceOptionFiberEquiv r).sum_comp (fun i => m i.val)).symm

set_option maxHeartbeats 800000 in
/-- The exact face-allocation chart after unmarked corner grades have been
added to their side grades. The marked grades are the separate none coordinates. -/
def endpointSideAllocationEquiv (n : Fin s → ℕ) :
    MarkedSideAllocation q n ≃ LiteralSideCounts (sideDimensions A) n :=
  (fiberAllocationCongr ((Equiv.sumComm (Fin s) ((P).Pair × Bool)).trans
      (actualSideOrMarkEquiv q)) (Sum.elim id (endpointSideLabel q)) Sigma.fst
    (fun i => by cases i with
      | inl r => rfl
      | inr p => exact pairSideCoordinate_face q p) n).trans
    (Equiv.subtypeEquivRight fun m => by
      simp only [fiberTotal_eq_optionTotal])

@[simp] theorem endpointSideAllocationEquiv_symm_side (n : Fin s → ℕ)
    (m : LiteralSideCounts (sideDimensions A) n) (p : (P).Pair × Bool) :
    ((endpointSideAllocationEquiv q n).symm m).val (Sum.inr p) =
      m.val ⟨(pairSideCoordinate q p).1, some (pairSideCoordinate q p).2⟩ := rfl

@[simp] theorem endpointSideAllocationEquiv_symm_mark (n : Fin s → ℕ)
    (m : LiteralSideCounts (sideDimensions A) n) (r : Fin s) :
    ((endpointSideAllocationEquiv q n).symm m).val (Sum.inl r) =
      m.val ⟨r, none⟩ := rfl


local notation "d" => sideDimensions (representative q)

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
  conv_rhs =>
    unfold endpointSectorCoefficient
    rw [Finset.sum_comm, Finset.sum_comm_cycle]
  simp_rw [← Finset.mul_sum, sum_sector_edge_products]
  rw [absorbedEndpointDiagramCount]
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
    rw [← pow_add, sum_grades q m]
  change (∏ r, rho K ^ (m.val ⟨r, none⟩) * c r) *
      (∏ p, w p * rho K ^ (g (p, false) + g (p, true))) = _
  simp only [e, endpointSideAllocationEquiv_symm_mark, endpointSideAllocationEquiv_symm_side]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  change (rho K ^ (∑ r, m.val ⟨r, none⟩) * ∏ r, c r) *
    ((∏ p, w p) * rho K ^ (∑ p, (g (p, false) + g (p, true)))) =
      rho K ^ (∑ r, n r) * ((∏ r, c r) * ∏ p, w p)
  rw [← hpow]
  ring

end
end GinibreProducts.Limits.RetainedGraphIntegral
