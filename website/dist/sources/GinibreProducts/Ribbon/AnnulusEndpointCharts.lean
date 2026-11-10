import GinibreProducts.Ribbon.EndpointAssignments
import GinibreProducts.Ribbon.RetainedEndpointAbsorption
import GinibreProducts.Series.MarkedCycleTransfer

/-! Endpoint-state coordinates and the pointed corner weights for retained cycles. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.EdgeSubdivisionColors.EndpointAssignment

variable {Dart : Type} (P : VertexPresentation.Data Dart) (K : ℕ)

/-- Compatibility around each rotation orbit suffices to recover its color. -/
def equivStates :
    EndpointAssignment P K ≃
      {f : Dart → EdgeState K // ∀ d, (f d).sourceColor = (f (P.rotation d)).sourceColor} where
  toFun A := ⟨A.state, fun d => by rw [A.source_eq, A.source_eq, P.dartVertex_rotation]⟩
  invFun f := {
    colors := Quotient.lift (fun d => (f.val d).sourceColor) (by
      intro a b hab
      apply Setoid.eqvGen_le (s := Setoid.ker fun d => (f.val d).sourceColor) ?_ hab
      intro d e he
      subst e
      exact f.property d)
    state := f.val
    source_eq _ := rfl
  }
  left_inv A := by
    apply EndpointAssignment.ext
    · funext v
      refine Quotient.inductionOn v ?_
      exact A.source_eq
    · rfl
  right_inv _ := rfl

variable {ι : Type} (e : Dart ≃ ι) (rotate : ι → ι)
  (he : ∀ d, e (P.rotation d) = rotate (e d))

/-- Reindex the outward states in a chosen dart chart. -/
def equivStatesOn :
    EndpointAssignment P K ≃
      {f : ι → EdgeState K // ∀ i, (f i).sourceColor = (f (rotate i)).sourceColor} :=
  (equivStates P K).trans ((Equiv.arrowCongr e (Equiv.refl (EdgeState K))).subtypeEquiv
    (fun f => by
      constructor
      · intro h i
        have hi : e.symm (rotate i) = P.rotation (e.symm i) := by
          apply e.injective
          rw [Equiv.apply_symm_apply, he, Equiv.apply_symm_apply]
        change (f (e.symm i)).sourceColor = (f (e.symm (rotate i))).sourceColor
        rw [hi]
        exact h _
      · intro h d
        have hd := h (e d)
        change (f (e.symm (e d))).sourceColor = (f (e.symm (rotate (e d)))).sourceColor at hd
        rwa [← he, e.symm_apply_apply, e.symm_apply_apply] at hd))

@[simp] theorem equivStatesOn_apply (A : EndpointAssignment P K) (i : ι) :
    (equivStatesOn P K e rotate he A).val i = A.state (e.symm i) := rfl

end GinibreProducts.Ribbon.EdgeSubdivisionColors.EndpointAssignment

namespace GinibreProducts

private theorem reverse_reverse {K : ℕ} (s : EdgeState K) :
    reverseEdgeState (reverseEdgeState s) = s := by
  rcases s with ⟨i, b⟩
  simp [reverseEdgeState]

/-- The true dart points backward, so reversing its state gives the incoming state. -/
def loopCycleStateJoinEquiv (K : ℕ) :
    {f : Bool → EdgeState K // ∀ b, (f b).sourceColor = (f (!b)).sourceColor} ≃
      CycleStateJoin K where
  toFun f := ⟨(reverseEdgeState (f.val true), f.val false), by
    simpa only [EdgeState.targetColor_reverse, Bool.not_true] using f.property true⟩
  invFun p := ⟨fun b => if b then reverseEdgeState p.val.1 else p.val.2, by
    intro b
    cases b
    · simpa using p.property.symm
    · simpa using p.property⟩
  left_inv f := by
    apply Subtype.ext
    funext b
    cases b <;> simp [reverse_reverse]
  right_inv p := Subtype.ext (Prod.ext (reverse_reverse _) rfl)

def twoVertexCycleStateJoinEquiv (K : ℕ) :
    {f : Bool × Bool → EdgeState K //
      ∀ d, (f d).sourceColor = (f (d.1, !d.2)).sourceColor} ≃
      CycleStateJoin K × CycleStateJoin K := by
  let e : {f : Bool × Bool → EdgeState K //
      ∀ d, (f d).sourceColor = (f (d.1, !d.2)).sourceColor} ≃
      (Bool → {f : Bool → EdgeState K // ∀ b, (f b).sourceColor = (f (!b)).sourceColor}) :=
    ((Equiv.curry Bool Bool (EdgeState K)).subtypeEquiv (fun f => by
      constructor
      · exact fun h v b => h (v, b)
      · exact fun h d => h d.1 d.2)).trans Equiv.subtypePiEquivPi
  exact e.trans ((Equiv.piCongrRight fun _ : Bool => loopCycleStateJoinEquiv K).trans
    (Equiv.boolArrowEquivProd (CycleStateJoin K)))

end GinibreProducts

namespace GinibreProducts.Ribbon.RetainedTracePacket
noncomputable section

open ActualMapClass EdgeSubdivisionColors PowerSeries CornerFactors
open GinibreProducts.Series.GradedFiniteProducts
attribute [local instance] Classical.propDecidable

variable {s h K : ℕ} (q : RetainedMapIndex s h)

local instance cycleEndpointSeriesHalfedgeFintype : Fintype (representative q).map.Halfedge :=
  (representative q).map.toMultigraph.dartFintype

theorem endpointCornerSeries_eq_pointed_real
    (A : EndpointAssignment (presentation q) K) (p : (presentation q).Pair × Bool) :
    endpointCornerSeries q A p =
      let F := sideFactor K X (fussCatalanSeriesOver ℝ K) (retainedCorner q A p)
      if p ∈ Set.range (diagramMark q) then X * derivative ℝ F else F := by
  have hmap (f : PowerSeries ℕ) : PowerSeries.map (Nat.castRingHom ℝ) (derivative ℕ f) =
      derivative ℝ (PowerSeries.map (Nat.castRingHom ℝ) f) := by
    ext j
    simp [coeff_derivative]
  unfold endpointCornerSeries retainedSeries pointedFactors
  dsimp only
  split_ifs <;> simp [hmap, sideFactor, fussCatalanSeriesOver]

end
end GinibreProducts.Ribbon.RetainedTracePacket

namespace GinibreProducts.Ribbon.RetainedTracePacket
noncomputable section

open ActualMapClass

variable (q : RetainedMapIndex 2 0)

local instance : Fintype (representative q).map.Halfedge :=
  (representative q).map.toMultigraph.dartFintype

local notation "P" => presentation q

/-- With a single retained vertex, both marked corners meet the two loop darts. -/
structure LoopEndpointChart where
  edges : (P).Pair ≃ PUnit
  darts : (representative q).map.Halfedge ≃ Bool
  sides : (P).Pair → Bool ≃ Bool
  rotation_eq : ∀ d, darts ((P).rotation d) = !(darts d)
  side_label : ∀ p, endpointSideLabel q p = finTwoEquiv.symm (sides p.1 p.2)
  edge_darts : ∀ e, darts ((P).pairEndpoint e true) = !(darts ((P).pairEndpoint e false))
  corner_darts : ∀ p,
    darts ((P).flagMap.r1 (pairSideRows q p).val).1 = !(darts (pairSideRows q p).val.1)

/-- For two retained vertices, edge i is followed from dart (i,false) to
the other vertex's dart (!i,true). The relative orientation may shift the
second face's corner to the opposite endpoint. -/
structure TwoVertexEndpointChart (relative : Bool) where
  edges : (P).Pair ≃ Bool
  darts : (representative q).map.Halfedge ≃ Bool × Bool
  sides : (P).Pair → Bool ≃ Bool
  rotation_eq : ∀ d, darts ((P).rotation d) = ((darts d).1, !(darts d).2)
  side_label : ∀ p, endpointSideLabel q p = finTwoEquiv.symm (sides p.1 p.2)
  edge_darts : ∀ e,
    (darts ((P).pairEndpoint e false) = (edges e, false) ∧
      darts ((P).pairEndpoint e true) = (!(edges e), true)) ∨
    (darts ((P).pairEndpoint e true) = (edges e, false) ∧
      darts ((P).pairEndpoint e false) = (!(edges e), true))
  corner_darts : ∀ e b,
    let a := (pairSideRows q (e, (sides e).symm b)).val
    let i := Bool.xor (edges e) (b && relative)
    darts a.1 = (i, b && relative) ∧
      darts ((P).flagMap.r1 a).1 = (i, !(b && relative))
  mark_zero : diagramMark q 0 = (edges.symm false, (sides (edges.symm false)).symm false)
  mark_one : diagramMark q 1 = (edges.symm (!relative), (sides (edges.symm (!relative))).symm true)

end
end GinibreProducts.Ribbon.RetainedTracePacket
