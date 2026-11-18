import GinibreProducts.Ribbon.AnnulusEndpointCharts
import GinibreProducts.Ribbon.BivalentMarkedMaps
import GinibreProducts.Ribbon.FaceOrientation

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FlagMap

private def coordinateEquiv {β : Type} {s : Setoid (Bool × Bool × Bool)}
    (coord : Bool × Bool × Bool → β) (chooseFlag : β → Bool × Bool × Bool)
    (hr : ∀ x y, s x y ↔ coord x = coord y) (hs : Function.RightInverse chooseFlag coord) :
    Quotient s ≃ β :=
  (Quotient.congrRight (r' := Setoid.ker coord) hr).trans
    (Setoid.quotientKerEquivOfRightInverse coord chooseFlag hs)

/-- The physical edge bit is the parity of the vertex and half-edge bits. -/
def twoVertexAnnulusEdgeEquiv : twoVertexAnnulus.Edge ≃ Bool := by
  let bit (x : Bool × Bool × Bool) := Bool.xor x.1 x.2.1
  refine coordinateEquiv bit (fun e => (e, false, false)) ?_ (by intro e; cases e <;> rfl)
  intro x y
  constructor
  · intro h
    exact Setoid.eqvGen_le (s := Setoid.ker bit) (by
      rintro ⟨v, d, c⟩ _ (rfl | rfl)
      · cases v <;> cases d <;> rfl
      · rfl) h
  · have hroot (z : Bool × Bool × Bool) : twoVertexAnnulus.edgeSetoid (bit z, false, false) z := by
      obtain ⟨v, d, c⟩ := z
      cases v <;> cases d <;> cases c <;> first
      | exact twoVertexAnnulus.edgeSetoid.refl _
      | exact twoVertexAnnulus.edge_r0 _
      | exact twoVertexAnnulus.edge_r2 _
      | exact twoVertexAnnulus.edgeSetoid.trans (twoVertexAnnulus.edge_r0 _)
          (twoVertexAnnulus.edge_r2 (_, true, false))
    intro h
    exact twoVertexAnnulus.edgeSetoid.trans (twoVertexAnnulus.edgeSetoid.symm (hroot x))
      (h ▸ hroot y)

@[simp] theorem twoVertexAnnulusEdgeEquiv_mk (x : Bool × Bool × Bool) :
    twoVertexAnnulusEdgeEquiv (Quotient.mk _ x) = Bool.xor x.1 x.2.1 := rfl

/-- A half-edge remembers its vertex and its direction bit. -/
def twoVertexAnnulusHalfedgeEquiv : twoVertexAnnulus.Halfedge ≃ Bool × Bool :=
  twoVertexAnnulus.bivalentHalfedgeEquiv (Equiv.refl _) (fun _ => rfl)

@[simp] theorem twoVertexAnnulusHalfedgeEquiv_mk (x : Bool × Bool × Bool) :
    twoVertexAnnulusHalfedgeEquiv (Quotient.mk _ x) = (x.1, x.2.1) := rfl

/-- An edge side remembers its physical edge and its face. -/
def twoVertexAnnulusSideEquiv : twoVertexAnnulus.Side ≃ Bool × Bool := by
  refine coordinateEquiv (fun x => (Bool.xor x.1 x.2.1, x.2.2))
    (fun p => (p.1, false, p.2)) ?_ (by rintro ⟨e, c⟩; cases e <;> rfl)
  intro x y
  change (x = y ∨ twoVertexAnnulus.r0 x = y) ↔
    (Bool.xor x.1 x.2.1, x.2.2) = (Bool.xor y.1 y.2.1, y.2.2)
  revert x y
  decide

@[simp] theorem twoVertexAnnulusSideEquiv_mk (x : Bool × Bool × Bool) :
    twoVertexAnnulusSideEquiv (Quotient.mk _ x) = (Bool.xor x.1 x.2.1, x.2.2) := rfl

/-- The second mark reverses its face direction exactly when its bit is true. -/
def twoVertexAnnulusOrientation (b : Bool) : FaceOrientation twoVertexAnnulus where
  endpoint x := Bool.xor x.2.1 (x.2.2 && b)
  along := by rintro ⟨v, d, c⟩; cases d <;> cases c <;> cases b <;> rfl
  corner := by rintro ⟨v, d, c⟩; cases d <;> cases c <;> cases b <;> rfl

/-- Index oriented starts by physical edge and face. Face zero goes from
vertex `edge` and face one goes from vertex `xor edge b`. -/
def twoVertexAnnulusStartEquiv (b : Bool) : (twoVertexAnnulusOrientation b).StartFlag ≃ Bool × Bool where
  toFun f := (Bool.xor f.val.1 f.val.2.1, f.val.2.2)
  invFun p := ⟨(Bool.xor p.1 (p.2 && b), p.2 && b, p.2), by
    rcases p with ⟨e, c⟩
    cases c <;> cases b <;> rfl⟩
  left_inv := by
    rintro ⟨⟨v, d, c⟩, h⟩
    apply Subtype.ext
    change Bool.xor d (c && b) = false at h
    change (Bool.xor (Bool.xor v d) (c && b), c && b, c) = (v, d, c)
    revert h
    cases v <;> cases d <;> cases c <;> cases b <;> decide
  right_inv := by rintro ⟨e, c⟩; cases e <;> cases c <;> cases b <;> rfl

@[simp] theorem twoVertexAnnulusStartEquiv_symm_val (b : Bool) (p : Bool × Bool) :
    ((twoVertexAnnulusStartEquiv b).symm p).val = (Bool.xor p.1 (p.2 && b), p.2 && b, p.2) := rfl

end GinibreProducts.Ribbon.FlagMap

namespace GinibreProducts.Ribbon.RetainedTracePacket
noncomputable section

open ActualMapClass FlagMap

variable (q : RetainedMapIndex 2 0)
local notation "P" => presentation q
local notation "O" => markedPresentationOrientation q

local instance twoVertexTransportHalfedgeFintype : Fintype (representative q).map.Halfedge :=
  (representative q).map.toMultigraph.dartFintype

private def markAt (relative : Bool) (j : Fin 2) : Bool × Bool × Bool :=
  if j = 0 then (false, false, false) else (true, relative, true)

private theorem markAt_face (relative : Bool) (j : Fin 2) : (markAt relative j).2.2 = finTwoEquiv j := by
  fin_cases j <;> rfl

private theorem exists_twoVertexPresentationIso (hE : q.1.val = 2) :
    ∃ (relative : Bool) (e : FlagIso twoVertexAnnulus (P).flagMap),
      ∀ j, e.equiv (markAt relative j) = markedPresentationMarks q j := by
  rcases q with ⟨⟨E, hq⟩, c⟩
  change E = 2 at hE
  subst E
  let q : RetainedMapIndex 2 0 := ⟨⟨2, hq⟩, c⟩
  obtain ⟨b, e, he₀, he₁⟩ := (representative q).exists_twoVertexAnnulusIso_two_faces
  refine ⟨b, e.trans (presentationChart q), ?_⟩
  intro j
  fin_cases j
  · exact congrArg (presentationChart q).equiv he₀
  · exact congrArg (presentationChart q).equiv he₁

private def sliceEquiv {α β : Type} (e : α × Bool ≃ β × Bool) (v : α ≃ β)
    (hv : ∀ x, (e x).1 = v x.1) (a : α) : Bool ≃ Bool :=
  Equiv.ofBijective (fun b => (e (a, b)).2) <|
    (Finite.injective_iff_bijective).mp fun b c h =>
      congrArg Prod.snd (e.injective (Prod.ext ((hv (a, b)).trans (hv (a, c)).symm) h))

/-- A marked annulus isomorphism gives the required endpoint coordinates. -/
theorem nonempty_twoVertexEndpointChart_of_presentationIso (relative : Bool)
    (e : FlagIso twoVertexAnnulus (P).flagMap)
    (hzero : e.equiv (false, false, false) = markedPresentationMarks q 0)
    (hone : e.equiv (true, relative, true) = markedPresentationMarks q 1) :
    Nonempty (TwoVertexEndpointChart q relative) := by
  have hmarks : ∀ j, e.equiv (markAt relative j) = markedPresentationMarks q j :=
    Fin.forall_fin_two.mpr ⟨hzero, hone⟩
  let edges := ((P).edgeEquiv.symm.trans e.symm.edgeEquiv).trans twoVertexAnnulusEdgeEquiv
  let darts := ((P).halfedgeEquiv.symm.trans e.symm.halfedgeEquiv).trans twoVertexAnnulusHalfedgeEquiv
  let pairedSides := (MarkedSideIncidence.sideEquiv P).trans
    (e.symm.sideEquiv.trans twoVertexAnnulusSideEquiv)
  let x (p : (P).Pair × Bool) := e.equiv.symm (pairSideRows q p).val
  have hsideEdge (p : (P).Pair × Bool) : (pairedSides p).1 = edges p.1 := by
    have h (s : twoVertexAnnulus.Side) : (twoVertexAnnulusSideEquiv s).1 =
        twoVertexAnnulusEdgeEquiv (twoVertexAnnulus.sideEdge s) := by
      induction s using Quotient.inductionOn with
      | h f => rfl
    calc
      _ = twoVertexAnnulusEdgeEquiv
          (twoVertexAnnulus.sideEdge (e.symm.sideEquiv (MarkedSideIncidence.sideEquiv P p))) := h _
      _ = _ := by
        rw [← e.symm.sideEdge_compat]
        exact congrArg (fun a => twoVertexAnnulusEdgeEquiv (e.symm.edgeEquiv a))
          ((P).edgeEquiv.injective (by simp))
  let sides := sliceEquiv pairedSides edges hsideEdge
  have hpair (p : (P).Pair × Bool) : pairedSides p = (edges p.1, sides p.1 p.2) :=
    Prod.ext (hsideEdge p) rfl
  have hsideStart (p : (P).Pair × Bool) :
      pairedSides p = (Bool.xor (x p).1 (x p).2.1, (x p).2.2) := by
    have hp : (O).sideStartEquiv.symm (pairSideRows q p) = MarkedSideIncidence.sideEquiv P p := by
      simp [pairSideRows]
    change twoVertexAnnulusSideEquiv (e.symm.sideEquiv (MarkedSideIncidence.sideEquiv P p)) = _
    rw [← hp, FaceOrientation.sideStartEquiv_symm_apply, FlagIso.sideEquiv_mk,
      twoVertexAnnulusSideEquiv_mk]
    rfl
  have hOrient : ∀ f, (O).endpoint (e.equiv f) = (twoVertexAnnulusOrientation relative).endpoint f :=
    orientation_compat q twoVertexAnnulus (twoVertexAnnulusOrientation relative) (markAt relative)
      (fun f => ⟨finTwoEquiv.symm f.2.2, (twoVertexAnnulus_faceSetoid_iff _ _).mpr (by simp [markAt_face])⟩)
      (by intro j; fin_cases j <;> cases relative <;> rfl) e hmarks
  have hcoord (p : (P).Pair × Bool) : x p =
      (Bool.xor (edges p.1) (sides p.1 p.2 && relative), sides p.1 p.2 && relative, sides p.1 p.2) := by
    let a : (twoVertexAnnulusOrientation relative).StartFlag := ⟨x p, by
      rw [← hOrient, show e.equiv (x p) = (pairSideRows q p).val from e.equiv.apply_symm_apply _]
      exact (pairSideRows q p).property⟩
    have ha : twoVertexAnnulusStartEquiv relative a = (edges p.1, sides p.1 p.2) :=
      (hsideStart p).symm.trans (hpair p)
    have hv := congrArg Subtype.val ((twoVertexAnnulusStartEquiv relative).symm_apply_apply a)
    rw [ha, twoVertexAnnulusStartEquiv_symm_val] at hv
    exact hv.symm
  have hdart (f : (P).Flag) : darts f.1 = ((e.equiv.symm f).1, (e.equiv.symm f).2.1) := by
    have hq : (P).halfedgeEquiv.symm f.1 = Quotient.mk (P).flagMap.halfedgeSetoid f :=
      (P).halfedgeEquiv.injective (by rcases f with ⟨d, b⟩; simp)
    change twoVertexAnnulusHalfedgeEquiv (e.symm.halfedgeEquiv ((P).halfedgeEquiv.symm f.1)) = _
    rw [hq, FlagIso.halfedgeEquiv_mk, twoVertexAnnulusHalfedgeEquiv_mk]
    rfl
  have hdart1 (f : (P).Flag) : darts ((P).flagMap.r1 f).1 = ((darts f.1).1, !(darts f.1).2) := by
    have hm := congrArg (fun z : Bool × Bool × Bool => (z.1, z.2.1)) (e.symm.map1 f)
    exact (hdart _).trans (hm.trans (congrArg (fun z : Bool × Bool => (z.1, !z.2)) (hdart f).symm))
  have hpartner (d : (representative q).map.Halfedge) : darts ((P).partner d) =
      (!(darts d).1, !(darts d).2) := by
    change darts ((P).flagMap.r0 (d, false)).1 = _
    have hm := congrArg (fun z : Bool × Bool × Bool => (z.1, z.2.1)) (e.symm.map0 (d, false))
    exact (hdart _).trans (hm.trans (congrArg (fun z : Bool × Bool => (!z.1, !z.2)) (hdart (d, false)).symm))
  have hedges (p : (P).Pair) : edges p = Bool.xor (darts ((P).pairRep p)).1 (darts ((P).pairRep p)).2 := by
    have hq : (P).edgeEquiv.symm p = Quotient.mk (P).flagMap.edgeSetoid ((P).pairRep p, false) :=
      (P).edgeEquiv.injective (by
        rw [Equiv.apply_symm_apply, VertexPresentation.Data.edgeEquiv_mk]
        exact ((P).pairOfDart_pairRep p).symm)
    change twoVertexAnnulusEdgeEquiv (e.symm.edgeEquiv ((P).edgeEquiv.symm p)) = _
    rw [hq, FlagIso.edgeEquiv_mk, twoVertexAnnulusEdgeEquiv_mk, hdart ((P).pairRep p, false)]
    rfl
  have hlabel (f : (P).Flag) : faceLabels q (Quotient.mk (P).flagMap.faceSetoid f) =
      finTwoEquiv.symm (e.equiv.symm f).2.2 := by
    let j := finTwoEquiv.symm (e.equiv.symm f).2.2
    have hf : twoVertexAnnulus.faceSetoid (e.equiv.symm f) (markAt relative j) :=
      (twoVertexAnnulus_faceSetoid_iff _ _).mpr (by simp [j, markAt_face])
    have he := congrArg e.faceEquiv (Quotient.sound hf)
    rw [FlagIso.faceEquiv_mk, FlagIso.faceEquiv_mk, Equiv.apply_symm_apply, hmarks] at he
    rw [he, faceLabels_mark]
  have hmarked (j : Fin 2) : x (diagramMark q j) = markAt relative j := by
    unfold x diagramMark
    rw [Equiv.apply_symm_apply]
    change e.equiv.symm (markedPresentationMarks q j) = _
    rw [← hmarks, Equiv.symm_apply_apply]
  refine ⟨{
    edges := edges
    darts := darts
    sides := sides
    rotation_eq := fun d => hdart1 (d, true)
    side_label := ?_
    edge_darts := ?_
    corner_darts := ?_
    mark_zero := ?_
    mark_one := ?_ }⟩
  · intro p
    change faceLabels q (Quotient.mk (P).flagMap.faceSetoid (pairSideRows q p).val) = _
    rw [hlabel, show (e.equiv.symm (pairSideRows q p).val).2.2 = (x p).2.2 from rfl, hcoord]
  · intro a
    change (darts ((P).pairRep a) = _ ∧ darts ((P).partner ((P).pairRep a)) = _) ∨
      (darts ((P).partner ((P).pairRep a)) = _ ∧ darts ((P).pairRep a) = _)
    rw [hpartner, hedges]
    cases darts ((P).pairRep a) with
    | mk v d => cases v <;> cases d <;> decide
  · intro a b
    dsimp only
    have hd := hdart (pairSideRows q (a, (sides a).symm b)).val
    change _ = ((x (a, (sides a).symm b)).1, (x (a, (sides a).symm b)).2.1) at hd
    simp only [hcoord, Equiv.apply_symm_apply] at hd
    exact ⟨hd, (hdart1 _).trans (congrArg (fun z : Bool × Bool => (z.1, !z.2)) hd)⟩
  · apply pairedSides.injective
    rw [hsideStart, hmarked, hpair]
    simp [markAt]
  · apply pairedSides.injective
    rw [hsideStart, hmarked, hpair]
    simp [markAt]

/-- Every two-edge annular index has an endpoint chart. -/
theorem exists_twoVertexEndpointChart (hE : q.1.val = 2) :
    ∃ relative : Bool, Nonempty (TwoVertexEndpointChart q relative) := by
  obtain ⟨relative, e, hmarks⟩ := exists_twoVertexPresentationIso q hE
  exact ⟨relative, nonempty_twoVertexEndpointChart_of_presentationIso q relative e
    (hmarks 0) (hmarks 1)⟩

end
end GinibreProducts.Ribbon.RetainedTracePacket

