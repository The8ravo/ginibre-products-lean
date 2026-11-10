import GinibreProducts.Ribbon.AnnulusEndpointCharts
import GinibreProducts.Ribbon.BivalentAnnulusCoordinates
import GinibreProducts.Ribbon.BivalentMarkedMaps

set_option autoImplicit false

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
  Equiv.ofBijective (fun b => (e (a, b)).2) (by
    constructor
    · intro b c h
      exact congrArg Prod.snd (e.injective (Prod.ext ((hv (a, b)).trans (hv (a, c)).symm) h))
    · intro b
      obtain ⟨⟨a', c⟩, h⟩ := e.surjective (v a, b)
      have ha : a' = a := v.injective ((hv _).symm.trans (congrArg Prod.fst h))
      subst a'
      exact ⟨c, congrArg Prod.snd h⟩)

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

