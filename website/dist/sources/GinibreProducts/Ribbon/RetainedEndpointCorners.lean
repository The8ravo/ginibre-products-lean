import GinibreProducts.Decorations.PairEndpoints
import GinibreProducts.Ribbon.RetainedTracePacket
import GinibreProducts.Ribbon.EdgeSubdivisionEndpointColors
import GinibreProducts.Ribbon.EdgeSubdivisionOrder
import GinibreProducts.Ribbon.EndpointCorner
import Mathlib.Data.Fin.Rev
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

/-! Each partner orbit has two sides in the actual flag quotient. -/


namespace GinibreProducts.Ribbon.MarkedSideIncidence
noncomputable section

variable {Dart : Type} (P : VertexPresentation.Data Dart)

/-- The two side occurrences over an actual partner orbit. -/
def sideOfPair (p : P.Pair × Bool) : P.flagMap.Side :=
  Quotient.mk P.flagMap.sideSetoid (P.pairRep p.1, p.2)

theorem sideOfPair_injective : Function.Injective (sideOfPair P) := by
  rintro ⟨e, a⟩ ⟨f, b⟩ h
  have hr := Quotient.exact h
  change (P.pairRep e, a) = (P.pairRep f, b) ∨
    P.edgeMove (P.pairRep e, a) = (P.pairRep f, b) at hr
  rcases hr with hr | hr
  · have hef : e = f := by
      simpa only [VertexPresentation.Data.pairOfDart_pairRep] using
        congrArg P.pairOfDart (congrArg Prod.fst hr)
    have hab : a = b := congrArg (fun z : Dart × Bool => z.2) hr
    exact Prod.ext hef hab
  · have hrep : P.partner (P.pairRep e) = P.pairRep f := congrArg Prod.fst hr
    have hef : e = f := by
      simpa only [VertexPresentation.Data.pairOfDart_partner,
        VertexPresentation.Data.pairOfDart_pairRep] using congrArg P.pairOfDart hrep
    subst f
    exact False.elim (P.partner_free (P.pairRep e) hrep)

theorem sideOfPair_surjective : Function.Surjective (sideOfPair P) := by
  intro q
  refine Quotient.inductionOn q ?_
  rintro ⟨d, b⟩
  obtain ⟨⟨e, a⟩, hd⟩ := P.pairEndpoint_surjective d
  cases a with
  | false =>
      refine ⟨(e, b), ?_⟩
      change P.pairRep e = d at hd
      subst d
      rfl
  | true =>
      refine ⟨(e, Bool.xor b (P.twist (P.pairRep e))), ?_⟩
      change P.partner (P.pairRep e) = d at hd
      subst d
      apply Quotient.sound
      apply Or.inr
      change (P.partner (P.pairRep e),
        Bool.xor (Bool.xor b (P.twist (P.pairRep e))) (P.twist (P.pairRep e))) =
          (P.partner (P.pairRep e), b)
      cases b <;> cases P.twist (P.pairRep e) <;> rfl

/-- A literal bijection with the actual side quotient; no side chart is
assumed. The Boolean is a side coordinate at the chosen orbit representative. -/
def sideEquiv : P.Pair × Bool ≃ P.flagMap.Side :=
  Equiv.ofBijective (sideOfPair P)
    ⟨sideOfPair_injective P, sideOfPair_surjective P⟩

@[simp] theorem sideEquiv_apply (e : P.Pair) (b : Bool) :
    sideEquiv P (e, b) =
      Quotient.mk P.flagMap.sideSetoid (P.pairRep e, b) := rfl

@[simp] theorem sideEquiv_edge (p : P.Pair × Bool) :
    P.edgeEquiv (P.flagMap.sideEdge (sideEquiv P p)) = p.1 := by
  rcases p with ⟨e, b⟩
  change P.pairOfDart (P.pairRep e) = e
  exact P.pairOfDart_pairRep e

end
end GinibreProducts.Ribbon.MarkedSideIncidence

section

/-! Retained corners and internal side corners of a subdivided diagram. -/

set_option quotPrecheck false

namespace GinibreProducts.Ribbon

namespace RibbonColoredContours.LevelData

variable {F : FiniteOrientedRibbon} {K : ℕ} (C : LevelData F K)

private theorem corner_previous_flag (a : F.orientation.StartFlag) :
    F.map.r1 a.val = F.map.r0 (C.previous a).val := by
  have h := congrArg Subtype.val (F.orientation.boundaryStep.apply_symm_apply a)
  change F.map.r1 (F.map.r0 (C.previous a).val) = a.val at h
  rw [← h, F.map.involutive1]

theorem corner_eq_fromOutward (a : F.orientation.StartFlag) :
    C.corner a = CornerFactors.fromOutward (C.startLevel a).val
      (C.rawColoring.raw (F.map.r1 a.val)) (C.rawColoring.raw a.val) := by
  rw [C.corner_previous_flag a, C.rawColoring.along]
  change C.corner a = CornerFactors.fromOutward (C.startLevel a).val
    (!(C.down (C.previous a))) (C.down a)
  cases hp : C.down (C.previous a) <;> cases ha : C.down a <;>
    simp [corner, passage, CornerFactors.fromOutward, hp, ha]

theorem corner_eq_fromHeights (a : F.orientation.StartFlag) :
    C.corner a = CornerFactors.fromHeights
      (C.startLevel (C.previous a)).val (C.startLevel a).val (C.endLevel a).val := by
  rw [C.corner_eq_fromOutward a, CornerFactors.fromHeights, C.raw_eq_level, C.raw_eq_level]
  rw [C.corner_previous_flag a, F.map.involutive0]
  change CornerFactors.fromOutward (C.startLevel a).val
    (decide ((C.startLevel (C.previous a)).val < (C.endLevel (C.previous a)).val))
    (decide ((C.endLevel a).val < (C.startLevel a).val)) = _
  rw [C.previous_endLevel]

end RibbonColoredContours.LevelData

namespace RetainedTracePacket
noncomputable section

open ActualMapClass SignedPairing

local instance endpointHalfedgeFintype {s h : ℕ} (q : RetainedMapIndex s h) :
    Fintype (representative q).map.Halfedge :=
  (representative q).map.toMultigraph.dartFintype

variable {s h K : ℕ} (q : RetainedMapIndex s h)
  (D : EdgeSubdivisionColors.Plan (presentation q) K)

local notation "O" => markedPresentationOrientation q
local notation "S" => auxiliaryRaw q D
local notation "P" => presentation q
local notation "Len" => D.sideLength O
local notation "Next" => edgeSubdivisionNext Len (D.sidePositive O) (O).boundaryStep
local notation "Pairing" => ((O).startPairing S).edgeSubdivisionPairing Len
  (D.pairLength O S) (D.sigma O)

/-- A side is indexed by its boundary orientation. The zero position is the
retained corner preceding the side, and the others are internal corners. -/
def sideRows : EdgeSubdivisionSlots (D.sideLength O) ≃ (ribbon q D).orientation.StartFlag :=
  (((O).startPairing S).edgeSubdivisionPairing (D.sideLength O)
    (D.pairLength O S) (D.sigma O)).startFlagEquiv
      (edgeSubdivisionNext (D.sideLength O) (D.sidePositive O) (O).boundaryStep)

theorem sideRows_start (a : (O).StartFlag) :
    (sideRows q D (edgeSubdivisionFirst (D.sideLength O) (D.sidePositive O) a)).val =
      endpointEmbedding q D a.val := by
  change _ = edgeSubdivisionFlagEmbedding (D.sideLength O) (D.sidePositive O)
    (((O).literalStartPairingFlagIso S).equiv a.val)
  have he : ((O).literalStartPairingFlagIso S).equiv a.val = (a, false) := by
    apply ((O).literalStartPairingFlagIso S).equiv.symm.injective
    rw [Equiv.symm_apply_apply, (O).literalStartPairingFlagIso_symm_start]
  rw [he]
  rfl

theorem sideRows_iterate (a : (O).StartFlag) (i : Fin (D.sideLength O a)) :
    ((ribbon q D).orientation.boundaryStep^[i.val])
      (sideRows q D (edgeSubdivisionFirst (D.sideLength O) (D.sidePositive O) a)) =
      sideRows q D ⟨a, i⟩ := by
  change (((Pairing).faceOrientation Next).boundaryStep^[i.val])
    ((Pairing).startFlagEquiv Next (edgeSubdivisionFirst Len (D.sidePositive O) a)) =
    (Pairing).startFlagEquiv Next ⟨a, i⟩
  rw [edgeSubdivision_boundary_iterate,
    edgeSubdivisionNext_iterate_lt _ _ _ a i.val i.isLt]

theorem sideRows_startLevel (a : (O).StartFlag) (i : Fin (D.sideLength O a)) :
    ((levels q D).startLevel (sideRows q D ⟨a, i⟩)).val = D.sideHeight O a i.val := by
  change D.sideHeight O a (i.val + if false then 1 else 0) = _
  rfl

theorem sideRows_endLevel (a : (O).StartFlag) (i : Fin (D.sideLength O a)) :
    ((levels q D).endLevel (sideRows q D ⟨a, i⟩)).val = D.sideHeight O a (i.val + 1) := rfl

theorem sideRows_previous (a : (O).StartFlag) (i : Fin (D.sideLength O a))
    (hi : 0 < i.val) :
    (levels q D).previous (sideRows q D ⟨a, i⟩) =
      sideRows q D ⟨a, ⟨i.val - 1, by omega⟩⟩ := by
  change (ribbon q D).orientation.boundaryStep.symm (sideRows q D ⟨a, i⟩) = _
  apply (ribbon q D).orientation.boundaryStep.injective
  rw [Equiv.apply_symm_apply]
  have hc : (i.val - 1) + 1 < D.sideLength O a := by have := i.isLt; omega
  change (Pairing).startFlagEquiv Next ⟨a, i⟩ =
    ((Pairing).faceOrientation Next).boundaryStep
      ((Pairing).startFlagEquiv Next ⟨a, ⟨i.val - 1, by omega⟩⟩)
  rw [boundaryStep_startFlag, edgeSubdivisionNext_interior _ _ _ a _ hc]
  congr 1
  apply edgeSubdivisionSlot_ext
  · rfl
  · change i.val = i.val - 1 + 1
    omega

/-- Both ends of a retained corner use the same literal incidence signs as
the endpoint assignment. The two half-edges of a loop are still distinct. -/
theorem retained_corner (a : (O).StartFlag) :
    (levels q D).corner (sideRows q D
      (edgeSubdivisionFirst (D.sideLength O) (D.sidePositive O) a)) =
      CornerFactors.fromOutward (D.colors ((presentation q).dartVertex a.val.1)).val
        (D.outwardSign ((presentation q).flagMap.r1 a.val).1) (D.outwardSign a.val.1) := by
  rw [RibbonColoredContours.LevelData.corner_eq_fromOutward]
  change CornerFactors.fromOutward
    ((levels q D).flagLevel
      (sideRows q D (edgeSubdivisionFirst (D.sideLength O) (D.sidePositive O) a)).val).val
    ((levels q D).rawColoring.raw ((ribbon q D).map.r1
      (sideRows q D (edgeSubdivisionFirst (D.sideLength O) (D.sidePositive O) a)).val))
    ((levels q D).rawColoring.raw
      (sideRows q D (edgeSubdivisionFirst (D.sideLength O) (D.sidePositive O) a)).val) = _
  rw [sideRows_start]
  change CornerFactors.fromOutward
    ((D.levelData O S).level (Quotient.mk _ (D.endpointEmbedding O S a.val))).val
    ((D.levelData O S).rawColoring.raw
      ((D.subdivision O S).map.r1 (D.endpointEmbedding O S a.val)))
    ((D.levelData O S).rawColoring.raw (D.endpointEmbedding O S a.val)) = _
  rw [← D.endpointEmbedding_corner O S a.val, D.levelData_endpoint O S a.val,
    D.raw_eq_outwardSign O S, D.raw_eq_outwardSign O S]

theorem internal_corner (a : (O).StartFlag) (i : Fin (D.sideLength O a))
    (hi : 0 < i.val) :
    (levels q D).corner (sideRows q D ⟨a, i⟩) =
      CornerFactors.fromHeights (D.sideHeight O a (i.val - 1)) (D.sideHeight O a i.val)
        (D.sideHeight O a (i.val + 1)) := by
  rw [RibbonColoredContours.LevelData.corner_eq_fromHeights,
    sideRows_previous q D a i hi, sideRows_startLevel, sideRows_startLevel, sideRows_endLevel]

def sideLabel (a : (O).StartFlag) : Fin s :=
  faceLabels q (Quotient.mk (presentation q).flagMap.faceSetoid a.val)

variable (hs : 0 < s)

theorem sideRows_label (a : (O).StartFlag) (i : Fin (D.sideLength O a)) :
    (frame hs q D).label (sideRows q D ⟨a, i⟩) = sideLabel q a := by
  rw [← sideRows_iterate]
  have label_iterate (a : (ribbon q D).orientation.StartFlag) (n : ℕ) :
      (frame hs q D).label (((ribbon q D).orientation.boundaryStep^[n]) a) =
        (frame hs q D).label a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', (frame hs q D).label_next, ih]
  rw [label_iterate]
  let R := recovery hs q D
  change faceLabels q (R.iso.faceEquiv (R.transport.faces (Quotient.mk _
    (sideRows q D (edgeSubdivisionFirst (D.sideLength O) (D.sidePositive O) a)).val))) =
      sideLabel q a
  have he := R.inclusion_eq (R.iso.equiv.symm a.val)
  rw [R.iso.equiv.apply_symm_apply] at he
  rw [sideRows_start, ← he, R.transport.face_inclusion, FlagIso.faceEquiv_mk,
    R.iso.equiv.apply_symm_apply]
  rfl

def retainedMark (j : Fin s) : (O).StartFlag :=
  ⟨markedPresentationMarks q j, markedPresentationOrientation_mark q j⟩

theorem sideRows_mark (j : Fin s) :
    (frame hs q D).mark j = sideRows q D
      (edgeSubdivisionFirst (D.sideLength O) (D.sidePositive O) (retainedMark q j)) := by
  apply Subtype.ext
  exact (sideRows_start q D (retainedMark q j)).symm

/-- Both sides of each edge are distinct, even when their face labels agree. -/
def pairSideRows : (P).Pair × Bool ≃ (O).StartFlag :=
  (MarkedSideIncidence.sideEquiv P).trans (O).sideStartEquiv

theorem pairSideRows_val (p : (P).Pair × Bool) :
    ((pairSideRows q) p).val =
      InvolutionPairColoring.start (P).flagMap.r0 (O).endpoint ((P).pairRep p.1, p.2) := rfl

/-- The representative edge word runs backwards on a side exactly when the
face chooses its opposite start flag. -/
def pairSideReversed (p : (P).Pair × Bool) : Bool :=
  (O).endpoint ((P).pairRep p.1, p.2)

private theorem pairSideRows_dart (p : (P).Pair × Bool) :
    (pairSideRows q p).val.1 = (P).pairEndpoint p.1 (pairSideReversed q p) := by
  rw [pairSideRows_val]
  unfold InvolutionPairColoring.start pairSideReversed VertexPresentation.Data.pairEndpoint
  split_ifs <;> rfl

theorem pairSideLength (p : (P).Pair × Bool) :
    D.sideLength O (pairSideRows q p) = D.length p.1 := by
  rw [EdgeSubdivisionColors.Plan.sideLength, pairSideRows_dart,
    EdgeSubdivisionColors.Plan.dartLength, (P).pairOfDart_pairEndpoint]

theorem pairSideHeight (p : (P).Pair × Bool) (i : ℕ) (_hi : i ≤ D.length p.1) :
    D.sideHeight O (pairSideRows q p) i =
      D.baseHeight p.1 (if pairSideReversed q p then D.length p.1 - i else i) := by
  rw [EdgeSubdivisionColors.Plan.sideHeight, pairSideRows_dart,
    EdgeSubdivisionColors.Plan.dartHeight, D.endpointBit_pairEndpoint,
    EdgeSubdivisionColors.Plan.dartLength, (P).pairOfDart_pairEndpoint]

private def interiorEquiv (L : ℕ) (rev : Bool) : Equiv.Perm (Fin (L - 1)) :=
  if rev then Fin.revPerm else Equiv.refl _

private theorem interiorEquiv_succ (L : ℕ) (rev : Bool) (i : Fin (L - 1)) :
    (interiorEquiv L rev i).val + 1 = if rev then L - (i.val + 1) else i.val + 1 := by
  cases rev with
  | false => rfl
  | true =>
      change (Fin.rev i).val + 1 = L - (i.val + 1)
      rw [Fin.val_rev]
      have := i.isLt
      omega

private def pairSidePositions (p : (P).Pair × Bool) :
    Option (Fin (D.length p.1 - 1)) ≃ Fin (D.sideLength O (pairSideRows q p)) :=
  (Equiv.optionCongr (interiorEquiv (D.length p.1) (pairSideReversed q p))).trans
    ((finSuccEquiv (D.length p.1 - 1)).symm.trans
      (finCongr (by have := D.positive p.1; rw [pairSideLength]; omega)))

/-- These coordinates use the same representative-word positions on the two
sides. The one distinguished position is the retained corner. -/
def diagramRows :
    (Σ p : (P).Pair × Bool, Option (Fin (D.length p.1 - 1))) ≃
      (ribbon q D).orientation.StartFlag :=
  (Equiv.sigmaCongr (pairSideRows q) (pairSidePositions q D)).trans (sideRows q D)

theorem diagramRows_none (p : (P).Pair × Bool) :
    diagramRows q D ⟨p, none⟩ =
      sideRows q D (edgeSubdivisionFirst (D.sideLength O) (D.sidePositive O)
        (pairSideRows q p)) := rfl

theorem diagramRows_label (p : (P).Pair × Bool) (i : Option (Fin (D.length p.1 - 1))) :
    (frame hs q D).label (diagramRows q D ⟨p, i⟩) = sideLabel q (pairSideRows q p) :=
  sideRows_label q D hs (pairSideRows q p) (pairSidePositions q D p i)

theorem diagramRows_mark (j : Fin s) :
    (frame hs q D).mark j = diagramRows q D ⟨(pairSideRows q).symm (retainedMark q j), none⟩ := by
  rw [diagramRows_none, Equiv.apply_symm_apply, sideRows_mark]

theorem diagramRows_retained (p : (P).Pair × Bool) :
    (levels q D).corner (diagramRows q D ⟨p, none⟩) =
      CornerFactors.fromOutward (D.colors ((P).dartVertex ((pairSideRows q p).val).1)).val
        (D.outwardSign ((P).flagMap.r1 (pairSideRows q p).val).1)
        (D.outwardSign (pairSideRows q p).val.1) := by
  rw [diagramRows_none, retained_corner]

theorem diagramRows_internal (p : (P).Pair × Bool) (i : Fin (D.length p.1 - 1)) :
    (levels q D).corner (diagramRows q D ⟨p, some i⟩) =
      CornerFactors.fromHeights (D.baseHeight p.1 i.val) (D.baseHeight p.1 (i.val + 1))
        (D.baseHeight p.1 (i.val + 2)) := by
  let a := pairSideRows q p
  let j := pairSidePositions q D p (some i)
  have hj : j.val = if pairSideReversed q p then D.length p.1 - (i.val + 1)
      else i.val + 1 := interiorEquiv_succ _ _ _
  have hi := i.isLt
  have hp : 0 < j.val := by rw [hj]; split_ifs <;> omega
  have hlen : D.sideLength O a = D.length p.1 := pairSideLength q D p
  have hlt : j.val < D.length p.1 := j.isLt.trans_le hlen.le
  change (levels q D).corner (sideRows q D ⟨a, j⟩) = _
  rw [internal_corner q D a j hp, pairSideHeight q D p _ (by omega),
    pairSideHeight q D p _ (by omega), pairSideHeight q D p _ (by omega)]
  cases hb : pairSideReversed q p with
  | false =>
      simp only [hb, Bool.false_eq_true, if_false] at hj ⊢
      rw [hj, show i.val + 1 - 1 = i.val by omega]
  | true =>
      simp only [hb, if_true] at hj ⊢
      rw [show D.length p.1 - (j.val - 1) = i.val + 2 by omega,
        show D.length p.1 - j.val = i.val + 1 by omega,
        show D.length p.1 - (j.val + 1) = i.val by omega]
      exact CornerFactors.fromHeights_reverse _ _ _

end
end RetainedTracePacket
end GinibreProducts.Ribbon

end
