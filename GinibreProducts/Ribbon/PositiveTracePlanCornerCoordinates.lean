import GinibreProducts.Ribbon.PositiveTracePacket
import GinibreProducts.Ribbon.EdgeSubdivisionEndpointColors
import GinibreProducts.Ribbon.SuppressionCornerCoordinates
import GinibreProducts.Ribbon.EdgeSubdivisionLengthInverse
import GinibreProducts.Ribbon.OpenChainCornerLists
import GinibreProducts.Decorations.GraphCoefficientEnvelope
import GinibreProducts.Ribbon.OwnedCornerSeries

/-!
# Literal corner coordinates of an independent positive edge plan

Each marked graph side owns precisely one retained corner and the ordered
internal occurrences of its own edge word. The face direction determines
the possible reversal; the fibre and its corner labels are derived from
the same actual suppression history used by the packet decoder.
-/

set_option autoImplicit false
set_option quotPrecheck false
open scoped BigOperators

namespace GinibreProducts.Ribbon.PositiveTracePlanCorners
noncomputable section
attribute [local instance] Classical.propDecidable

open SignedPairing ColorChain CornerFactors OpenChainCornerLists OwnedCornerSeries
open Limits.ActualModerateGraphSum

private def positivePositionEquiv (L : ℕ) (hL : 0 < L) : Option (Fin (L - 1)) ≃ Fin L where
  toFun
    | none => ⟨0, hL⟩
    | some i => ⟨i.val + 1, by have := i.isLt; omega⟩
  invFun i := if hi : i.val = 0 then none else some ⟨i.val - 1, by have := i.isLt; omega⟩
  left_inv i := by
    cases i with
    | none => rfl
    | some i =>
        change (if hi : i.val + 1 = 0 then _ else _) = _
        rw [dif_neg (by omega : i.val + 1 ≠ 0)]
        apply congrArg some
        apply Fin.ext
        change i.val + 1 - 1 = i.val
        omega
  right_inv i := by
    by_cases hi : i.val = 0
    · simp only [dif_pos hi]
      exact Fin.ext hi.symm
    · simp only [dif_neg hi]
      apply Fin.ext
      change i.val - 1 + 1 = i.val
      omega

variable {E s V K : ℕ} {q : ActualMapClass.Classes E s V}
    (hs : 0 < s) (D : EdgeSubdivisionColors.Plan (presentation q) K)

local notation "P" => presentation q
local notation "O" => markedPresentationOrientation q
local notation "F" => PositiveTracePacket.ribbon D
local notation "A" => PositiveTracePacket.frame hs D
local notation "R" => PositiveTracePacket.recovery hs D
local notation "LD" => PositiveTracePacket.levels D
local notation "ℓ" => D.sideLength O
local notation "Nxt" => edgeSubdivisionNext ℓ (D.sidePositive O) (O).boundaryStep
local notation "Q" => ((O).startPairing (PositiveTracePacket.auxiliaryRaw D)).edgeSubdivisionPairing
  ℓ (D.pairLength O (PositiveTracePacket.auxiliaryRaw D)) (D.sigma O)

local instance planCornerStartFintype (G : FiniteOrientedRibbon) :
    Fintype G.orientation.StartFlag := Fintype.ofFinite _

/-- These are the original marked side coordinates, including its Boolean side. -/
def coreOwnerEquiv : (O).StartFlag ≃ Estimates.FaceSide (markedSideData q).d :=
  (O).sideStartEquiv.symm.trans (markedSideData q).sideSlots

def pairSideStart (p : (P).Pair × Bool) : (O).StartFlag :=
  (O).sideStartEquiv (MarkedSideIncidence.sideEquiv P p)

theorem coreOwnerEquiv_pairSideStart (p : (P).Pair × Bool) :
    coreOwnerEquiv (q := q) (pairSideStart (q := q) p) =
      (markedSideData q).incidence.sides p := by
  change (markedSideData q).sideSlots
    ((O).sideStartEquiv.symm ((O).sideStartEquiv (MarkedSideIncidence.sideEquiv P p))) = _
  rw [(O).sideStartEquiv.symm_apply_apply]
  rfl

/-- A literal segment position is the actual start flag of that same occurrence. -/
def slotStartEquiv : EdgeSubdivisionSlots ℓ ≃ (F).orientation.StartFlag := (Q).startFlagEquiv Nxt

@[simp] theorem slotStartEquiv_val (x : EdgeSubdivisionSlots ℓ) :
    (slotStartEquiv D x).val = (x, false) := rfl

private def recoveredStartEquiv : (O).StartFlag ≃ (A).terminal.orientation.StartFlag where
  toFun a := ⟨(A).iso.equiv.symm a.val, by
    have he := (A).endpoint ((A).iso.equiv.symm a.val)
    rw [(A).iso.equiv.apply_symm_apply] at he
    exact he.symm.trans a.property⟩
  invFun a := ⟨(A).iso.equiv a.val, ((A).endpoint a.val).trans a.property⟩
  left_inv a := Subtype.ext ((A).iso.equiv.apply_symm_apply a.val)
  right_inv a := Subtype.ext ((A).iso.equiv.symm_apply_apply a.val)

private theorem endpointEmbedding_start (a : (O).StartFlag) :
    PositiveTracePacket.endpointEmbedding D a.val = (edgeSubdivisionFirst ℓ (D.sidePositive O) a, false) := by
  let e := (O).literalStartPairingFlagIso (PositiveTracePacket.auxiliaryRaw D)
  have he := e.equiv.apply_symm_apply (a, false)
  rw [FaceOrientation.literalStartPairingFlagIso_symm_start] at he
  change edgeSubdivisionFlagEmbedding ℓ (D.sidePositive O) (e.equiv a.val) = _
  exact congrArg (edgeSubdivisionFlagEmbedding ℓ (D.sidePositive O)) he

private theorem recoveredStart_embedding (a : (O).StartFlag) :
    (A).transport.startFlagEmbedding (recoveredStartEquiv hs D a) =
      slotStartEquiv D (edgeSubdivisionFirst ℓ (D.sidePositive O) a) := by
  apply Subtype.ext
  change (R).transport.inclusion ((R).iso.equiv.symm a.val) = _
  rw [(R).inclusion_eq, (R).iso.equiv.apply_symm_apply, endpointEmbedding_start]
  rfl

private theorem recoveredStart_range :
    Set.range (A).transport.startFlagEmbedding =
      Set.range (edgeSubdivisionStartEmbedding ℓ (D.sidePositive O) (O).boundaryStep
        ((O).startPairing (PositiveTracePacket.auxiliaryRaw D))
        (D.pairLength O (PositiveTracePacket.auxiliaryRaw D)) (D.sigma O)) := by
  ext f
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨b, rfl⟩ := (recoveredStartEquiv hs D).surjective a
    exact ⟨b, (recoveredStart_embedding hs D b).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨recoveredStartEquiv hs D a, recoveredStart_embedding hs D a⟩

private theorem recoveredStart_width (a : (O).StartFlag) :
    (A).transport.returnWidth (recoveredStartEquiv hs D a) = ℓ a := by
  have he := edgeSubdivision_boundary_firstReturn ℓ (D.sidePositive O) (O).boundaryStep
    ((O).startPairing (PositiveTracePacket.auxiliaryRaw D))
    (D.pairLength O (PositiveTracePacket.auxiliaryRaw D)) (D.sigma O) a
  change FirstReturn.IsFirst (F).orientation.boundaryStep
    (Set.range (edgeSubdivisionStartEmbedding ℓ (D.sidePositive O) (O).boundaryStep
      ((O).startPairing (PositiveTracePacket.auxiliaryRaw D))
      (D.pairLength O (PositiveTracePacket.auxiliaryRaw D)) (D.sigma O)))
    (slotStartEquiv D (edgeSubdivisionFirst ℓ (D.sidePositive O) a)) (ℓ a) at he
  erw [← recoveredStart_range hs D, ← recoveredStart_embedding hs D a] at he
  exact ((A).transport.returnWidth_first _).unique he

private theorem recoveredStart_position (a : (O).StartFlag) (i : Fin (ℓ a)) :
    (A).transport.sideIntervalChart (A).history.isSuppression.firstReturnCompatible
      (A).history.isSuppression.everyStartArrives
        ⟨recoveredStartEquiv hs D a,
          ⟨i.val, by rw [recoveredStart_width hs D]; exact i.isLt⟩⟩ =
      slotStartEquiv D ⟨a, i⟩ := by
  rw [(A).transport.sideIntervalChart_apply, recoveredStart_embedding hs D a]
  change (((((Q).faceOrientation Nxt).boundaryStep)^[i.val])
    ((Q).startFlagEquiv Nxt (edgeSubdivisionFirst ℓ (D.sidePositive O) a))) = _
  rw [edgeSubdivision_boundary_iterate,
    edgeSubdivisionNext_iterate_lt ℓ (D.sidePositive O) (O).boundaryStep a i.val i.isLt]
  rfl

/-- The decoder's actual quotient-side owner is the label of this exact block. -/
theorem owner_slot (a : (O).StartFlag) (i : Fin (ℓ a)) :
    (A).owner (slotStartEquiv D ⟨a, i⟩) = coreOwnerEquiv (q := q) a := by
  let j : Fin ((A).transport.returnWidth (recoveredStartEquiv hs D a)) :=
    ⟨i.val, by rw [recoveredStart_width hs D]; exact i.isLt⟩
  have ho : (A).transport.sideOwner (A).history.isSuppression.everyStartArrives
      ((A).transport.sideIntervalChart (A).history.isSuppression.firstReturnCompatible
        (A).history.isSuppression.everyStartArrives ⟨recoveredStartEquiv hs D a, j⟩) =
        recoveredStartEquiv hs D a :=
    ((A).transport.sideIntervalEquiv (A).history.isSuppression.firstReturnCompatible
      (A).history.isSuppression.everyStartArrives (recoveredStartEquiv hs D a) j).property
  rw [recoveredStart_position hs D a i] at ho
  change (markedSideData q).sideSlots ((A).iso.sideEquiv ((A).transport.sides
    (Quotient.mk (F).map.sideSetoid (slotStartEquiv D ⟨a, i⟩).val))) = _
  rw [(A).history.isSuppression.sides_eq_sideOwner (A).history.isSuppression.everyStartArrives,
    ho, (A).iso.sideEquiv_mk]
  change (markedSideData q).sideSlots
    (Quotient.mk (P).flagMap.sideSetoid ((A).iso.equiv ((A).iso.equiv.symm a.val))) = _
  rw [(A).iso.equiv.apply_symm_apply]
  rfl

private def blockFibreEquiv (a : (O).StartFlag) :
    Fin (ℓ a) ≃ OwnerFibre (A).owner (coreOwnerEquiv (q := q) a) :=
  Equiv.ofBijective (fun i => ⟨slotStartEquiv D ⟨a, i⟩, owner_slot hs D a i⟩) (by
    constructor
    · intro i j hij
      have he := (slotStartEquiv D).injective (congrArg Subtype.val hij)
      exact Fin.ext (congrArg (fun x : EdgeSubdivisionSlots ℓ => x.2.val) he)
    · intro x
      obtain ⟨⟨b, i⟩, he⟩ := (slotStartEquiv D).surjective x.val
      have hb : b = a := (coreOwnerEquiv (q := q)).injective
        ((owner_slot hs D b i).symm.trans ((congrArg (A).owner he).trans x.property))
      subst b
      exact ⟨i, Subtype.ext he⟩)

private def ownerFibreEq {α β : Type*} (owner : α → β) {b c : β} (h : b = c) :
    OwnerFibre owner b ≃ OwnerFibre owner c where
  toFun x := ⟨x.val, x.property.trans h⟩
  invFun x := ⟨x.val, x.property.trans h.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem pairSideStart_val (p : (P).Pair × Bool) :
    (pairSideStart (q := q) p).val =
      InvolutionPairColoring.start (P).flagMap.r0 (O).endpoint ((P).pairRep p.1, p.2) := rfl

/-- Face direction chooses the representative endpoint or its actual partner. -/
def reversedSide (p : (P).Pair × Bool) : Bool := (O).endpoint ((P).pairRep p.1, p.2)

theorem pairSideLength (p : (P).Pair × Bool) : ℓ (pairSideStart (q := q) p) = D.length p.1 := by
  change D.dartLength (InvolutionPairColoring.start (P).flagMap.r0 (O).endpoint
    ((P).pairRep p.1, p.2)).1 = _
  cases hb : (O).endpoint ((P).pairRep p.1, p.2) with
  | false =>
      rw [InvolutionPairColoring.start_of_false _ _ hb]
      exact congrArg D.length ((P).pairOfDart_pairRep p.1)
  | true =>
      rw [InvolutionPairColoring.start_of_true _ _ hb]
      change D.dartLength ((P).partner ((P).pairRep p.1)) = _
      rw [D.dartLength_partner]
      exact congrArg D.length ((P).pairOfDart_pairRep p.1)

/-- `none` is the retained corner; `some i` is its positive face-order index. -/
def ownerFibreEquiv (p : (P).Pair × Bool) :
    Option (Fin (D.length p.1 - 1)) ≃
      OwnerFibre (A).owner ((markedSideData q).incidence.sides p) :=
  (positivePositionEquiv (D.length p.1) (D.positive p.1)).trans
    ((finCongr (pairSideLength D p).symm).trans
      ((blockFibreEquiv hs D (pairSideStart (q := q) p)).trans
        (ownerFibreEq (A).owner (coreOwnerEquiv_pairSideStart (q := q) p))))

@[simp] theorem ownerFibreEquiv_none (p : (P).Pair × Bool) :
    (ownerFibreEquiv hs D p none).val =
      slotStartEquiv D (edgeSubdivisionFirst ℓ (D.sidePositive O) (pairSideStart (q := q) p)) := rfl

@[simp] theorem ownerFibreEquiv_some_val (p : (P).Pair × Bool) (i : Fin (D.length p.1 - 1)) :
    (ownerFibreEquiv hs D p (some i)).val.val =
      (⟨pairSideStart (q := q) p, ⟨i.val + 1, by
        have hi := i.isLt
        have hlen := pairSideLength D p
        omega⟩⟩, false) := rfl

end
end GinibreProducts.Ribbon.PositiveTracePlanCorners
