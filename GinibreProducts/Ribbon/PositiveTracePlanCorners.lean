import GinibreProducts.Ribbon.PositiveTracePlanCornerCoordinates

/-! # Exact corner labels and side factors on the actual owner fibres -/

set_option autoImplicit false
set_option quotPrecheck false
open scoped BigOperators

namespace GinibreProducts.Ribbon.PositiveTracePlanCorners
noncomputable section
attribute [local instance] Classical.propDecidable

open SignedPairing ColorChain CornerFactors OpenChainCornerLists OwnedCornerSeries
open Limits.ActualModerateGraphSum

private theorem coloredCorner_threeLevels {G : FiniteOrientedRibbon} {K : ℕ}
    (C : RibbonColoredContours.LevelData G K) (a : G.orientation.StartFlag) :
    C.corner a =
      ⟨(C.startLevel a).val,
        if (C.startLevel (C.previous a)).val = (C.startLevel a).val + 1 ∧
            (C.endLevel a).val = (C.startLevel a).val + 1 then .lower else
          if (C.startLevel a).val = (C.startLevel (C.previous a)).val + 1 ∧
              (C.startLevel a).val = (C.endLevel a).val + 1 then .upper else .monotone⟩ := by
  have hl : C.passage a = .lower ↔
      (C.startLevel (C.previous a)).val = (C.startLevel a).val + 1 ∧
        (C.endLevel a).val = (C.startLevel a).val + 1 := by
    rw [C.passage_lower_iff, C.down_eq_true_iff, C.down_eq_false_iff, C.previous_endLevel]
  have hu : C.passage a = .upper ↔
      (C.startLevel a).val = (C.startLevel (C.previous a)).val + 1 ∧
        (C.startLevel a).val = (C.endLevel a).val + 1 := by
    rw [C.passage_upper_iff, C.down_eq_false_iff, C.down_eq_true_iff, C.previous_endLevel]
  change (⟨(C.startLevel a).val, C.passage a⟩ : Corner) = _
  apply congrArg (fun p => (⟨(C.startLevel a).val, p⟩ : Corner))
  split_ifs with hlow hupp
  · exact hl.mpr hlow
  · exact hu.mpr hupp
  · cases hp : C.passage a with
    | monotone => rfl
    | lower => exact False.elim (hlow (hl.mp hp))
    | upper => exact False.elim (hupp (hu.mp hp))

private def flagCorner {G : FiniteOrientedRibbon} {K : ℕ}
    (C : RibbonColoredContours.LevelData G K) (f : G.Flag) : Corner :=
  Decorations.retainedCorner (C.flagLevel f).val (C.rawColoring.raw f)
    (C.rawColoring.raw (G.map.r1 f))

private theorem flagCorner_r1 {G : FiniteOrientedRibbon} {K : ℕ}
    (C : RibbonColoredContours.LevelData G K) (f : G.Flag) :
    flagCorner C (G.map.r1 f) = flagCorner C f := by
  unfold flagCorner
  rw [C.flagLevel_r1, G.map.involutive1 f]
  cases C.rawColoring.raw f <;> cases C.rawColoring.raw (G.map.r1 f) <;> rfl

private theorem corner_eq_flagCorner {G : FiniteOrientedRibbon} {K : ℕ}
    (C : RibbonColoredContours.LevelData G K) (a : G.orientation.StartFlag) :
    C.corner a = flagCorner C a.val := by
  have hp : C.down (C.previous a) = !(C.rawColoring.raw (G.map.r1 a.val)) :=
    C.rawColoring.along (G.map.r1 a.val)
  change (⟨(C.startLevel a).val, C.passage a⟩ : Corner) = _
  unfold RibbonColoredContours.LevelData.passage
  rw [hp]
  change (⟨(C.flagLevel a.val).val,
    if !(C.rawColoring.raw (G.map.r1 a.val)) then
      if C.rawColoring.raw a.val then .monotone else .lower
    else if C.rawColoring.raw a.val then .upper else .monotone⟩ : Corner) = _
  unfold flagCorner
  cases C.rawColoring.raw a.val <;> cases C.rawColoring.raw (G.map.r1 a.val) <;> rfl

private def reverseWord {K L : ℕ} (w : Word K L) : Word K L := fun i => w i.rev

private theorem reverseWord_extend {K L : ℕ} (w : Word K L) (i : ℕ) (hi : i ≤ L) :
    (reverseWord w).extend i = w.extend (L - i) := by
  simp only [Word.extend, reverseWord, Nat.min_eq_left hi, Nat.min_eq_left (Nat.sub_le L i)]
  apply congrArg (fun j => (w j).val)
  apply Fin.ext
  simp only [Fin.val_rev]
  omega

private theorem actualCorners_ofFn {K L : ℕ} (w : Word K L) :
    actualCorners w = List.ofFn (fun i : Fin (L - 1) => cornerAt w.extend (i.val + 1)) := by
  apply List.ext_getElem
  · simp only [actualCorners, cornerRange, Nat.zero_add, Nat.sub_zero,
      List.length_map, List.length_range', List.length_ofFn]
  · intro i hi hj
    simp only [actualCorners, cornerRange, Nat.zero_add, Nat.sub_zero,
      List.getElem_map, List.getElem_range', List.getElem_ofFn, Nat.one_mul, Nat.add_comm 1 i]

private theorem ofFn_reverse {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).reverse = List.ofFn (fun i => f i.rev) := by
  apply List.ext_getElem
  · simp only [List.length_reverse, List.length_ofFn]
  · intro i hi hj
    simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    apply congrArg f
    apply Fin.ext
    simp only [Fin.val_rev]
    omega

private theorem cornerAt_reverseWord {K L : ℕ} (w : Word K L) (i : ℕ)
    (hi : 0 < i) (hL : i < L) :
    cornerAt (reverseWord w).extend i = cornerAt w.extend (L - i) := by
  have hleft : L - (i - 1) = L - i + 1 := by omega
  have hright : L - (i + 1) = L - i - 1 := by omega
  unfold cornerAt
  rw [reverseWord_extend w (i - 1) (by omega), reverseWord_extend w i (by omega),
    reverseWord_extend w (i + 1) (by omega)]
  simp only [hleft, hright, and_comm]

private theorem actualCorners_reverseWord {K L : ℕ} (w : Word K L) :
    actualCorners (reverseWord w) = (actualCorners w).reverse := by
  rw [actualCorners_ofFn, actualCorners_ofFn, ofFn_reverse]
  apply congrArg List.ofFn
  funext i
  rw [cornerAt_reverseWord w (i.val + 1) (by omega) (by have := i.isLt; omega)]
  apply congrArg (cornerAt w.extend)
  have hi := i.isLt
  simp only [Fin.val_rev]
  omega

variable {E s V K : ℕ} {q : ActualMapClass.Classes E s V}
    (hs : 0 < s) (D : EdgeSubdivisionColors.Plan (presentation q) K)

local notation "P" => presentation q
local notation "O" => markedPresentationOrientation q
local notation "F" => PositiveTracePacket.ribbon D
local notation "A" => PositiveTracePacket.frame hs D
local notation "LD" => PositiveTracePacket.levels D
local notation "ℓ" => D.sideLength O
local notation "Nxt" => edgeSubdivisionNext ℓ (D.sidePositive O) (O).boundaryStep

local instance cornerStartFintype (G : FiniteOrientedRibbon) :
    Fintype G.orientation.StartFlag := Fintype.ofFinite _

/-- The same finite chart also keeps the literal quotient corner occurrences. -/
def cornerOccurrence (p : (P).Pair × Bool) (i : Option (Fin (D.length p.1 - 1))) :
    (F).map.Corner :=
  (F).orientation.cornerStartEquiv.symm (ownerFibreEquiv hs D p i).val

theorem cornerOccurrence_injective (p : (P).Pair × Bool) :
    Function.Injective (cornerOccurrence hs D p) := by
  intro i j hij
  apply (ownerFibreEquiv hs D p).injective
  apply Subtype.ext
  exact (F).orientation.cornerStartEquiv.symm.injective hij

@[simp] theorem cornerOccurrence_none (p : (P).Pair × Bool) :
    cornerOccurrence hs D p none = Quotient.mk (F).map.cornerSetoid
      (edgeSubdivisionFirst ℓ (D.sidePositive O) (pairSideStart (q := q) p), false) := rfl

@[simp] theorem cornerOccurrence_some (p : (P).Pair × Bool) (i : Fin (D.length p.1 - 1)) :
    cornerOccurrence hs D p (some i) = Quotient.mk (F).map.cornerSetoid
      (⟨pairSideStart (q := q) p, ⟨i.val + 1, by
        have hi := i.isLt
        have hlen := pairSideLength D p
        omega⟩⟩, false) := rfl

private theorem endpointEmbedding_start' (a : (O).StartFlag) :
    PositiveTracePacket.endpointEmbedding D a.val =
      (edgeSubdivisionFirst ℓ (D.sidePositive O) a, false) := by
  let e := (O).literalStartPairingFlagIso (PositiveTracePacket.auxiliaryRaw D)
  have he := e.equiv.apply_symm_apply (a, false)
  rw [FaceOrientation.literalStartPairingFlagIso_symm_start] at he
  change edgeSubdivisionFlagEmbedding ℓ (D.sidePositive O) (e.equiv a.val) = _
  exact congrArg (edgeSubdivisionFlagEmbedding ℓ (D.sidePositive O)) he

private theorem retainedFlagCorner (d : Fin (2 * E)) :
    flagCorner LD (PositiveTracePacket.endpointEmbedding D (d, true)) =
      (Decorations.graphLiteralCorner P D.colors D.outwardSign d).corner := by
  unfold flagCorner
  change Decorations.retainedCorner
    ((D.levelData O (PositiveTracePacket.auxiliaryRaw D)).level
      (Quotient.mk _ (D.endpointEmbedding O (PositiveTracePacket.auxiliaryRaw D) (d, true)))).val
    ((D.levelData O (PositiveTracePacket.auxiliaryRaw D)).rawColoring.raw
      (D.endpointEmbedding O (PositiveTracePacket.auxiliaryRaw D) (d, true)))
    ((D.levelData O (PositiveTracePacket.auxiliaryRaw D)).rawColoring.raw
      ((D.subdivision O (PositiveTracePacket.auxiliaryRaw D)).map.r1
        (D.endpointEmbedding O (PositiveTracePacket.auxiliaryRaw D) (d, true)))) = _
  rw [← D.endpointEmbedding_corner O (PositiveTracePacket.auxiliaryRaw D),
    D.levelData_endpoint O (PositiveTracePacket.auxiliaryRaw D),
    D.raw_eq_outwardSign O (PositiveTracePacket.auxiliaryRaw D),
    D.raw_eq_outwardSign O (PositiveTracePacket.auxiliaryRaw D)]
  rfl

/-- The retained corner is the one assigned by the original marked side chart. -/
theorem retained_corner (p : (P).Pair × Bool) :
    (LD).corner (ownerFibreEquiv hs D p none).val =
      (Decorations.graphLiteralCorner P D.colors D.outwardSign
        ((markedSideData q).cornerOwner p)).corner := by
  let a := pairSideStart (q := q) p
  let d := (markedSideData q).cornerOwner p
  have hc : (Quotient.mk (P).flagMap.cornerSetoid a.val : (P).flagMap.Corner) =
      Quotient.mk (P).flagMap.cornerSetoid (d, true) := by
    have he := (markedSideData q).cornerOwner_corner p
    change (Quotient.mk (P).flagMap.cornerSetoid (d, true) : (P).flagMap.Corner) =
      Quotient.mk (P).flagMap.cornerSetoid a.val at he
    exact he.symm
  have he : flagCorner LD (PositiveTracePacket.endpointEmbedding D a.val) =
      flagCorner LD (PositiveTracePacket.endpointEmbedding D (d, true)) := by
    have h := Quotient.exact hc
    change a.val = (d, true) ∨ (P).flagMap.r1 a.val = (d, true) at h
    rcases h with h | h
    · exact congrArg (fun f => flagCorner LD (PositiveTracePacket.endpointEmbedding D f)) h
    · have h₀ := (flagCorner_r1 LD (PositiveTracePacket.endpointEmbedding D a.val)).symm
      have h₁ := congrArg (flagCorner LD)
        (D.endpointEmbedding_corner O (PositiveTracePacket.auxiliaryRaw D) a.val).symm
      have h₂ := congrArg (fun f => flagCorner LD (PositiveTracePacket.endpointEmbedding D f)) h
      exact h₀.trans (h₁.trans h₂)
  rw [corner_eq_flagCorner, ownerFibreEquiv_none]
  change flagCorner LD (edgeSubdivisionFirst ℓ (D.sidePositive O) a, false) = _
  exact ((congrArg (flagCorner LD) (endpointEmbedding_start' D a)).symm.trans he).trans
    (retainedFlagCorner D d)

include hs in
/-- Its admissibility is inherited from the actual colored ribbon corner. -/
theorem retained_corner_admissible (p : (P).Pair × Bool) :
    Admissible K (Decorations.graphLiteralCorner P D.colors D.outwardSign
      ((markedSideData q).cornerOwner p)).corner := by
  rw [← retained_corner hs D p]
  exact (LD).corner_admissible (ownerFibreEquiv hs D p none).val

private theorem internal_corner_at (a : (O).StartFlag) (i : ℕ) (hi : i + 1 < ℓ a) :
    (LD).corner (slotStartEquiv D ⟨a, ⟨i + 1, hi⟩⟩) =
      cornerAt (D.sideHeight O a) (i + 1) := by
  have hp : (LD).previous (slotStartEquiv D ⟨a, ⟨i + 1, hi⟩⟩) =
      slotStartEquiv D ⟨a, ⟨i, by omega⟩⟩ := by
    apply Subtype.ext
    change ((Nxt).symm ⟨a, ⟨i + 1, hi⟩⟩, false) = _
    rw [edgeSubdivisionNext_symm_interior ℓ (D.sidePositive O) (O).boundaryStep
      a ⟨i + 1, hi⟩ (by change 0 < i + 1; omega)]
    apply Prod.ext
    · apply edgeSubdivisionSlot_ext
      · rfl
      · change i + 1 - 1 = i
        omega
    · rfl
  rw [coloredCorner_threeLevels, hp]
  change (⟨D.sideHeight O a (i + 1),
    if D.sideHeight O a i = D.sideHeight O a (i + 1) + 1 ∧
        D.sideHeight O a (i + 2) = D.sideHeight O a (i + 1) + 1 then .lower else
      if D.sideHeight O a (i + 1) = D.sideHeight O a i + 1 ∧
          D.sideHeight O a (i + 1) = D.sideHeight O a (i + 2) + 1 then .upper else .monotone⟩ : Corner) = _
  simp only [cornerAt, Nat.add_sub_cancel, Nat.add_assoc]

/-- This is the actual face direction on this labelled graph side. -/
def faceWord (p : (P).Pair × Bool) : Word K (D.length p.1) :=
  if reversedSide (q := q) p then reverseWord (D.word p.1).val else (D.word p.1).val

private theorem pairSideHeight (p : (P).Pair × Bool) (i : ℕ) (hi : i ≤ D.length p.1) :
    D.sideHeight O (pairSideStart (q := q) p) i = (faceWord D p).extend i := by
  have hbit : D.endpointBit ((P).pairRep p.1) = false :=
    D.endpointBit_pairEndpoint p.1 false
  change D.dartHeight (InvolutionPairColoring.start (P).flagMap.r0 (O).endpoint
    ((P).pairRep p.1, p.2)).1 i = _
  unfold faceWord reversedSide
  cases hb : (O).endpoint ((P).pairRep p.1, p.2) with
  | false =>
      rw [InvolutionPairColoring.start_of_false _ _ hb]
      simp only [Bool.false_eq_true, if_false, EdgeSubdivisionColors.Plan.dartHeight,
        hbit, EdgeSubdivisionColors.Plan.baseHeight]
      exact congrArg (fun e => (D.word e).val.extend i) ((P).pairOfDart_pairRep p.1)
  | true =>
      rw [InvolutionPairColoring.start_of_true _ _ hb]
      simp only [if_true]
      rw [reverseWord_extend _ i hi]
      change D.dartHeight ((P).partner ((P).pairRep p.1)) i = _
      simp only [EdgeSubdivisionColors.Plan.dartHeight, D.endpointBit_partner, hbit,
        Bool.not_false, if_true, EdgeSubdivisionColors.Plan.dartLength,
        (P).pairOfDart_partner, (P).pairOfDart_pairRep, EdgeSubdivisionColors.Plan.baseHeight]
      exact congrArg (fun e => (D.word e).val.extend (D.length p.1 - i))
        (((P).pairOfDart_partner ((P).pairRep p.1)).trans ((P).pairOfDart_pairRep p.1))

/-- Every internal label is read at the same literal positive word position. -/
theorem internal_corner (p : (P).Pair × Bool) (i : Fin (D.length p.1 - 1)) :
    (LD).corner (ownerFibreEquiv hs D p (some i)).val =
      cornerAt (faceWord D p).extend (i.val + 1) := by
  have hi := i.isLt
  have hlen := pairSideLength D p
  have hp : i.val + 1 < ℓ (pairSideStart (q := q) p) := by omega
  have he : (ownerFibreEquiv hs D p (some i)).val =
      slotStartEquiv D ⟨pairSideStart (q := q) p, ⟨i.val + 1, hp⟩⟩ :=
    Subtype.ext (ownerFibreEquiv_some_val hs D p i)
  rw [he, internal_corner_at D _ _ hp]
  apply cornerAt_congr
  · simpa only [Nat.add_sub_cancel] using pairSideHeight D p i.val (by omega)
  · exact pairSideHeight D p (i.val + 1) (by omega)
  · exact pairSideHeight D p (i.val + 1 + 1) (by omega)

/-- The list keeps the actual owner-fibre occurrences in face order. -/
def internalCornerFactors (p : (P).Pair × Bool) : List Corner :=
  List.ofFn (fun i : Fin (D.length p.1 - 1) => (LD).corner (ownerFibreEquiv hs D p (some i)).val)

theorem internalCornerFactors_faceWord (p : (P).Pair × Bool) :
    internalCornerFactors hs D p = actualCorners (faceWord D p) := by
  rw [actualCorners_ofFn]
  apply congrArg List.ofFn
  funext i
  exact internal_corner hs D p i

/-- Reversal is a derived face-direction fact, rather than a side-order premise. -/
theorem internalCornerFactors_word (p : (P).Pair × Bool) :
    internalCornerFactors hs D p =
      if reversedSide (q := q) p then (actualCorners (D.word p.1).val).reverse
        else actualCorners (D.word p.1).val := by
  rw [internalCornerFactors_faceWord]
  unfold faceWord
  cases hb : reversedSide (q := q) p with
  | false => simp only [Bool.false_eq_true, if_false]
  | true => simp only [if_true, actualCorners_reverseWord]

include hs in
/-- Every original internal word corner inherits actual ribbon admissibility. -/
theorem actualCorners_word_admissible (e : (P).Pair) :
    ∀ c ∈ actualCorners (D.word e).val, Admissible K c := by
  have ha : ∀ c ∈ internalCornerFactors hs D (e, false), Admissible K c := by
    unfold internalCornerFactors
    exact List.forall_mem_ofFn_iff.mpr
      (fun i => (LD).corner_admissible (ownerFibreEquiv hs D (e, false) (some i)).val)
  rw [internalCornerFactors_word hs D (e, false)] at ha
  cases hr : reversedSide (q := q) (e, false) <;>
    simpa only [hr, Bool.false_eq_true, if_false, if_true, List.mem_reverse] using ha

/-- The canonical list puts its unique retained corner after its internal occurrences. -/
def cornerFactors (p : (P).Pair × Bool) : List Corner :=
  internalCornerFactors hs D p ++
    [(Decorations.graphLiteralCorner P D.colors D.outwardSign ((markedSideData q).cornerOwner p)).corner]

section Products
variable {B : Type*} [CommMonoid B]

theorem owner_product_internal (p : (P).Pair × Bool) (z f : B) :
    (∏ a : OwnerFibre (A).owner ((markedSideData q).incidence.sides p),
      sideFactor K z f ((LD).corner a.val)) =
      sidePieceFactor K z f (internalCornerFactors hs D p) *
        sideFactor K z f
          (Decorations.graphLiteralCorner P D.colors D.outwardSign ((markedSideData q).cornerOwner p)).corner := by
  rw [← (ownerFibreEquiv hs D p).prod_comp
    (fun a => sideFactor K z f ((LD).corner a.val)), Fintype.prod_option, retained_corner hs D p]
  simp only [sidePieceFactor, internalCornerFactors, List.map_ofFn, List.prod_ofFn]
  exact mul_comm _ _

/-- The actual owner product is the original word interior and its assigned retained corner.
The graph side `false` carries U and `true` carries V when specialized. -/
theorem owner_product_word (p : (P).Pair × Bool) (z f : B) :
    (∏ a : OwnerFibre (A).owner ((markedSideData q).incidence.sides p),
      sideFactor K z f ((LD).corner a.val)) =
      sidePieceFactor K z f (actualCorners (D.word p.1).val) *
        sideFactor K z f
          (Decorations.graphLiteralCorner P D.colors D.outwardSign ((markedSideData q).cornerOwner p)).corner := by
  rw [owner_product_internal hs D p z f, internalCornerFactors_word hs D p]
  cases hb : reversedSide (q := q) p <;>
    simp only [Bool.false_eq_true, if_false, if_true,
      sidePieceFactor, List.map_reverse, List.prod_reverse]

/-- The original ordered word interior and assigned retained corner give the same product. -/
theorem owner_product_word_append (p : (P).Pair × Bool) (z f : B) :
    (∏ a : OwnerFibre (A).owner ((markedSideData q).incidence.sides p),
      sideFactor K z f ((LD).corner a.val)) =
      sidePieceFactor K z f (actualCorners (D.word p.1).val ++
        [(Decorations.graphLiteralCorner P D.colors D.outwardSign
          ((markedSideData q).cornerOwner p)).corner]) := by
  rw [owner_product_word hs D p z f]
  simp only [sidePieceFactor, List.map_append, List.prod_append,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem owner_product_cornerFactors (p : (P).Pair × Bool) (z f : B) :
    (∏ a : OwnerFibre (A).owner ((markedSideData q).incidence.sides p),
      sideFactor K z f ((LD).corner a.val)) = sidePieceFactor K z f (cornerFactors hs D p) := by
  rw [owner_product_internal hs D p z f]
  simp only [cornerFactors, sidePieceFactor, List.map_append, List.prod_append,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

end Products
end
end GinibreProducts.Ribbon.PositiveTracePlanCorners
