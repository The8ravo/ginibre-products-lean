import GinibreProducts.Ribbon.CycleColorBlocks
import GinibreProducts.Ribbon.BoundaryEnumeration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Literal rooted cyclic block words

Lower turns are ranked by their original positions, starting at position
zero.  Equal colours at different positions remain different occurrences.
The block lengths and colours are derived from actual first returns; no
decomposition of the input circuit is supplied as a hypothesis.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.CycleBlockWords

noncomputable section

open scoped BigOperators
open CycleColorBlocks ColorChain

variable {K r L : ℕ}

/-- The bounded representatives are the actual original cyclic positions. -/
def positionEquiv (L : ℕ) [NeZero L] : Fin L ≃ ZMod L where
  toFun q := (q.val : ZMod L)
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv q := Fin.ext (ZMod.val_natCast_of_lt q.isLt)
  right_inv := ZMod.natCast_zmod_val

@[simp] theorem positionEquiv_apply [NeZero L] (q : Fin L) :
    positionEquiv L q = (q.val : ZMod L) := rfl

@[simp] theorem positionEquiv_zero [NeZero L] :
    positionEquiv L 0 = 0 := by simp

/-- This set counts positions, rather than the distinct colours at them. -/
def lowerPositions (c : ZMod L → Fin (K + 1)) : Finset (Fin L) := by
  classical
  exact Finset.univ.filter fun q => IsLower c (q.val : ZMod L)

@[simp] theorem mem_lowerPositions (c : ZMod L → Fin (K + 1)) (q : Fin L) :
    q ∈ lowerPositions c ↔ IsLower c (q.val : ZMod L) := by
  classical
  simp [lowerPositions]

/-- The source carries only the actual word, its unit steps, its marked
lower occurrence at zero, and its actual number of lower occurrences. -/
structure RootedWord (K r L : ℕ) where
  colors : ZMod L → Fin (K + 1)
  unitSteps : CyclicUnitSteps colors
  lower_zero : IsLower colors 0
  lower_card : (lowerPositions colors).card = r

/-- The target records each lower colour and the upper colour reached
before the next lower occurrence. -/
structure BlockList (K r L : ℕ) where
  lower : Fin r → Fin K
  upper : Fin r → Fin (K + 1)
  upper_gt : ∀ t, max (lower t).val (lower (finRotate r t)).val < (upper t).val
  length_sum : (∑ t : Fin r,
    canonicalLength (lower t).val (lower (finRotate r t)).val (upper t).val) = L

namespace RootedWord

variable [NeZero L] (W : RootedWord K r L)

def lowerPosition : Fin r ↪o Fin L :=
  (lowerPositions W.colors).orderEmbOfFin W.lower_card

omit [NeZero L] in
theorem lowerPosition_mem (t : Fin r) : W.lowerPosition t ∈ lowerPositions W.colors :=
  Finset.orderEmbOfFin_mem _ _ t

def positionLowerEquiv : (lowerPositions W.colors) ≃ lowerSet W.colors :=
  (positionEquiv L).subtypeEquiv fun q => by
    change (q ∈ lowerPositions W.colors) ↔ IsLower W.colors (positionEquiv L q)
    simp only [mem_lowerPositions, positionEquiv_apply]

/-- Ranking uses the increasing original position order. -/
def lowerEnumeration : Fin r ≃ lowerSet W.colors :=
  ((lowerPositions W.colors).orderIsoOfFin W.lower_card).toEquiv.trans W.positionLowerEquiv

@[simp] theorem lowerEnumeration_apply (t : Fin r) :
    (W.lowerEnumeration t).val = ((W.lowerPosition t).val : ZMod L) := rfl

theorem lower_card_actual : Nat.card (lowerSet W.colors) = r := by
  simpa using (Nat.card_congr W.lowerEnumeration).symm

include W in
theorem r_pos : 0 < r := by
  rw [← W.lower_card]
  apply Finset.card_pos.mpr
  refine ⟨0, ?_⟩
  simpa only [mem_lowerPositions, Fin.val_zero, Nat.cast_zero] using W.lower_zero

theorem lowerPosition_zero [NeZero r] : W.lowerPosition 0 = 0 := by
  classical
  let e := (lowerPositions W.colors).orderIsoOfFin W.lower_card
  have hmem : (0 : Fin L) ∈ lowerPositions W.colors := by
    simpa only [mem_lowerPositions, Fin.val_zero, Nat.cast_zero] using W.lower_zero
  let z : lowerPositions W.colors := ⟨0, hmem⟩
  have hz : W.lowerPosition (e.symm z) = 0 :=
    congrArg Subtype.val (e.apply_symm_apply z)
  apply le_antisymm
  · exact (W.lowerPosition.monotone (Fin.zero_le (e.symm z))).trans_eq hz
  · exact Fin.zero_le _

theorem lowerEnumeration_zero [NeZero r] : (W.lowerEnumeration 0).val = 0 := by
  rw [W.lowerEnumeration_apply, W.lowerPosition_zero]
  simp

/-- A lower turn cannot have the maximum colour: its next occurrence is
one level higher in the original bounded word. -/
def lowerColor (t : Fin r) : Fin K :=
  ⟨(W.colors (W.lowerEnumeration t).val).val, by
    have hnext := (W.lowerEnumeration t).property.2
    have hbound := (W.colors ((W.lowerEnumeration t).val + 1)).isLt
    omega⟩

def peakColor (t : Fin r) : Fin (K + 1) :=
  upperColor W.unitSteps (W.lowerEnumeration t)

/-- The final endpoint is the original circuit length, not a colour period. -/
def endpoint (q : Fin (r + 1)) : ℕ :=
  if h : q.val < r then (W.lowerPosition ⟨q.val, h⟩).val else L

omit [NeZero L] in
@[simp] theorem endpoint_castSucc (t : Fin r) :
    W.endpoint t.castSucc = (W.lowerPosition t).val := by
  simp only [endpoint, Fin.val_castSucc, dif_pos t.isLt]

omit [NeZero L] in
@[simp] theorem endpoint_last : W.endpoint (Fin.last r) = L := by
  simp [endpoint]

theorem endpoint_zero [NeZero r] : W.endpoint 0 = 0 := by
  simp only [endpoint, Fin.val_zero, dif_pos (Nat.pos_of_ne_zero (NeZero.ne r))]
  exact congrArg Fin.val W.lowerPosition_zero

omit [NeZero L] in
theorem endpoint_strictMono : StrictMono W.endpoint := by
  intro a b hab
  have hav : a.val < b.val := hab
  have hbr := b.isLt
  have ha : a.val < r := by omega
  by_cases hb : b.val < r
  · simp only [endpoint, dif_pos ha, dif_pos hb]
    exact W.lowerPosition.strictMono (show (⟨a.val, ha⟩ : Fin r) < ⟨b.val, hb⟩ from hav)
  · simp only [endpoint, dif_pos ha, dif_neg hb]
    exact (W.lowerPosition ⟨a.val, ha⟩).isLt

def endPosition (t : Fin r) : ℕ := W.endpoint t.succ

def gap (t : Fin r) : ℕ := W.endPosition t - (W.lowerPosition t).val

omit [NeZero L] in
theorem endPosition_gt (t : Fin r) :
    (W.lowerPosition t).val < W.endPosition t := by
  have h := W.endpoint_strictMono (show t.castSucc < t.succ by simp)
  simpa only [endpoint_castSucc, endPosition] using h

omit [NeZero L] in
theorem gap_pos (t : Fin r) : 0 < W.gap t := by
  have h := W.endPosition_gt t
  unfold gap
  omega

omit [NeZero L] in
theorem start_add_gap (t : Fin r) :
    (W.lowerPosition t).val + W.gap t = W.endPosition t := by
  have h := W.endPosition_gt t
  unfold gap
  omega

omit [NeZero L] in
theorem endPosition_le (t : Fin r) : W.endPosition t ≤ L := by
  unfold endPosition endpoint
  split_ifs with h
  · exact Nat.le_of_lt (W.lowerPosition ⟨t.succ.val, h⟩).isLt
  · exact le_rfl

omit [NeZero L] in
theorem noLower_between (t : Fin r) (q : ℕ)
    (hstart : (W.lowerPosition t).val < q) (hend : q < W.endPosition t) :
    ¬ IsLower W.colors (q : ZMod L) := by
  classical
  intro hlow
  have hq : q < L := lt_of_lt_of_le hend (W.endPosition_le t)
  let z : lowerPositions W.colors :=
    ⟨⟨q, hq⟩, (mem_lowerPositions W.colors ⟨q, hq⟩).mpr hlow⟩
  obtain ⟨u, hu⟩ := ((lowerPositions W.colors).orderIsoOfFin W.lower_card).surjective z
  have hposu : (W.lowerPosition u).val = q :=
    congrArg (fun a : lowerPositions W.colors => a.val.val) hu
  have htu : t.val < u.val := by
    by_contra hnot
    have hut : u ≤ t := by change u.val ≤ t.val; omega
    have hle := W.lowerPosition.monotone hut
    change (W.lowerPosition u).val ≤ (W.lowerPosition t).val at hle
    omega
  by_cases hnext : t.val + 1 < r
  · let v : Fin r := ⟨t.val + 1, hnext⟩
    have hvu : v ≤ u := by change t.val + 1 ≤ u.val; omega
    have hle := W.lowerPosition.monotone hvu
    change (W.lowerPosition v).val ≤ (W.lowerPosition u).val at hle
    have hstop : W.endPosition t = (W.lowerPosition v).val := by
      simp only [endPosition, endpoint, Fin.val_succ, dif_pos hnext, v]
    omega
  · have huLt := u.isLt
    omega

end RootedWord

theorem rotate_nonwrap (t : Fin r) (h : t.val + 1 < r) :
    finRotate r t = ⟨t.val + 1, h⟩ := by
  cases r with
  | zero => exact t.elim0
  | succ n =>
    have ht : t.val < n := by omega
    exact finRotate_of_lt ht

theorem rotate_wrap [NeZero r] (t : Fin r) (h : ¬ t.val + 1 < r) :
    finRotate r t = 0 := by
  cases r with
  | zero => exact t.elim0
  | succ n =>
    have ht : t = Fin.last n := by apply Fin.ext; simp only [Fin.val_last]; omega
    rw [ht, finRotate_last]

namespace RootedWord

variable [NeZero L] [NeZero r] (W : RootedWord K r L)

theorem endPosition_cast (t : Fin r) :
    (W.endPosition t : ZMod L) = (W.lowerEnumeration (finRotate r t)).val := by
  by_cases h : t.val + 1 < r
  · rw [rotate_nonwrap t h, W.lowerEnumeration_apply]
    simp only [endPosition, endpoint, Fin.val_succ, dif_pos h]
  · rw [rotate_wrap t h, W.lowerEnumeration_zero]
    simp only [endPosition, endpoint, Fin.val_succ, dif_neg h, ZMod.natCast_self]

theorem gap_end_position (t : Fin r) :
    (W.lowerEnumeration t).val + (W.gap t : ZMod L) =
      (W.lowerEnumeration (finRotate r t)).val := by
  rw [W.lowerEnumeration_apply, ← Nat.cast_add, W.start_add_gap, W.endPosition_cast]

/-- Consecutive ranks are genuine first returns to the original lower set. -/
theorem gap_firstReturn (t : Fin r) :
    FirstReturn.IsFirst (addOne L) (lowerSet W.colors)
      (W.lowerEnumeration t).val (W.gap t) := by
  refine ⟨W.gap_pos t, ?_, ?_⟩
  · rw [addOne_iterate, W.gap_end_position]
    exact (W.lowerEnumeration (finRotate r t)).property
  · intro q hq hqgap
    rw [addOne_iterate, W.lowerEnumeration_apply, ← Nat.cast_add]
    have hsum := W.start_add_gap t
    exact W.noLower_between t ((W.lowerPosition t).val + q) (by omega) (by omega)

theorem arcLength_eq_gap (t : Fin r) :
    arcLength W.colors (W.lowerEnumeration t) = W.gap t :=
  (arc_firstReturn W.colors (W.lowerEnumeration t)).unique (W.gap_firstReturn t)

theorem nextLower_eq (t : Fin r) :
    nextLower W.colors (W.lowerEnumeration t) = W.lowerEnumeration (finRotate r t) := by
  apply Subtype.ext
  have h := arc_end_position W.colors (W.lowerEnumeration t)
  rw [W.arcLength_eq_gap] at h
  exact h.symm.trans (W.gap_end_position t)

theorem peakColor_gt (t : Fin r) :
    max (W.lowerColor t).val (W.lowerColor (finRotate r t)).val < (W.peakColor t).val := by
  have h := upperColor_gt_endpoints W.unitSteps (W.lowerEnumeration t)
  rw [W.nextLower_eq] at h
  exact h

theorem gap_eq_canonicalLength (t : Fin r) :
    W.gap t = canonicalLength (W.lowerColor t).val
      (W.lowerColor (finRotate r t)).val (W.peakColor t).val := by
  have h := arcLength_eq_canonicalLength W.unitSteps (W.lowerEnumeration t)
  rw [W.arcLength_eq_gap, W.nextLower_eq] at h
  exact h

/-- Every actual colour in a ranked block is reconstructed by its two
endpoint colours and its attained peak. -/
theorem colors_eq_canonical (t : Fin r) (q : ℕ) (hq : q ≤ W.gap t) :
    (W.colors (((W.lowerPosition t).val + q : ℕ) : ZMod L)).val =
      canonicalColor (W.lowerColor t).val (W.peakColor t).val q := by
  have h := arcColor_eq_canonicalColor W.unitSteps (W.lowerEnumeration t) q
    (by rw [W.arcLength_eq_gap]; exact hq)
  simpa only [arcColor, lowerColor, peakColor, lowerEnumeration_apply, Nat.cast_add] using h

end RootedWord

end

end GinibreProducts.Ribbon.CycleBlockWords
