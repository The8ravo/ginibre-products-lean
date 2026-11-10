import GinibreProducts.Probability.TraceSlotLayers
import GinibreProducts.Ribbon.TraceConnected
import GinibreProducts.Ribbon.TraceWeight
import GinibreProducts.Ribbon.FlagIsoIncidence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Reflection of one literal trace face

The selected face is reflected by `i ↦ L - 1 - i`, with every other slot
fixed. Conjugating the actual Wick matching by this slot involution preserves
its factor colors. Reflecting the endpoint role on the same face gives an
isomorphism of all three flag moves, including the literal corner move.

For two connected trace faces there is a cross-face pair. Its first-face
slot is fixed and its second-face slot moves, so reflecting the second face
changes the actual matching. Thus the two orientations give distinct Wick
matchings with the same graph defect and the same exact dimension weight.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon

noncomputable section

open TraceExpansion Probability Probability.WickMatching Cumulants

/-- Reflect the positions of one labelled trace face and fix every other
literal occurrence. The slot positions are never quotiented by periodicity. -/
def traceReflectSlot {s : ℕ} (K : ℕ) (n : Fin s → ℕ) (j : Fin s) :
    Equiv.Perm (MixedTraceSlots K n) :=
  Function.Involutive.toPerm (fun t => toLex ⟨t.1, if t.1 = j then t.2.rev else t.2⟩) (by
    rintro ⟨a, u⟩
    change (toLex ⟨a, if a = j then (if a = j then u.rev else u).rev
      else (if a = j then u.rev else u)⟩ : MixedTraceSlots K n) = toLex ⟨a, u⟩
    by_cases h : a = j <;> simp [h])

@[simp] theorem traceReflectSlot_apply {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j a : Fin s)
    (u : Fin (traceLetters K (n a)).length) :
    traceReflectSlot K n j (toLex ⟨a, u⟩) =
      toLex ⟨a, if a = j then u.rev else u⟩ := rfl

@[simp] theorem traceReflectSlot_face {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s) (t : MixedTraceSlots K n) :
    (traceReflectSlot K n j t).1 = t.1 := rfl

@[simp] theorem traceReflectSlot_symm {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s) :
    (traceReflectSlot K n j).symm = traceReflectSlot K n j := rfl

@[simp] theorem traceReflectSlot_apply_apply {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s) (t : MixedTraceSlots K n) :
    traceReflectSlot K n j (traceReflectSlot K n j t) = t :=
  (traceReflectSlot K n j).left_inv t

theorem traceReflectSlot_of_ne {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (t : MixedTraceSlots K n) (h : t.1 ≠ j) :
    traceReflectSlot K n j t = t := by
  rcases t with ⟨a, u⟩
  change a ≠ j at h
  change (toLex ⟨a, if a = j then u.rev else u⟩ : MixedTraceSlots K n) =
    toLex ⟨a, u⟩
  rw [if_neg h]

/-- In the verified matrix-layer coordinates, full face reflection reverses
the factor occurrence and toggles its transpose flag, with the color fixed. -/
theorem traceReflectSlot_layers_of_face {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (a : Fin K) (q : Fin (n j)) (b : Bool) :
    traceReflectSlot K n j
        ((traceSlotLayersEquiv K n).symm (a, (⟨j, q⟩, b))) =
      (traceSlotLayersEquiv K n).symm (a, (⟨j, q.rev⟩, !b)) := by
  let u := traceBlockSlotEquiv K (n j) (q, (a, b))
  let v := traceBlockSlotEquiv K (n j) (q.rev, (a, !b))
  have hq : q.val + q.rev.val + 1 = n j := by
    rw [Fin.val_rev]
    have := q.isLt
    omega
  have hlocal :
      (if b then 2 * K - 1 - a.val else a.val) +
        (if !b then 2 * K - 1 - a.val else a.val) + 1 = 2 * K := by
    have := a.isLt
    cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
      if_false, if_true] <;> omega
  have hmul :
      2 * K * q.val + 2 * K * q.rev.val + 2 * K = 2 * K * n j := by
    have hm := congrArg (fun x : ℕ => 2 * K * x) hq
    nlinarith only [hm]
  have hsum : u.val + v.val + 1 = (traceLetters K (n j)).length := by
    dsimp only [u, v]
    rw [traceBlockSlotEquiv_val, traceBlockSlotEquiv_val, length_traceLetters]
    omega
  change (toLex ⟨j, if j = j then u.rev else u⟩ : MixedTraceSlots K n) =
    toLex ⟨j, v⟩
  rw [if_pos rfl]
  apply congrArg (fun w : Fin (traceLetters K (n j)).length =>
    (toLex ⟨j, w⟩ : MixedTraceSlots K n))
  apply Fin.ext
  rw [Fin.val_rev]
  omega

/-- The endpoint role is reversed precisely on the selected face. -/
def traceReflectBit {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (j : Fin s) (t : MixedTraceSlots K n) : Bool := decide (t.1 = j)

@[simp] theorem traceReflectBit_reflectSlot {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s) (t : MixedTraceSlots K n) :
    traceReflectBit K n j (traceReflectSlot K n j t) =
      traceReflectBit K n j t := rfl

/-- The literal matrix letter retains its factor color and reverses its
arrow on the selected face. -/
theorem slotLetter_traceReflectSlot {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s) (t : MixedTraceSlots K n) :
    slotLetter K n (traceReflectSlot K n j t) =
      ((slotLetter K n t).1,
        Bool.xor (slotLetter K n t).2 (traceReflectBit K n j t)) := by
  rcases (traceSlotLayersEquiv K n).symm.surjective t with
    ⟨⟨a, ⟨⟨f, q⟩, b⟩⟩, rfl⟩
  by_cases hf : f = j
  · subst f
    rw [traceReflectSlot_layers_of_face]
    cases b <;> simp [traceReflectBit, slotLetter_traceSlotLayersEquiv_symm]
  · rw [traceReflectSlot_of_ne K n j _ (by simpa using hf)]
    simp [traceReflectBit, slotLetter_traceSlotLayersEquiv_symm, hf]

@[simp] theorem slotColor_traceReflectSlot {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s) (t : MixedTraceSlots K n) :
    slotColor K n (traceReflectSlot K n j t) = slotColor K n t := by
  change (slotLetter K n (traceReflectSlot K n j t)).1 = (slotLetter K n t).1
  rw [slotLetter_traceReflectSlot]

@[simp] theorem traceTranspose_reflectSlot {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s) (t : MixedTraceSlots K n) :
    traceTranspose K n (traceReflectSlot K n j t) =
      Bool.xor (traceTranspose K n t) (traceReflectBit K n j t) := by
  exact congrArg Prod.snd (slotLetter_traceReflectSlot K n j t)

/-- Reflection reverses the actual cyclic successor on its selected face. -/
theorem traceReflectSlot_next {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s) (t : MixedTraceSlots K n) :
    traceReflectSlot K n j (traceNext K n t) =
      if t.1 = j then (traceNext K n).symm (traceReflectSlot K n j t)
      else traceNext K n (traceReflectSlot K n j t) := by
  rcases t with ⟨a, u⟩
  haveI : NeZero (traceLetters K (n a)).length := u.neZero
  change traceReflectSlot K n j (traceNext K n (toLex ⟨a, u⟩)) =
    if a = j then (traceNext K n).symm (traceReflectSlot K n j (toLex ⟨a, u⟩))
    else traceNext K n (traceReflectSlot K n j (toLex ⟨a, u⟩))
  by_cases ha : a = j <;>
    simp [traceReflectSlot_apply, traceNext_apply, traceNext_symm_apply,
      ha, Fin.rev_add]

theorem traceReflectSlot_prev {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s) (t : MixedTraceSlots K n) :
    traceReflectSlot K n j ((traceNext K n).symm t) =
      if t.1 = j then traceNext K n (traceReflectSlot K n j t)
      else (traceNext K n).symm (traceReflectSlot K n j t) := by
  rcases t with ⟨a, u⟩
  haveI : NeZero (traceLetters K (n a)).length := u.neZero
  change traceReflectSlot K n j ((traceNext K n).symm (toLex ⟨a, u⟩)) =
    if a = j then traceNext K n (traceReflectSlot K n j (toLex ⟨a, u⟩))
    else (traceNext K n).symm (traceReflectSlot K n j (toLex ⟨a, u⟩))
  by_cases ha : a = j <;>
    simp [traceReflectSlot_apply, traceNext_apply, traceNext_symm_apply,
      ha, Fin.rev_sub]

/-- Conjugate the actual fixed-point-free Wick partner map by one face's
literal slot reflection. -/
def traceReflectMatching {s : ℕ} (K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (M : PerfectMatching (MixedTraceSlots K n)) :
    PerfectMatching (MixedTraceSlots K n) :=
  transportMatching (traceReflectSlot K n j) M

@[simp] theorem traceReflectMatching_partner {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (M : PerfectMatching (MixedTraceSlots K n)) (t : MixedTraceSlots K n) :
    (traceReflectMatching K n j M).partner t =
      traceReflectSlot K n j (M.partner (traceReflectSlot K n j t)) := rfl

@[simp] theorem traceReflectMatching_partner_image {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (M : PerfectMatching (MixedTraceSlots K n)) (t : MixedTraceSlots K n) :
    (traceReflectMatching K n j M).partner (traceReflectSlot K n j t) =
      traceReflectSlot K n j (M.partner t) := by
  rw [traceReflectMatching_partner, traceReflectSlot_apply_apply]

@[simp] theorem traceReflectMatching_reflectMatching {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (M : PerfectMatching (MixedTraceSlots K n)) :
    traceReflectMatching K n j (traceReflectMatching K n j M) = M := by
  apply perfectMatching_ext
  intro t
  simp only [traceReflectMatching_partner, traceReflectSlot_apply_apply]

theorem traceReflectMatching_colorCompatible {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (M : PerfectMatching (MixedTraceSlots K n))
    (hM : WickQuotient.traceColorCompatible K n M) :
    WickQuotient.traceColorCompatible K n (traceReflectMatching K n j M) := by
  intro t
  change slotColor K n t =
    slotColor K n (traceReflectSlot K n j (M.partner (traceReflectSlot K n j t)))
  rw [slotColor_traceReflectSlot]
  calc
    slotColor K n t = slotColor K n (traceReflectSlot K n j t) :=
      (slotColor_traceReflectSlot K n j t).symm
    _ = slotColor K n (M.partner (traceReflectSlot K n j t)) :=
      hM (traceReflectSlot K n j t)

/-- The actual endpoint map reflects the slot and reverses its polygon
endpoint role on the same face. -/
def traceReflectFlag {s : ℕ} (K : ℕ) (n : Fin s → ℕ) (j : Fin s) :
    Equiv.Perm (MixedTraceSlots K n × Bool) :=
  Function.Involutive.toPerm
    (fun f => (traceReflectSlot K n j f.1, Bool.xor f.2 (traceReflectBit K n j f.1))) (by
      rintro ⟨t, b⟩
      change (traceReflectSlot K n j (traceReflectSlot K n j t),
        Bool.xor (Bool.xor b (traceReflectBit K n j t))
          (traceReflectBit K n j (traceReflectSlot K n j t))) = (t, b)
      rw [traceReflectSlot_apply_apply, traceReflectBit_reflectSlot]
      cases b <;> cases traceReflectBit K n j t <;> rfl)

@[simp] theorem traceReflectFlag_apply {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s) (t : MixedTraceSlots K n) (b : Bool) :
    traceReflectFlag K n j (t, b) =
      (traceReflectSlot K n j t, Bool.xor b (traceReflectBit K n j t)) := rfl

/-- Reflecting a face gives an explicit isomorphism of the actual signed
Wick maps, including their literal cyclic corner involutions. -/
def traceReflectFlagIso {s : ℕ} (K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (M : PerfectMatching (MixedTraceSlots K n)) :
    FlagIso (traceFlagMap K n M)
      (traceFlagMap K n (traceReflectMatching K n j M)) where
  equiv := traceReflectFlag K n j
  map0 f := by
    rcases f with ⟨t, b⟩
    change (traceReflectSlot K n j t,
      Bool.xor (!b) (traceReflectBit K n j t)) =
        (traceReflectSlot K n j t, !(Bool.xor b (traceReflectBit K n j t)))
    cases b <;> cases traceReflectBit K n j t <;> rfl
  map1 f := by
    rcases f with ⟨t, b⟩
    cases b <;> by_cases ht : t.1 = j <;>
      simp [traceFlagMap_r1, SignedPairing.around_start,
        SignedPairing.around_end, traceReflectFlag_apply,
        traceReflectSlot_next, traceReflectSlot_prev, traceReflectBit,
        traceNext_face, traceNext_symm_face, ht]
  map2 f := by
    rcases f with ⟨t, b⟩
    change
      (traceReflectSlot K n j (M.partner t),
        Bool.xor
          (Bool.xor (Bool.xor b (traceTranspose K n t))
            (traceTranspose K n (M.partner t)))
          (traceReflectBit K n j (M.partner t))) =
      ((traceReflectMatching K n j M).partner (traceReflectSlot K n j t),
        Bool.xor
          (Bool.xor (Bool.xor b (traceReflectBit K n j t))
            (traceTranspose K n (traceReflectSlot K n j t)))
          (traceTranspose K n
            ((traceReflectMatching K n j M).partner (traceReflectSlot K n j t))))
    rw [traceReflectMatching_partner_image,
      traceTranspose_reflectSlot, traceTranspose_reflectSlot]
    cases b <;> cases traceTranspose K n t <;>
      cases traceTranspose K n (M.partner t) <;>
      cases traceReflectBit K n j t <;>
      cases traceReflectBit K n j (M.partner t) <;> rfl

private theorem acrossFaceAdjacent_iff_slots {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : PerfectMatching (MixedTraceSlots K n)) (a b : Fin s) :
    AcrossFaceAdjacent K n M a b ↔
      ∃ t : MixedTraceSlots K n, t.1 = a ∧ (M.partner t).1 = b := by
  constructor
  · rintro ⟨f, hf, hp⟩
    exact ⟨f.1, hf, hp⟩
  · rintro ⟨t, ht, hp⟩
    exact ⟨(t, false), ht, hp⟩

/-- Face reflection keeps the actual face-adjacency relation, even when a
labelled trace face is empty. -/
theorem traceReflectMatching_acrossFaceAdjacent_iff {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (M : PerfectMatching (MixedTraceSlots K n)) (a b : Fin s) :
    AcrossFaceAdjacent K n (traceReflectMatching K n j M) a b ↔
      AcrossFaceAdjacent K n M a b := by
  rw [acrossFaceAdjacent_iff_slots, acrossFaceAdjacent_iff_slots]
  constructor
  · rintro ⟨t, ht, hp⟩
    refine ⟨traceReflectSlot K n j t, ?_, ?_⟩
    · simpa only [traceReflectSlot_face] using ht
    · simpa only [traceReflectMatching_partner, traceReflectSlot_face] using hp
  · rintro ⟨t, ht, hp⟩
    refine ⟨traceReflectSlot K n j t, ?_, ?_⟩
    · simpa only [traceReflectSlot_face] using ht
    · simpa only [traceReflectMatching_partner_image, traceReflectSlot_face] using hp

theorem traceReflectMatching_connected_iff {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (M : PerfectMatching (MixedTraceSlots K n)) :
    TraceMatchingConnected K n (traceReflectMatching K n j M) ↔
      TraceMatchingConnected K n M := by
  have hrel : AcrossFaceAdjacent K n (traceReflectMatching K n j M) =
      AcrossFaceAdjacent K n M := by
    funext a b
    exact propext (traceReflectMatching_acrossFaceAdjacent_iff K n j M a b)
  simp only [traceMatchingConnected_iff_acrossReachable, hrel]

/-- The incidence isomorphism preserves graph defect without a positivity or
connectedness hypothesis. -/
theorem traceReflectMatching_graphDefect {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (M : PerfectMatching (MixedTraceSlots K n)) :
    (traceGraph K n (traceReflectMatching K n j M)).defect =
      (traceGraph K n M).defect :=
  (traceReflectFlagIso K n j M).incidenceEquiv.defect_eq.symm

private theorem fin_two_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

/-- Connectivity of the actual two-face matching supplies a literal pair
from the first face to the second. -/
theorem traceMatchingConnected_two_exists_crossPair
    (K : ℕ) (n : Fin 2 → ℕ)
    (M : PerfectMatching (MixedTraceSlots K n))
    (hconn : TraceMatchingConnected K n M) :
    ∃ t : MixedTraceSlots K n, t.1 = 0 ∧ (M.partner t).1 = 1 := by
  have hcross : ∃ t : MixedTraceSlots K n, (M.partner t).1 ≠ t.1 := by
    by_contra hnone
    have hsame : ∀ t : MixedTraceSlots K n, (M.partner t).1 = t.1 := by
      intro t
      by_contra ht
      exact hnone ⟨t, ht⟩
    have hadj : ∀ a b : Fin 2, AcrossFaceAdjacent K n M a b → a = b := by
      intro a b hab
      obtain ⟨t, ht, hp⟩ := (acrossFaceAdjacent_iff_slots K n M a b).mp hab
      exact ht.symm.trans ((hsame t).symm.trans hp)
    have h01 := Relation.EqvGen.eqvGen_le (r' := Eq) (fun {a b} hab => hadj a b hab)
      ((traceMatchingConnected_iff_acrossReachable K n M).mp hconn 0 1)
    exact (by decide : (0 : Fin 2) ≠ 1) h01
  obtain ⟨t, ht⟩ := hcross
  rcases fin_two_eq_zero_or_one t.1 with hzero | hone
  · refine ⟨t, hzero, ?_⟩
    rcases fin_two_eq_zero_or_one (M.partner t).1 with hpzero | hpone
    · exact False.elim (ht (hpzero.trans hzero.symm))
    · exact hpone
  · refine ⟨M.partner t, ?_, ?_⟩
    · rcases fin_two_eq_zero_or_one (M.partner t).1 with hpzero | hpone
      · exact hpzero
      · exact False.elim (ht (hpone.trans hone.symm))
    · rw [M.involutive]
      exact hone

/-- Face reflection as an involution of the exact compatible connected
matching type used in the cumulant sum. -/
def traceReflectCompatibleConnectedEquiv {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s) :
    Equiv.Perm (CompatibleTraceConnectedMatching K n) :=
  Function.Involutive.toPerm
    (fun M : CompatibleTraceConnectedMatching K n =>
      ⟨⟨traceReflectMatching K n j M.1.1,
        (traceReflectMatching_connected_iff K n j M.1.1).mpr M.1.2⟩,
        traceReflectMatching_colorCompatible K n j M.1.1 M.2⟩)
    (fun M => Subtype.ext (Subtype.ext (traceReflectMatching_reflectMatching K n j M.1.1)))

@[simp] theorem traceReflectCompatibleConnectedEquiv_apply_apply {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (M : CompatibleTraceConnectedMatching K n) :
    traceReflectCompatibleConnectedEquiv K n j
        (traceReflectCompatibleConnectedEquiv K n j M) = M :=
  (traceReflectCompatibleConnectedEquiv K n j).left_inv M


end

end GinibreProducts.Ribbon
