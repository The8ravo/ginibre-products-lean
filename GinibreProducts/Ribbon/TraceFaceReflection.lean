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
    Equiv.Perm (MixedTraceSlots K n) where
  toFun t := toLex ⟨t.1, if t.1 = j then t.2.rev else t.2⟩
  invFun t := toLex ⟨t.1, if t.1 = j then t.2.rev else t.2⟩
  left_inv t := by
    rcases t with ⟨a, u⟩
    change (toLex ⟨a, if a = j then (if a = j then u.rev else u).rev
      else (if a = j then u.rev else u)⟩ : MixedTraceSlots K n) = toLex ⟨a, u⟩
    by_cases h : a = j <;> simp [h]
  right_inv t := by
    rcases t with ⟨a, u⟩
    change (toLex ⟨a, if a = j then (if a = j then u.rev else u).rev
      else (if a = j then u.rev else u)⟩ : MixedTraceSlots K n) = toLex ⟨a, u⟩
    by_cases h : a = j <;> simp [h]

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

theorem traceReflectSlot_involutive {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s) :
    Function.Involutive (traceReflectSlot K n j) :=
  traceReflectSlot_apply_apply K n j

theorem traceReflectSlot_of_ne {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (t : MixedTraceSlots K n) (h : t.1 ≠ j) :
    traceReflectSlot K n j t = t := by
  rcases t with ⟨a, u⟩
  change a ≠ j at h
  change (toLex ⟨a, if a = j then u.rev else u⟩ : MixedTraceSlots K n) =
    toLex ⟨a, u⟩
  rw [if_neg h]

/-- The selected occurrence has the literal reflected index `L - 1 - i`. -/
theorem traceReflectSlot_val_of_face {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (t : MixedTraceSlots K n) (h : t.1 = j) :
    (traceReflectSlot K n j t).2.val =
      (traceLetters K (n t.1)).length - 1 - t.2.val := by
  rcases t with ⟨a, u⟩
  change a = j at h
  change (if a = j then u.rev else u).val =
    (traceLetters K (n a)).length - 1 - u.val
  rw [if_pos h, Fin.val_rev]
  omega

/-- Every trace word has even length, so its slot reflection has no fixed
occurrence. Empty faces supply no slot to this statement. -/
theorem traceReflectSlot_ne_self_of_face {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (t : MixedTraceSlots K n) (ht : t.1 = j) :
    traceReflectSlot K n j t ≠ t := by
  intro heq
  have hv := congrArg (fun x : MixedTraceSlots K n => x.2.val) heq
  rw [traceReflectSlot_val_of_face K n j t ht] at hv
  have hlt := t.2.isLt
  have hlen : (traceLetters K (n t.1)).length = 2 * (K * n t.1) :=
    (length_traceLetters K (n t.1)).trans (Nat.mul_assoc 2 K (n t.1))
  omega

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

@[simp] theorem traceReflectBit_next {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s) (t : MixedTraceSlots K n) :
    traceReflectBit K n j (traceNext K n t) = traceReflectBit K n j t := by
  simp only [traceReflectBit, traceNext_face]

@[simp] theorem traceReflectBit_prev {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s) (t : MixedTraceSlots K n) :
    traceReflectBit K n j ((traceNext K n).symm t) =
      traceReflectBit K n j t := by
  simp only [traceReflectBit, traceNext_symm_face]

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

theorem traceReflectMatching_colorCompatible_iff {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (M : PerfectMatching (MixedTraceSlots K n)) :
    WickQuotient.traceColorCompatible K n (traceReflectMatching K n j M) ↔
      WickQuotient.traceColorCompatible K n M := by
  constructor
  · intro hM
    have h := traceReflectMatching_colorCompatible K n j
      (traceReflectMatching K n j M) hM
    simpa only [traceReflectMatching_reflectMatching] using h
  · exact traceReflectMatching_colorCompatible K n j M

/-- The actual endpoint map reflects the slot and reverses its polygon
endpoint role on the same face. -/
def traceReflectFlag {s : ℕ} (K : ℕ) (n : Fin s → ℕ) (j : Fin s) :
    Equiv.Perm (MixedTraceSlots K n × Bool) where
  toFun f := (traceReflectSlot K n j f.1,
    Bool.xor f.2 (traceReflectBit K n j f.1))
  invFun f := (traceReflectSlot K n j f.1,
    Bool.xor f.2 (traceReflectBit K n j f.1))
  left_inv f := by
    rcases f with ⟨t, b⟩
    change (traceReflectSlot K n j (traceReflectSlot K n j t),
      Bool.xor (Bool.xor b (traceReflectBit K n j t))
        (traceReflectBit K n j (traceReflectSlot K n j t))) = (t, b)
    rw [traceReflectSlot_apply_apply, traceReflectBit_reflectSlot]
    cases b <;> cases traceReflectBit K n j t <;> rfl
  right_inv f := by
    rcases f with ⟨t, b⟩
    change (traceReflectSlot K n j (traceReflectSlot K n j t),
      Bool.xor (Bool.xor b (traceReflectBit K n j t))
        (traceReflectBit K n j (traceReflectSlot K n j t))) = (t, b)
    rw [traceReflectSlot_apply_apply, traceReflectBit_reflectSlot]
    cases b <;> cases traceReflectBit K n j t <;> rfl

@[simp] theorem traceReflectFlag_apply {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s) (t : MixedTraceSlots K n) (b : Bool) :
    traceReflectFlag K n j (t, b) =
      (traceReflectSlot K n j t, Bool.xor b (traceReflectBit K n j t)) := rfl

/-- Reflection preserves the raw matrix row endpoint. -/
@[simp] theorem traceReflectFlag_rowFlag {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s) (t : MixedTraceSlots K n) :
    traceReflectFlag K n j (rowFlag K n t) =
      rowFlag K n (traceReflectSlot K n j t) := by
  change (traceReflectSlot K n j t,
    Bool.xor (traceTranspose K n t) (traceReflectBit K n j t)) =
      (traceReflectSlot K n j t, traceTranspose K n (traceReflectSlot K n j t))
  rw [traceTranspose_reflectSlot]

/-- Reflection also preserves the raw matrix column endpoint. -/
@[simp] theorem traceReflectFlag_colFlag {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s) (t : MixedTraceSlots K n) :
    traceReflectFlag K n j (colFlag K n t) =
      colFlag K n (traceReflectSlot K n j t) := by
  change (traceReflectSlot K n j t,
    Bool.xor (!(traceTranspose K n t)) (traceReflectBit K n j t)) =
      (traceReflectSlot K n j t, !(traceTranspose K n (traceReflectSlot K n j t)))
  rw [traceTranspose_reflectSlot]
  cases traceTranspose K n t <;> cases traceReflectBit K n j t <;> rfl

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

@[simp] theorem traceReflectFlagIso_equiv {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (M : PerfectMatching (MixedTraceSlots K n))
    (t : MixedTraceSlots K n) (b : Bool) :
    (traceReflectFlagIso K n j M).equiv (t, b) =
      (traceReflectSlot K n j t, Bool.xor b (traceReflectBit K n j t)) := rfl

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

theorem traceReflectMatching_graphConnected_iff {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (M : PerfectMatching (MixedTraceSlots K n)) :
    (traceGraph K n (traceReflectMatching K n j M)).Connected ↔
      (traceGraph K n M).Connected := by
  let e := (traceReflectFlagIso K n j M).incidenceEquiv
  exact ⟨e.symm.connected_map, e.connected_map⟩

/-- Positive trace powers identify these flag vertices with the free index
classes in the literal Wick quotient. -/
theorem traceReflectMatching_vertexCount {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (M : PerfectMatching (MixedTraceSlots K n))
    (hK : 0 < K) (hn : ∀ a : Fin s, 0 < n a) :
    WickQuotient.traceVertexCount K n (traceReflectMatching K n j M) =
      WickQuotient.traceVertexCount K n M := by
  rw [← traceGraph_vertexCount K n (traceReflectMatching K n j M) hK hn,
    ← traceGraph_vertexCount K n M hK hn]
  exact (traceReflectFlagIso K n j M).incidenceEquiv.card_vertex_eq.symm

theorem traceReflectMatching_vertexWeight {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (M : PerfectMatching (MixedTraceSlots K n))
    (hK : 0 < K) (hn : ∀ a : Fin s, 0 < n a) (x : ℝ) :
    x ^ WickQuotient.traceVertexCount K n (traceReflectMatching K n j M) =
      x ^ WickQuotient.traceVertexCount K n M := by
  rw [traceReflectMatching_vertexCount K n j M hK hn]

/-- The actual Gaussian quotient summand, including its factor-compatibility
test, is invariant under the literal face reflection. -/
theorem traceReflectMatching_wickWeight {s : ℕ}
    (N K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (M : PerfectMatching (MixedTraceSlots K n))
    (hK : 0 < K) (hn : ∀ a : Fin s, 0 < n a) :
    (if WickQuotient.traceColorCompatible K n (traceReflectMatching K n j M)
      then (N : ℝ) ^ WickQuotient.traceVertexCount K n (traceReflectMatching K n j M)
      else 0) =
    (if WickQuotient.traceColorCompatible K n M
      then (N : ℝ) ^ WickQuotient.traceVertexCount K n M else 0) := by
  simp only [traceReflectMatching_colorCompatible_iff,
    traceReflectMatching_vertexCount K n j M hK hn]

/-- The exact normalized dimension weight of the original Wick term is
unchanged. This includes every scalar factor in the trace normalization. -/
theorem traceReflectMatching_normalizedWeight {s : ℕ}
    (N K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (M : PerfectMatching (MixedTraceSlots K n))
    (hK : 0 < K) (hn : ∀ a : Fin s, 0 < n a) :
    ((lambda K)⁻¹ ^ (∑ a : Fin s, n a) *
        (N : ℝ)⁻¹ ^ (K * ∑ a : Fin s, n a)) *
        (N : ℝ) ^ WickQuotient.traceVertexCount K n (traceReflectMatching K n j M) =
      ((lambda K)⁻¹ ^ (∑ a : Fin s, n a) *
        (N : ℝ)⁻¹ ^ (K * ∑ a : Fin s, n a)) *
        (N : ℝ) ^ WickQuotient.traceVertexCount K n M := by
  rw [traceReflectMatching_vertexCount K n j M hK hn]

theorem traceReflectMatching_defectWeight {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (M : PerfectMatching (MixedTraceSlots K n)) (x : ℝ) :
    x ^ (-(traceGraph K n (traceReflectMatching K n j M)).defect) =
      x ^ (-(traceGraph K n M).defect) := by
  rw [traceReflectMatching_graphDefect]

/-- A cross-face pair witnesses that this conjugation changes the literal
partner map: its unreflected endpoint stays fixed and its reflected endpoint
cannot stay fixed because the selected face length is even. -/
theorem traceReflectMatching_ne_of_crossPair {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (M : PerfectMatching (MixedTraceSlots K n)) (t : MixedTraceSlots K n)
    (ht : t.1 ≠ j) (hp : (M.partner t).1 = j) :
    traceReflectMatching K n j M ≠ M := by
  intro heq
  have hpartner := congrArg
    (fun Q : PerfectMatching (MixedTraceSlots K n) => Q.partner t) heq
  rw [traceReflectMatching_partner, traceReflectSlot_of_ne K n j t ht] at hpartner
  exact traceReflectSlot_ne_self_of_face K n j (M.partner t) hp hpartner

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
    have hreaches : ∀ {a b : Fin 2},
        Relation.EqvGen (AcrossFaceAdjacent K n M) a b → a = b := by
      intro a b hab
      induction hab with
      | rel a b hab => exact hadj a b hab
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ihab ihbc => exact ihab.trans ihbc
    have h01 := hreaches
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

/-- Reflecting the second face acts freely on the actual connected Wick
matchings. No color or positivity assumption is needed for distinctness. -/
theorem traceReflectMatching_two_ne
    (K : ℕ) (n : Fin 2 → ℕ)
    (M : PerfectMatching (MixedTraceSlots K n))
    (hconn : TraceMatchingConnected K n M) :
    traceReflectMatching K n (1 : Fin 2) M ≠ M := by
  obtain ⟨t, ht, hp⟩ := traceMatchingConnected_two_exists_crossPair K n M hconn
  apply traceReflectMatching_ne_of_crossPair K n (1 : Fin 2) M t _ hp
  rw [ht]
  decide

/-- Face reflection as an involution of the exact compatible connected
matching type used in the cumulant sum. -/
def traceReflectCompatibleConnectedEquiv {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s) :
    Equiv.Perm (CompatibleTraceConnectedMatching K n) where
  toFun M :=
    ⟨⟨traceReflectMatching K n j M.1.1,
      (traceReflectMatching_connected_iff K n j M.1.1).mpr M.1.2⟩,
      traceReflectMatching_colorCompatible K n j M.1.1 M.2⟩
  invFun M :=
    ⟨⟨traceReflectMatching K n j M.1.1,
      (traceReflectMatching_connected_iff K n j M.1.1).mpr M.1.2⟩,
      traceReflectMatching_colorCompatible K n j M.1.1 M.2⟩
  left_inv M := by
    apply Subtype.ext
    apply Subtype.ext
    exact traceReflectMatching_reflectMatching K n j M.1.1
  right_inv M := by
    apply Subtype.ext
    apply Subtype.ext
    exact traceReflectMatching_reflectMatching K n j M.1.1

@[simp] theorem traceReflectCompatibleConnectedEquiv_matching {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (M : CompatibleTraceConnectedMatching K n) :
    (traceReflectCompatibleConnectedEquiv K n j M).1.1 =
      traceReflectMatching K n j M.1.1 := rfl

@[simp] theorem traceReflectCompatibleConnectedEquiv_apply_apply {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (M : CompatibleTraceConnectedMatching K n) :
    traceReflectCompatibleConnectedEquiv K n j
        (traceReflectCompatibleConnectedEquiv K n j M) = M :=
  (traceReflectCompatibleConnectedEquiv K n j).left_inv M

theorem traceReflectCompatibleConnectedEquiv_two_ne
    (K : ℕ) (n : Fin 2 → ℕ)
    (M : CompatibleTraceConnectedMatching K n) :
    traceReflectCompatibleConnectedEquiv K n (1 : Fin 2) M ≠ M := by
  intro heq
  have hm := congrArg
    (fun Q : CompatibleTraceConnectedMatching K n => Q.1.1) heq
  exact traceReflectMatching_two_ne K n M.1.1 M.1.2 hm

/-- The two face-orientation choices give two distinct original Wick
matchings, not merely two formal weights or two labels on one matching. -/
def traceTwoFaceOrientationEmbedding
    (K : ℕ) (n : Fin 2 → ℕ)
    (M : CompatibleTraceConnectedMatching K n) :
    Bool ↪ CompatibleTraceConnectedMatching K n where
  toFun b := if b then traceReflectCompatibleConnectedEquiv K n 1 M else M
  inj' := by
    intro b c hbc
    cases b <;> cases c
    · rfl
    · exact False.elim
        (traceReflectCompatibleConnectedEquiv_two_ne K n M hbc.symm)
    · exact False.elim
        (traceReflectCompatibleConnectedEquiv_two_ne K n M hbc)
    · rfl

theorem traceTwoFaceOrientationEmbedding_graphDefect
    (K : ℕ) (n : Fin 2 → ℕ)
    (M : CompatibleTraceConnectedMatching K n) (b : Bool) :
    (traceGraph K n (traceTwoFaceOrientationEmbedding K n M b).1.1).defect =
      (traceGraph K n M.1.1).defect := by
  cases b with
  | false => rfl
  | true => exact traceReflectMatching_graphDefect K n 1 M.1.1

theorem traceTwoFaceOrientationEmbedding_vertexWeight
    (K : ℕ) (n : Fin 2 → ℕ)
    (M : CompatibleTraceConnectedMatching K n)
    (hK : 0 < K) (hn : ∀ a : Fin 2, 0 < n a) (x : ℝ) (b : Bool) :
    x ^ WickQuotient.traceVertexCount K n
        (traceTwoFaceOrientationEmbedding K n M b).1.1 =
      x ^ WickQuotient.traceVertexCount K n M.1.1 := by
  cases b with
  | false => rfl
  | true => exact traceReflectMatching_vertexWeight K n 1 M.1.1 hK hn x

end

end GinibreProducts.Ribbon
