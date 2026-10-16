import GinibreProducts.Ribbon.FlagLeafFaces
import GinibreProducts.Ribbon.FlagIso

/-!
# Literal side deletion at a signed ribbon leaf

At a leaf the two paired sides are consecutive on their prescribed boundary
and have opposite transpose signs.  The surviving flags are exactly the
old flags on the other sides.  Their oriented successor skips the deleted
pair.  The strip involution and all surviving signs are unchanged.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SignedPairing

variable {α : Type*} (P : SignedPairing α) (next : Equiv.Perm α)

theorem leaf_corner_end_iff (a : α) :
    P.around next (a, true) = P.across (a, true) ↔
      P.partner a = next a ∧ P.transpose a ≠ P.transpose (P.partner a) := by
  constructor
  · intro h
    refine ⟨(congrArg Prod.fst h).symm, ?_⟩
    have hs := congrArg Prod.snd h
    change false = Bool.xor (Bool.xor true (P.transpose a))
      (P.transpose (P.partner a)) at hs
    intro hsame
    rw [hsame] at hs
    cases hb : P.transpose (P.partner a) <;> rw [hb] at hs <;> cases hs
  · rintro ⟨hpair, hsign⟩
    rw [P.around_end, P.across_of_opposite_sign a true hsign, hpair]
    rfl

theorem leaf_corner_start_iff (a : α) :
    P.around next (a, false) = P.across (a, false) ↔
      P.partner a = next.symm a ∧ P.transpose a ≠ P.transpose (P.partner a) := by
  constructor
  · intro h
    refine ⟨(congrArg Prod.fst h).symm, ?_⟩
    have hs := congrArg Prod.snd h
    change true = Bool.xor (Bool.xor false (P.transpose a))
      (P.transpose (P.partner a)) at hs
    intro hsame
    rw [hsame] at hs
    cases hb : P.transpose (P.partner a) <;> rw [hb] at hs <;> cases hs
  · rintro ⟨hpair, hsign⟩
    rw [P.around_start, P.across_of_opposite_sign a false hsign, hpair]
    rfl

/-- Every actual leaf flag identifies an adjacent opposite-signed Wick pair,
in one of the two directions of the prescribed boundary. -/
theorem adjacent_pair_of_leaf (f : P.Flag)
    (h : (P.flagMap next).r1 f = (P.flagMap next).r2 f) :
    (P.partner f.1 = next f.1 ∨ P.partner f.1 = next.symm f.1) ∧
      P.transpose f.1 ≠ P.transpose (P.partner f.1) := by
  rcases f with ⟨a, b⟩
  cases b with
  | false =>
      obtain ⟨hpair, hsign⟩ := (P.leaf_corner_start_iff next a).mp h
      exact ⟨Or.inr hpair, hsign⟩
  | true =>
      obtain ⟨hpair, hsign⟩ := (P.leaf_corner_end_iff next a).mp h
      exact ⟨Or.inl hpair, hsign⟩

/-- A leaf pair can always be presented at the ending flag of its first side. -/
theorem exists_end_leaf_of_leaf (f : P.Flag)
    (h : (P.flagMap next).r1 f = (P.flagMap next).r2 f) :
    ∃ a, P.partner a = next a ∧ P.transpose a ≠ P.transpose (P.partner a) := by
  obtain ⟨hpair, hsign⟩ := P.adjacent_pair_of_leaf next f h
  rcases hpair with hpair | hpair
  · exact ⟨f.1, hpair, hsign⟩
  · refine ⟨P.partner f.1, ?_, ?_⟩
    · rw [P.involutive f.1, hpair, next.apply_symm_apply]
    · rw [P.involutive f.1]
      exact fun h => hsign h.symm

/-- The side occurrences remaining after deleting one matched pair. -/
abbrev SurvivingSide (a : α) := {s : α // s ≠ a ∧ s ≠ P.partner a}

theorem partner_survives {a s : α} (hs : s ≠ a ∧ s ≠ P.partner a) :
    P.partner s ≠ a ∧ P.partner s ≠ P.partner a := by
  constructor
  · intro h
    have hh := congrArg P.partner h
    rw [P.involutive s] at hh
    exact hs.2 hh
  · intro h
    exact hs.1 (P.partner.injective h)

/-- The actual restricted signed pairing on surviving side occurrences. -/
def survivingPairing (a : α) : SignedPairing (P.SurvivingSide a) where
  partner :=
    { toFun := fun s => ⟨P.partner s.val, P.partner_survives s.property⟩
      invFun := fun s => ⟨P.partner s.val, P.partner_survives s.property⟩
      left_inv := fun s => Subtype.ext (P.involutive s.val)
      right_inv := fun s => Subtype.ext (P.involutive s.val) }
  involutive s := Subtype.ext (P.involutive s.val)
  free s h := P.free s.val (congrArg Subtype.val h)
  transpose s := P.transpose s.val

end GinibreProducts.Ribbon.SignedPairing

namespace GinibreProducts.Ribbon.FlagMap.LocalLeafData

section Reverse

variable {β : Type*} {M : FlagMap β} (D : M.LocalLeafData)

/-- Present the same leaf using its other incident flag. -/
def reverse : M.LocalLeafData where
  c := D.tip
  leaf := by rw [D.r1_tip, D.r2_tip]
  nonisolated := by
    rw [D.r0_tip, D.r2_b]
    intro h
    have hh := congrArg M.r1 h
    rw [M.involutive1 D.b] at hh
    exact D.x_ne_b hh.symm

end Reverse

variable {α : Type*} {P : SignedPairing α} {next : Equiv.Perm α}
    (D : (P.flagMap next).LocalLeafData)

include D in
theorem exists_end_presentation :
    ∃ E : (P.flagMap next).LocalLeafData, ∃ s : α, E.c = (s, true) := by
  cases hc' : D.c with
  | mk s b =>
    cases b with
    | true => exact ⟨D, s, hc'⟩
    | false =>
        have hsign := (P.adjacent_pair_of_leaf next D.c D.leaf).2
        refine ⟨D.reverse, P.partner s, ?_⟩
        change P.across D.c = (P.partner s, true)
        rw [hc'] at hsign ⊢
        rw [P.across_of_opposite_sign s false hsign]
        rfl

variable (a : α) (hc : D.c = (a, true))

include hc

theorem signed_end_pair : P.partner a = next a ∧
    P.transpose a ≠ P.transpose (P.partner a) := by
  apply (P.leaf_corner_end_iff next a).mp
  have h := D.leaf
  change P.around next D.c = P.across D.c at h
  rw [hc] at h
  exact h

theorem signed_a : D.a = (a, false) := by
  change (P.flagMap next).r0 D.c = (a, false)
  rw [hc]
  rfl

theorem signed_tip : D.tip = (P.partner a, false) := by
  change P.across D.c = _
  rw [hc, P.across_of_opposite_sign a true (D.signed_end_pair a hc).2]
  rfl

theorem signed_b : D.b = (P.partner a, true) := by
  change P.across D.a = _
  rw [D.signed_a a hc,
    P.across_of_opposite_sign a false (D.signed_end_pair a hc).2]
  rfl

theorem signed_x : D.x = (next.symm a, true) := by
  change P.around next D.a = _
  rw [D.signed_a a hc]
  rfl

theorem signed_y : D.y = (next (P.partner a), false) := by
  change P.around next D.b = _
  rw [D.signed_b a hc]
  rfl

theorem removed_iff_signed_side (s : α) (b : Bool) :
    D.removed (s, b) ↔ s = a ∨ s = P.partner a := by
  rw [LocalLeafData.removed, hc, D.signed_tip a hc, D.signed_a a hc, D.signed_b a hc]
  cases b <;> simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
    and_false, false_and, and_true, or_false, false_or, or_comm]

def signedFlagEquiv : D.Alive ≃ P.SurvivingSide a × Bool where
  toFun f := (⟨f.val.1, by
    constructor
    · intro h
      exact f.property ((D.removed_iff_signed_side a hc f.val.1 f.val.2).mpr (Or.inl h))
    · intro h
      exact f.property ((D.removed_iff_signed_side a hc f.val.1 f.val.2).mpr (Or.inr h))⟩,
    f.val.2)
  invFun f := ⟨(f.1.val, f.2), by
    rw [D.removed_iff_signed_side a hc]
    exact not_or.mpr f.1.property⟩
  left_inv f := Subtype.ext rfl
  right_inv f := Prod.ext (Subtype.ext rfl) rfl

theorem signedFlagEquiv_r0 (f : D.Alive) :
    D.signedFlagEquiv a hc (D.map.r0 f) =
      (P.survivingPairing a).along (D.signedFlagEquiv a hc f) := by
  apply Prod.ext
  · exact Subtype.ext rfl
  · rfl

theorem signedFlagEquiv_r2 (f : D.Alive) :
    D.signedFlagEquiv a hc (D.map.r2 f) =
      (P.survivingPairing a).across (D.signedFlagEquiv a hc f) := by
  apply Prod.ext
  · exact Subtype.ext rfl
  · rfl

/-- Surviving sides are precisely the start flags of the inherited boundary. -/
def signedStartEquiv : P.SurvivingSide a ≃
    (D.faceOrientation (P.faceOrientation next)).StartFlag where
  toFun s := ⟨⟨(s.val, false), by
    rw [D.removed_iff_signed_side a hc]
    exact not_or.mpr s.property⟩, rfl⟩
  invFun f := (D.signedFlagEquiv a hc f.val).1
  left_inv s := Subtype.ext rfl
  right_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact f.property.symm

/-- The literal first-return boundary successor after removing the pair. -/
noncomputable def survivingNext : Equiv.Perm (P.SurvivingSide a) :=
  (D.signedStartEquiv a hc).trans
    ((D.faceOrientation (P.faceOrientation next)).boundaryStep.trans
      (D.signedStartEquiv a hc).symm)

@[simp] theorem survivingNext_val_raw1 (s : P.SurvivingSide a) :
    (D.survivingNext a hc s).val = (D.raw1 (s.val, true)).1 := rfl

/-- The surviving successor skips exactly the consecutive paired sides.
The formula is in the original side labels and includes repeated visits to
the same supporting vertex. -/
theorem survivingNext_val [DecidableEq α] (s : P.SurvivingSide a) :
    (D.survivingNext a hc s).val =
      if next s.val = a then next (P.partner a) else next s.val := by
  rw [D.survivingNext_val_raw1]
  have hf : ¬ D.removed (s.val, true) := by
    rw [D.removed_iff_signed_side a hc]
    exact not_or.mpr s.property
  by_cases hnext : next s.val = a
  · rw [if_pos hnext]
    have hx : (s.val, true) = D.x := by
      rw [D.signed_x a hc]
      apply Prod.ext
      · apply next.injective
        exact hnext.trans (next.apply_symm_apply a).symm
      · rfl
    rw [hx, D.raw1_x, D.signed_y a hc]
  · rw [if_neg hnext]
    have hx : (s.val, true) ≠ D.x := by
      intro h
      rw [D.signed_x a hc] at h
      have hh := congrArg (fun f : P.Flag => next f.1) h
      rw [next.apply_symm_apply] at hh
      exact hnext hh
    have hy : (s.val, true) ≠ D.y := by
      intro h
      rw [D.signed_y a hc] at h
      exact Bool.false_ne_true (congrArg Prod.snd h).symm
    rw [D.raw1_eq_r1_of_ne hf hx hy]
    rfl

theorem signedFlagEquiv_r1_end (f : D.Alive) (hb : f.val.2 = true) :
    D.signedFlagEquiv a hc (D.map.r1 f) =
      (D.survivingNext a hc (D.signedFlagEquiv a hc f).1, false) := by
  apply Prod.ext
  · apply Subtype.ext
    change (D.raw1 f.val).1 =
      (D.survivingNext a hc (D.signedFlagEquiv a hc f).1).val
    rw [D.survivingNext_val_raw1]
    exact congrArg (fun z : P.Flag => (D.raw1 z).1) (Prod.ext rfl hb)
  · change (D.raw1 f.val).2 = false
    have ho := (D.faceOrientation (P.faceOrientation next)).corner f
    change (D.raw1 f.val).2 = !f.val.2 at ho
    simpa only [hb, Bool.not_true] using ho

/-- The actual pruned ribbon is the literal restricted signed pairing with
the boundary successor that skips the deleted pair.  Both directions of
every surviving strip, corner and side are included in this isomorphism. -/
noncomputable def signedFlagIso : FlagIso D.map
    ((P.survivingPairing a).flagMap (D.survivingNext a hc)) where
  equiv := D.signedFlagEquiv a hc
  map0 := D.signedFlagEquiv_r0 a hc
  map2 := D.signedFlagEquiv_r2 a hc
  map1 f := by
    let N := (P.survivingPairing a).flagMap (D.survivingNext a hc)
    have hend : ∀ g : D.Alive, g.val.2 = true →
        D.signedFlagEquiv a hc (D.map.r1 g) =
          N.r1 (D.signedFlagEquiv a hc g) := by
      intro g hg
      have heq : D.signedFlagEquiv a hc g =
          ((D.signedFlagEquiv a hc g).1, true) := Prod.ext rfl hg
      rw [heq]
      exact D.signedFlagEquiv_r1_end a hc g hg
    cases hb : f.val.2 with
    | true => exact hend f hb
    | false =>
        have hg : (D.map.r1 f).val.2 = true := by
          have ho := (D.faceOrientation (P.faceOrientation next)).corner f
          change (D.map.r1 f).val.2 = !f.val.2 at ho
          simpa only [hb, Bool.not_false] using ho
        have h := hend (D.map.r1 f) hg
        rw [D.map.involutive1 f] at h
        apply N.r1.injective
        rw [N.involutive1]
        exact h.symm

end GinibreProducts.Ribbon.FlagMap.LocalLeafData
