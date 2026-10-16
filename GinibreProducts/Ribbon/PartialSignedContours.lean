import GinibreProducts.Ribbon.BoundaryExpansionLetters
import GinibreProducts.Ribbon.LinearLeafCoordinates

/-!
# Signed partial contours with their literal word

The signed partner data on a finite boundary interval and the actual
compatible noncrossing partial Ginibre matching determine each other.
Both inverse identities concern the original finite positions. The length
may be zero or a proper fraction of a color period.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SignedPairing
noncomputable section

open GinibreProducts.Series.TreeContour

variable {K L : ℕ} [NeZero K] {phase : ZMod (2 * K)}

/-- All conditions refer to the original partner and literal finite word. -/
structure PartialContourConditions (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (L : ℕ) (P : SignedPairing (Fin L)) : Prop where
  noncrossing : P.LinearNoncrossing
  opposite : P.OppositePartners
  transpose_eq : ∀ i, P.transpose i =
    (ginibreLetter K (phase + (i.val : ZMod (2 * K)))).2
  color_partner : ∀ i,
    (ginibreLetter K (phase + ((P.partner i).val : ZMod (2 * K)))).1 =
      (ginibreLetter K (phase + (i.val : ZMod (2 * K)))).1

abbrev SignedPartialContour (K : ℕ) [NeZero K] (phase : ZMod (2 * K)) (L : ℕ) :=
  {P : SignedPairing (Fin L) // PartialContourConditions K phase L P}

theorem partialContourPairing_conditions (T : PartialGinibreContour K phase L) :
    PartialContourConditions K phase L (partialContourPairing T) where
  noncrossing := T.val.noncrossing
  opposite := partialContourPairing_opposite T
  transpose_eq _ := rfl
  color_partner i := (congrArg Prod.fst (T.property i)).symm

/-- Add the word-determined signs to the actual finite partial matching. -/
def toSignedPartialContour (T : PartialGinibreContour K phase L) :
    SignedPartialContour K phase L :=
  ⟨partialContourPairing T, partialContourPairing_conditions T⟩

/-- The original signed partner, with its proved finite-line noncrossing. -/
def fromSignedPartialContour (T : SignedPartialContour K phase L) :
    PartialGinibreContour K phase L := by
  let Q : LinearMatching L :=
    { partner := T.val.partner
      involutive := T.val.involutive
      no_fixed := T.val.free
      noncrossing := T.property.noncrossing }
  refine ⟨Q, ?_⟩
  intro i
  apply Prod.ext
  · exact (T.property.color_partner i).symm
  · change (ginibreLetter K (phase + (i.val : ZMod (2 * K)))).2 =
      !(ginibreLetter K (phase + ((T.val.partner i).val : ZMod (2 * K)))).2
    have hne := T.property.opposite i
    rw [T.property.transpose_eq i, T.property.transpose_eq (T.val.partner i)] at hne
    cases ha : (ginibreLetter K (phase + (i.val : ZMod (2 * K)))).2 <;>
      cases hb : (ginibreLetter K
        (phase + ((T.val.partner i).val : ZMod (2 * K)))).2 <;>
      simp_all

@[simp] theorem fromSignedPartialContour_partner (T : SignedPartialContour K phase L)
    (i : Fin L) :
    (fromSignedPartialContour T).val.partner i = T.val.partner i := rfl

private theorem signed_partial_pairing_ext {α : Type*} {P Q : SignedPairing α}
    (hp : P.partner = Q.partner) (ht : P.transpose = Q.transpose) : P = Q := by
  cases P
  cases Q
  cases hp
  cases ht
  rfl

@[simp] theorem fromSignedPartialContour_toSignedPartialContour
    (T : PartialGinibreContour K phase L) :
    fromSignedPartialContour (toSignedPartialContour T) = T := by
  apply Subtype.ext
  apply LinearMatching.ext
  rfl

@[simp] theorem toSignedPartialContour_fromSignedPartialContour
    (T : SignedPartialContour K phase L) :
    toSignedPartialContour (fromSignedPartialContour T) = T := by
  apply Subtype.ext
  apply signed_partial_pairing_ext
  · apply Equiv.ext
    intro i
    rfl
  · funext i
    exact (T.property.transpose_eq i).symm

/-- A genuine equivalence of the actual partial matching and its signed,
colored boundary restriction, with no supplied reconstruction identity. -/
def partialSignedContourEquiv (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (L : ℕ) :
    PartialGinibreContour K phase L ≃ SignedPartialContour K phase L where
  toFun := toSignedPartialContour
  invFun := fromSignedPartialContour
  left_inv := fromSignedPartialContour_toSignedPartialContour
  right_inv := toSignedPartialContour_fromSignedPartialContour

theorem partialContourPairing_injective :
    Function.Injective (partialContourPairing (K := K) (phase := phase) (L := L)) := by
  intro T U h
  apply (partialSignedContourEquiv K phase L).injective
  exact Subtype.ext h

theorem card_signedPartialContour :
    Nat.card (SignedPartialContour K phase L) = Nat.card (PartialGinibreContour K phase L) :=
  (Nat.card_congr (partialSignedContourEquiv K phase L)).symm

/-- Independent original intervals retain their individual phases and lengths. -/
def partialSignedContourFamilyEquiv {α : Type*} (K : ℕ) [NeZero K]
    (phase : α → ZMod (2 * K)) (ℓ : α → ℕ) :
    (∀ a, PartialGinibreContour K (phase a) (ℓ a)) ≃
      (∀ a, SignedPartialContour K (phase a) (ℓ a)) :=
  Equiv.piCongrRight (fun a => partialSignedContourEquiv K (phase a) (ℓ a))

end
end GinibreProducts.Ribbon.SignedPairing
