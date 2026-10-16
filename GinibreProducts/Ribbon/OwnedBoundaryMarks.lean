import GinibreProducts.Ribbon.BoundaryTraceDecoder
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Original marks assigned to a prescribed retained side

The retained side on a marked reduced face is fixed.  A mark may occur at
any actual original corner assigned to that side, including a terminal
corner. Its coordinate keeps both its owner block and its finite position.
This gives the marked-side multiplier, rather than a whole-face multiplier.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.SignedPairing
noncomputable section
attribute [local instance] Classical.propDecidable

open GinibreProducts.Series.TreeContour

variable {α β : Type*} {K : ℕ} [NeZero K]
variable (ℓ : α → ℕ) (phase : α → ZMod (2 * K)) (owner : α → β)

abbrev OwnedBoundaryMark (b : β) :=
  {x : BoundarySlots ℓ // owner x.1 = b ∧
    boundaryExpandPhase ℓ phase x = (K : ZMod (2 * K))}

def ownedBoundaryMarkPositionEquiv (b : β) :
    OwnedBoundaryMark ℓ phase owner b ≃
      (Σ a : {a : α // owner a = b},
        {i : Fin (ℓ a.val + 1) //
          phase a.val + (i.val : ZMod (2 * K)) = (K : ZMod (2 * K))}) where
  toFun x := ⟨⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩⟩
  invFun x := ⟨⟨x.1.val, x.2.val⟩, x.1.property, x.2.property⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv x := by
    rcases x with ⟨⟨a, ha⟩, ⟨i, hi⟩⟩
    rfl

omit [NeZero K] in
theorem natCard_ownedBoundaryMark [Fintype α] (b : β) :
    Nat.card (OwnedBoundaryMark ℓ phase owner b) =
      ∑ a : {a : α // owner a = b}, Nat.card
        {i : Fin (ℓ a.val + 1) //
          phase a.val + (i.val : ZMod (2 * K)) = (K : ZMod (2 * K))} := by
  rw [Nat.card_congr (ownedBoundaryMarkPositionEquiv ℓ phase owner b), Nat.card_sigma]

abbrev OwnedBoundaryMarkChoices {s : ℕ} (marked : Fin s → β) :=
  ∀ j, OwnedBoundaryMark ℓ phase owner (marked j)

omit [NeZero K] in
theorem natCard_ownedBoundaryMarkChoices [Fintype α] {s : ℕ} (marked : Fin s → β) :
    Nat.card (OwnedBoundaryMarkChoices ℓ phase owner marked) =
      ∏ j : Fin s, ∑ a : {a : α // owner a = marked j}, Nat.card
        {i : Fin (ℓ a.val + 1) //
          phase a.val + (i.val : ZMod (2 * K)) = (K : ZMod (2 * K))} := by
  rw [Nat.card_pi]
  apply Finset.prod_congr rfl
  intro j _
  exact natCard_ownedBoundaryMark ℓ phase owner (marked j)

omit [NeZero K] in
theorem ownedBoundaryMark_label {s : ℕ} (label : α → Fin s) (ownerFace : β → Fin s)
    (howner : ∀ a, ownerFace (owner a) = label a) (marked : Fin s → β)
    (hmarked : ∀ j, ownerFace (marked j) = j)
    (marks : OwnedBoundaryMarkChoices ℓ phase owner marked) (j : Fin s) :
    label (marks j).val.1 = j :=
  (howner (marks j).val.1).symm.trans
    ((congrArg ownerFace (marks j).property.1).trans (hmarked j))

omit [NeZero K] in
/-- Marks on distinct labelled faces remain distinct original positions. -/
theorem ownedBoundaryMarkChoices_injective {s : ℕ} (label : α → Fin s)
    (ownerFace : β → Fin s) (howner : ∀ a, ownerFace (owner a) = label a)
    (marked : Fin s → β) (hmarked : ∀ j, ownerFace (marked j) = j)
    (marks : OwnedBoundaryMarkChoices ℓ phase owner marked) :
    Function.Injective (fun j => (marks j).val) := by
  intro i j h
  exact (ownedBoundaryMark_label ℓ phase owner label ownerFace howner
    marked hmarked marks i).symm.trans
      ((congrArg (fun x : BoundarySlots ℓ => label x.1) h).trans
        (ownedBoundaryMark_label ℓ phase owner label ownerFace howner marked hmarked marks j))

def ownedBoundaryTraceDecoderData [Fintype α] {s : ℕ}
    (next : Equiv.Perm α) (label : α → Fin s)
    (hlabel : ∀ a, label (next a) = label a)
    (hcycle : ∀ a b, label a = label b → next.SameCycle a b)
    (hseam : ∀ a, phase (next a) = phase a + (ℓ a : ZMod (2 * K)) + 1)
    (ownerFace : β → Fin s) (howner : ∀ a, ownerFace (owner a) = label a)
    (marked : Fin s → β) (hmarked : ∀ j, ownerFace (marked j) = j)
    (marks : OwnedBoundaryMarkChoices ℓ phase owner marked) :
    BoundaryTraceDecoder.Data (boundaryExpandNext ℓ next) K s :=
  boundaryExpandTraceDecoderData ℓ next label hlabel hcycle phase hseam
    (fun j => (marks j).val)
    (ownedBoundaryMark_label ℓ phase owner label ownerFace howner marked hmarked marks)
    (fun j => (marks j).property.2)

/-- The power of each face counts all its actual top occurrences and is
independent of which occurrence on its marked retained side was chosen. -/
theorem ownedBoundaryTraceDecoderData_powers_independent [Fintype α] {s : ℕ}
    (next : Equiv.Perm α) (label : α → Fin s)
    (hlabel : ∀ a, label (next a) = label a)
    (hcycle : ∀ a b, label a = label b → next.SameCycle a b)
    (hseam : ∀ a, phase (next a) = phase a + (ℓ a : ZMod (2 * K)) + 1)
    (ownerFace : β → Fin s) (howner : ∀ a, ownerFace (owner a) = label a)
    (marked : Fin s → β) (hmarked : ∀ j, ownerFace (marked j) = j)
    (marks marks' : OwnedBoundaryMarkChoices ℓ phase owner marked) :
    (ownedBoundaryTraceDecoderData ℓ phase owner next label hlabel hcycle hseam
      ownerFace howner marked hmarked marks).powers =
    (ownedBoundaryTraceDecoderData ℓ phase owner next label hlabel hcycle hseam
      ownerFace howner marked hmarked marks').powers := rfl

end
end GinibreProducts.Ribbon.SignedPairing
