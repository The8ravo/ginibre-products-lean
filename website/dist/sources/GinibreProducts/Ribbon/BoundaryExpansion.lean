import GinibreProducts.Ribbon.Flags
import Mathlib.Data.Fin.SuccPred

/-!
# Literal insertion of signed side blocks

At each original side `a`, insert a block with `ℓ a` interior side
occurrences and retain `a` as the last occurrence. The interior occurrences
use their given signed matching. The retained occurrences use the original
signed matching. The expanded boundary follows each block in its exact
finite order and then enters the first occurrence of the next block.

The construction permits zero interior length. It assumes no plane-tree,
periodic-word, or reconstruction property of the inserted matchings.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SignedPairing

variable {α : Type*}

/-- The exact block label and position of an expanded side occurrence. -/
abbrev BoundarySlots (ℓ : α → ℕ) := Σ a : α, Fin (ℓ a + 1)

/-- Each expanded occurrence is an interior position or the retained last
side of its own labelled block. -/
theorem boundarySlot_eq_interior_or_last (ℓ : α → ℕ) (t : BoundarySlots ℓ) :
    (∃ i : Fin (ℓ t.1), t = ⟨t.1, i.castSucc⟩) ∨
      t = ⟨t.1, Fin.last (ℓ t.1)⟩ := by
  rcases t with ⟨a, i⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · exact Or.inr rfl
  · exact Or.inl ⟨i, rfl⟩

private def boundaryPartner (P : SignedPairing α) (ℓ : α → ℕ)
    (Q : ∀ a : α, SignedPairing (Fin (ℓ a)))
    (t : BoundarySlots ℓ) : BoundarySlots ℓ :=
  Fin.lastCases
    ⟨P.partner t.1, Fin.last (ℓ (P.partner t.1))⟩
    (fun i => ⟨t.1, ((Q t.1).partner i).castSucc⟩) t.2

private theorem boundaryPartner_interior (P : SignedPairing α) (ℓ : α → ℕ)
    (Q : ∀ a : α, SignedPairing (Fin (ℓ a))) (a : α) (i : Fin (ℓ a)) :
    boundaryPartner P ℓ Q ⟨a, i.castSucc⟩ =
      ⟨a, ((Q a).partner i).castSucc⟩ := by
  simp only [boundaryPartner, Fin.lastCases_castSucc]

private theorem boundaryPartner_last (P : SignedPairing α) (ℓ : α → ℕ)
    (Q : ∀ a : α, SignedPairing (Fin (ℓ a))) (a : α) :
    boundaryPartner P ℓ Q ⟨a, Fin.last (ℓ a)⟩ =
      ⟨P.partner a, Fin.last (ℓ (P.partner a))⟩ := by
  simp only [boundaryPartner, Fin.lastCases_last]

private theorem boundaryPartner_involutive (P : SignedPairing α) (ℓ : α → ℕ)
    (Q : ∀ a : α, SignedPairing (Fin (ℓ a))) :
    Function.Involutive (boundaryPartner P ℓ Q) := by
  rintro ⟨a, i⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [boundaryPartner_last]
    exact congrArg (fun b : α =>
      (⟨b, Fin.last (ℓ b)⟩ : BoundarySlots ℓ)) (P.involutive a)
  · simp only [boundaryPartner_interior]
    exact congrArg (fun j : Fin (ℓ a) =>
      (⟨a, j.castSucc⟩ : BoundarySlots ℓ)) ((Q a).involutive i)

private theorem boundaryPartner_free (P : SignedPairing α) (ℓ : α → ℕ)
    (Q : ∀ a : α, SignedPairing (Fin (ℓ a)))
    (t : BoundarySlots ℓ) : boundaryPartner P ℓ Q t ≠ t := by
  rcases t with ⟨a, i⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · intro h
    rw [boundaryPartner_last] at h
    exact P.free a (congrArg Sigma.fst h)
  · intro h
    rw [boundaryPartner_interior] at h
    have hv := congrArg (fun x : BoundarySlots ℓ => x.2.val) h
    exact (Q a).free i (Fin.ext hv)

private def boundaryTranspose (P : SignedPairing α) (ℓ : α → ℕ)
    (Q : ∀ a : α, SignedPairing (Fin (ℓ a)))
    (t : BoundarySlots ℓ) : Bool :=
  Fin.lastCases (P.transpose t.1) (fun i => (Q t.1).transpose i) t.2

/-- Insert the given signed matching at the interior positions of each
block, and retain the original matching at the last positions. -/
def boundaryExpand (P : SignedPairing α) (ℓ : α → ℕ)
    (Q : ∀ a : α, SignedPairing (Fin (ℓ a))) :
    SignedPairing (BoundarySlots ℓ) where
  partner :=
    { toFun := boundaryPartner P ℓ Q
      invFun := boundaryPartner P ℓ Q
      left_inv := boundaryPartner_involutive P ℓ Q
      right_inv := boundaryPartner_involutive P ℓ Q }
  involutive := boundaryPartner_involutive P ℓ Q
  free := boundaryPartner_free P ℓ Q
  transpose := boundaryTranspose P ℓ Q

@[simp] theorem boundaryExpand_partner_interior
    (P : SignedPairing α) (ℓ : α → ℕ)
    (Q : ∀ a : α, SignedPairing (Fin (ℓ a))) (a : α) (i : Fin (ℓ a)) :
    (P.boundaryExpand ℓ Q).partner ⟨a, i.castSucc⟩ =
      ⟨a, ((Q a).partner i).castSucc⟩ :=
  boundaryPartner_interior P ℓ Q a i

@[simp] theorem boundaryExpand_partner_last
    (P : SignedPairing α) (ℓ : α → ℕ)
    (Q : ∀ a : α, SignedPairing (Fin (ℓ a))) (a : α) :
    (P.boundaryExpand ℓ Q).partner ⟨a, Fin.last (ℓ a)⟩ =
      ⟨P.partner a, Fin.last (ℓ (P.partner a))⟩ :=
  boundaryPartner_last P ℓ Q a

@[simp] theorem boundaryExpand_transpose_interior
    (P : SignedPairing α) (ℓ : α → ℕ)
    (Q : ∀ a : α, SignedPairing (Fin (ℓ a))) (a : α) (i : Fin (ℓ a)) :
    (P.boundaryExpand ℓ Q).transpose ⟨a, i.castSucc⟩ = (Q a).transpose i := by
  simp only [boundaryExpand, boundaryTranspose, Fin.lastCases_castSucc]

@[simp] theorem boundaryExpand_transpose_last
    (P : SignedPairing α) (ℓ : α → ℕ)
    (Q : ∀ a : α, SignedPairing (Fin (ℓ a))) (a : α) :
    (P.boundaryExpand ℓ Q).transpose ⟨a, Fin.last (ℓ a)⟩ = P.transpose a := by
  simp only [boundaryExpand, boundaryTranspose, Fin.lastCases_last]

private def boundarySuccessor (ℓ : α → ℕ) (next : Equiv.Perm α)
    (t : BoundarySlots ℓ) : BoundarySlots ℓ :=
  Fin.lastCases ⟨next t.1, 0⟩ (fun i => ⟨t.1, i.succ⟩) t.2

private def boundaryPredecessor (ℓ : α → ℕ) (next : Equiv.Perm α)
    (t : BoundarySlots ℓ) : BoundarySlots ℓ :=
  Fin.cases ⟨next.symm t.1, Fin.last (ℓ (next.symm t.1))⟩
    (fun i => ⟨t.1, i.castSucc⟩) t.2

private theorem boundarySuccessor_interior (ℓ : α → ℕ) (next : Equiv.Perm α)
    (a : α) (i : Fin (ℓ a)) :
    boundarySuccessor ℓ next ⟨a, i.castSucc⟩ = ⟨a, i.succ⟩ := by
  simp only [boundarySuccessor, Fin.lastCases_castSucc]

private theorem boundarySuccessor_last (ℓ : α → ℕ) (next : Equiv.Perm α)
    (a : α) :
    boundarySuccessor ℓ next ⟨a, Fin.last (ℓ a)⟩ = ⟨next a, 0⟩ := by
  simp only [boundarySuccessor, Fin.lastCases_last]

private theorem boundaryPredecessor_zero (ℓ : α → ℕ) (next : Equiv.Perm α)
    (a : α) :
    boundaryPredecessor ℓ next ⟨a, 0⟩ =
      ⟨next.symm a, Fin.last (ℓ (next.symm a))⟩ := by
  simp only [boundaryPredecessor, Fin.cases_zero]

private theorem boundaryPredecessor_succ (ℓ : α → ℕ) (next : Equiv.Perm α)
    (a : α) (i : Fin (ℓ a)) :
    boundaryPredecessor ℓ next ⟨a, i.succ⟩ = ⟨a, i.castSucc⟩ := by
  simp only [boundaryPredecessor, Fin.cases_succ]

private theorem boundaryPredecessor_successor
    (ℓ : α → ℕ) (next : Equiv.Perm α) (t : BoundarySlots ℓ) :
    boundaryPredecessor ℓ next (boundarySuccessor ℓ next t) = t := by
  rcases t with ⟨a, i⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [boundarySuccessor_last, boundaryPredecessor_zero]
    exact congrArg (fun b : α =>
      (⟨b, Fin.last (ℓ b)⟩ : BoundarySlots ℓ)) (next.symm_apply_apply a)
  · simp only [boundarySuccessor_interior, boundaryPredecessor_succ]

private theorem boundarySuccessor_predecessor
    (ℓ : α → ℕ) (next : Equiv.Perm α) (t : BoundarySlots ℓ) :
    boundarySuccessor ℓ next (boundaryPredecessor ℓ next t) = t := by
  rcases t with ⟨a, i⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [boundaryPredecessor_zero, boundarySuccessor_last]
    exact congrArg (fun b : α => (⟨b, 0⟩ : BoundarySlots ℓ)) (next.apply_symm_apply a)
  · simp only [boundaryPredecessor_succ, boundarySuccessor_interior]

/-- The actual expanded face order: advance within the labelled block, then
pass from its retained last side to position zero of the next block. -/
def boundaryExpandNext (ℓ : α → ℕ) (next : Equiv.Perm α) :
    Equiv.Perm (BoundarySlots ℓ) where
  toFun := boundarySuccessor ℓ next
  invFun := boundaryPredecessor ℓ next
  left_inv := boundaryPredecessor_successor ℓ next
  right_inv := boundarySuccessor_predecessor ℓ next

@[simp] theorem boundaryExpandNext_apply_interior
    (ℓ : α → ℕ) (next : Equiv.Perm α) (a : α) (i : Fin (ℓ a)) :
    boundaryExpandNext ℓ next ⟨a, i.castSucc⟩ = ⟨a, i.succ⟩ :=
  boundarySuccessor_interior ℓ next a i

@[simp] theorem boundaryExpandNext_apply_last
    (ℓ : α → ℕ) (next : Equiv.Perm α) (a : α) :
    boundaryExpandNext ℓ next ⟨a, Fin.last (ℓ a)⟩ = ⟨next a, 0⟩ :=
  boundarySuccessor_last ℓ next a

@[simp] theorem boundaryExpandNext_symm_apply_succ
    (ℓ : α → ℕ) (next : Equiv.Perm α) (a : α) (i : Fin (ℓ a)) :
    (boundaryExpandNext ℓ next).symm ⟨a, i.succ⟩ = ⟨a, i.castSucc⟩ :=
  boundaryPredecessor_succ ℓ next a i

@[simp] theorem boundaryExpandNext_symm_apply_zero
    (ℓ : α → ℕ) (next : Equiv.Perm α) (a : α) :
    (boundaryExpandNext ℓ next).symm ⟨a, 0⟩ =
      ⟨next.symm a, Fin.last (ℓ (next.symm a))⟩ :=
  boundaryPredecessor_zero ℓ next a

end GinibreProducts.Ribbon.SignedPairing
