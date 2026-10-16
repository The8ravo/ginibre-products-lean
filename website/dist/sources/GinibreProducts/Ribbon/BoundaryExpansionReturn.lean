import GinibreProducts.Ribbon.BoundaryExpansion
import GinibreProducts.Ribbon.FirstArrival
import Mathlib.SetTheory.Cardinal.Finite

/-!
# First return and first arrival in literal expanded blocks

The retained occurrences are exactly the last positions of the expanded
blocks. A positive first return from the last position of block `a` ends at
the last position of block `next a`. First arrival at the last position of
block `a` has exactly the positions of that same labelled block as its fibre.
These statements retain the original block labels and finite positions,
including blocks with no interior occurrence.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SignedPairing

noncomputable section

open FirstReturn

variable {α : Type*}

/-- Include each original side as the retained last position of its block. -/
def boundaryLastEmbedding (ℓ : α → ℕ) : α ↪ BoundarySlots ℓ where
  toFun a := ⟨a, Fin.last (ℓ a)⟩
  inj' _ _ h := congrArg Sigma.fst h

/-- The literal subset retained by contraction of the inserted blocks. -/
def boundaryRetainedSet (ℓ : α → ℕ) : Set (BoundarySlots ℓ) :=
  Set.range (boundaryLastEmbedding ℓ)

@[simp] theorem boundaryRetainedSet_mem_iff (ℓ : α → ℕ) (t : BoundarySlots ℓ) :
    t ∈ boundaryRetainedSet ℓ ↔ t.2.val = ℓ t.1 := by
  constructor
  · rintro ⟨a, rfl⟩
    rfl
  · intro ht
    refine ⟨t.1, ?_⟩
    rcases t with ⟨a, i⟩
    change (⟨a, Fin.last (ℓ a)⟩ : BoundarySlots ℓ) = ⟨a, i⟩
    apply congrArg (fun k : Fin (ℓ a + 1) => (⟨a, k⟩ : BoundarySlots ℓ))
    apply Fin.ext
    exact ht.symm

@[simp] theorem boundaryLastEmbedding_mem (ℓ : α → ℕ) (a : α) :
    boundaryLastEmbedding ℓ a ∈ boundaryRetainedSet ℓ := ⟨a, rfl⟩

theorem boundaryInterior_not_mem (ℓ : α → ℕ) (a : α) (i : Fin (ℓ a)) :
    (⟨a, i.castSucc⟩ : BoundarySlots ℓ) ∉ boundaryRetainedSet ℓ := by
  rw [boundaryRetainedSet_mem_iff]
  exact ne_of_lt i.isLt

/-- The original side type is equivalent to the literal retained subset. -/
def boundaryRetainedEquiv (ℓ : α → ℕ) : α ≃ boundaryRetainedSet ℓ where
  toFun a := ⟨boundaryLastEmbedding ℓ a, boundaryLastEmbedding_mem ℓ a⟩
  invFun t := t.val.1
  left_inv _ := rfl
  right_inv t := by
    apply Subtype.ext
    rcases t with ⟨⟨a, i⟩, hi⟩
    change (⟨a, Fin.last (ℓ a)⟩ : BoundarySlots ℓ) = ⟨a, i⟩
    apply congrArg (fun k : Fin (ℓ a + 1) => (⟨a, k⟩ : BoundarySlots ℓ))
    apply Fin.ext
    exact ((boundaryRetainedSet_mem_iff ℓ ⟨a, i⟩).mp hi).symm

@[simp] theorem boundaryRetainedEquiv_val (ℓ : α → ℕ) (a : α) :
    (boundaryRetainedEquiv ℓ a).val = boundaryLastEmbedding ℓ a := rfl

/-- Every position first arrives at the retained last position of its own
block. The proof follows the literal successor, one interior position at a
time; no orbit or reconstruction hypothesis is supplied. -/
theorem boundaryExpand_arrival (ℓ : α → ℕ) (next : Equiv.Perm α)
    (a : α) (i : Fin (ℓ a + 1)) :
    Arrival (boundaryExpandNext ℓ next) (boundaryRetainedSet ℓ)
      ⟨a, i⟩ (boundaryLastEmbedding ℓ a) := by
  have main : ∀ d : ℕ, ∀ (a : α) (i : Fin (ℓ a + 1)), ℓ a - i.val = d →
      Arrival (boundaryExpandNext ℓ next) (boundaryRetainedSet ℓ)
        ⟨a, i⟩ (boundaryLastEmbedding ℓ a) := by
    intro d
    induction d with
    | zero =>
        intro a i hd
        have hi : i = Fin.last (ℓ a) := by
          apply Fin.ext
          have := i.isLt
          change i.val = ℓ a
          omega
        rw [hi]
        exact .here _ (boundaryLastEmbedding_mem ℓ a)
    | succ d ih =>
        intro a i hd
        have hi : i.val < ℓ a := by omega
        let u : Fin (ℓ a) := ⟨i.val, hi⟩
        have hiu : i = u.castSucc := Fin.ext rfl
        rw [hiu]
        refine .advance _ (boundaryInterior_not_mem ℓ a u) ?_
        rw [boundaryExpandNext_apply_interior]
        apply ih a u.succ
        change ℓ a - (i.val + 1) = d
        omega
  exact main (ℓ a - i.val) a i rfl

/-- First-arrival fibres retain exactly their original block label. -/
theorem boundaryExpand_arrival_iff (ℓ : α → ℕ) (next : Equiv.Perm α)
    (t : BoundarySlots ℓ) (a : α) :
    Arrival (boundaryExpandNext ℓ next) (boundaryRetainedSet ℓ)
        t (boundaryLastEmbedding ℓ a) ↔ t.1 = a := by
  constructor
  · intro h
    have heq := h.unique (boundaryExpand_arrival ℓ next t.1 t.2)
    exact (congrArg Sigma.fst heq).symm
  · intro ha
    rcases t with ⟨b, i⟩
    change b = a at ha
    subst b
    exact boundaryExpand_arrival ℓ next a i

/-- The complete first-arrival fibre is the exact finite position type of
the same block, with its last retained occurrence included. -/
def boundaryExpandArrivalFibreEquiv (ℓ : α → ℕ) (next : Equiv.Perm α) (a : α) :
    Fin (ℓ a + 1) ≃
      {t : BoundarySlots ℓ //
        Arrival (boundaryExpandNext ℓ next) (boundaryRetainedSet ℓ)
          t (boundaryLastEmbedding ℓ a)} :=
  Equiv.ofBijective
    (fun i => ⟨⟨a, i⟩, boundaryExpand_arrival ℓ next a i⟩)
    ⟨by
      intro i j hij
      apply Fin.ext
      have hslots := congrArg Subtype.val hij
      exact congrArg (fun t : BoundarySlots ℓ => t.2.val) hslots,
    by
      rintro ⟨⟨b, i⟩, hi⟩
      have hba : b = a := (boundaryExpand_arrival_iff ℓ next ⟨b, i⟩ a).mp hi
      subst b
      exact ⟨i, Subtype.ext rfl⟩⟩

@[simp] theorem boundaryExpandArrivalFibreEquiv_val
    (ℓ : α → ℕ) (next : Equiv.Perm α) (a : α) (i : Fin (ℓ a + 1)) :
    (boundaryExpandArrivalFibreEquiv ℓ next a i).val = ⟨a, i⟩ := rfl

theorem boundaryExpandArrivalFibre_card
    (ℓ : α → ℕ) (next : Equiv.Perm α) (a : α) :
    Nat.card {t : BoundarySlots ℓ //
      Arrival (boundaryExpandNext ℓ next) (boundaryRetainedSet ℓ)
        t (boundaryLastEmbedding ℓ a)} = ℓ a + 1 := by
  rw [← Nat.card_congr (boundaryExpandArrivalFibreEquiv ℓ next a)]
  simp

private theorem nextHit_of_next_arrival {β : Type*} {p : β → β}
    {A : Set β} {x y : β} (h : Arrival p A (p x) y) : NextHit p A x y := by
  by_cases hx : p x ∈ A
  · have heq := h.end_eq_of_mem hx
    rw [heq]
    exact .step x hx
  · exact .skip x hx (h.nextHit_of_not_mem hx)

/-- The first positive retained hit after the last side of block `a` is the
last side of block `next a`, even when that next block has zero interior. -/
theorem boundaryExpand_nextHit (ℓ : α → ℕ) (next : Equiv.Perm α) (a : α) :
    NextHit (boundaryExpandNext ℓ next) (boundaryRetainedSet ℓ)
      (boundaryLastEmbedding ℓ a) (boundaryLastEmbedding ℓ (next a)) := by
  apply nextHit_of_next_arrival
  change Arrival (boundaryExpandNext ℓ next) (boundaryRetainedSet ℓ)
    (boundaryExpandNext ℓ next ⟨a, Fin.last (ℓ a)⟩)
    (boundaryLastEmbedding ℓ (next a))
  rw [boundaryExpandNext_apply_last]
  exact boundaryExpand_arrival ℓ next (next a) 0

section Finite

variable [Finite α]

/-- The canonical induced first-return permutation is the original core
successor through the literal last-slot chart. -/
theorem boundaryExpand_induced_last (ℓ : α → ℕ) (next : Equiv.Perm α) (a : α) :
    induced (boundaryExpandNext ℓ next) (boundaryRetainedSet ℓ)
        (boundaryRetainedEquiv ℓ a) =
      boundaryRetainedEquiv ℓ (next a) := by
  apply Subtype.ext
  exact (induced_nextHit (boundaryExpandNext ℓ next) (boundaryRetainedSet ℓ)
    (boundaryRetainedEquiv ℓ a)).unique (boundaryExpand_nextHit ℓ next a)

theorem boundaryExpand_induced_eq (ℓ : α → ℕ) (next : Equiv.Perm α) :
    induced (boundaryExpandNext ℓ next) (boundaryRetainedSet ℓ) =
      (boundaryRetainedEquiv ℓ).permCongr next := by
  apply Equiv.ext
  intro t
  obtain ⟨a, rfl⟩ := (boundaryRetainedEquiv ℓ).surjective t
  simpa only [Equiv.permCongr_apply, Equiv.symm_apply_apply] using
    boundaryExpand_induced_last ℓ next a

end Finite

end

end GinibreProducts.Ribbon.SignedPairing
