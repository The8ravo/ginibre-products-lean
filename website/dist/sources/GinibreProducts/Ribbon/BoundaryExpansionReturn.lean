import GinibreProducts.Ribbon.BoundaryExpansion
import GinibreProducts.Ribbon.FirstReturn
import Mathlib.SetTheory.Cardinal.Finite

/-!
# First hits and interval charts of expanded boundaries

Iteration within a block gives its exact finite position. The last
positions are retained, so a positive first return goes to the end of
the next block, and each arrival fibre is its original labelled block.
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
    exact ⟨t.1, boundarySlot_ext_of_face_val rfl ht.symm⟩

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
  right_inv t := Subtype.ext (boundarySlot_ext_of_face_val rfl
    ((boundaryRetainedSet_mem_iff ℓ t.val).mp t.property).symm)

@[simp] theorem boundaryRetainedEquiv_val (ℓ : α → ℕ) (a : α) :
    (boundaryRetainedEquiv ℓ a).val = boundaryLastEmbedding ℓ a := rfl

theorem boundaryExpand_iterate_from_first (ℓ : α → ℕ) (next : Equiv.Perm α) (a : α) (i : Fin (ℓ a + 1)) :
    ((boundaryExpandNext ℓ next)^[i.val]) (⟨a, 0⟩ : BoundarySlots ℓ) = ⟨a, i⟩ := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    change ((boundaryExpandNext ℓ next)^[j.castSucc.val + 1]) ⟨a, 0⟩ = ⟨a, j.succ⟩
    rw [Function.iterate_succ_apply', ih, boundaryExpandNext_apply_interior]

theorem boundaryExpand_iterate_inside (ℓ : α → ℕ) (next : Equiv.Perm α)
    (a : α) (i : Fin (ℓ a + 1)) (m : ℕ) (hm : i.val + m < ℓ a + 1) :
    ((boundaryExpandNext ℓ next)^[m]) (⟨a, i⟩ : BoundarySlots ℓ) =
      ⟨a, ⟨i.val + m, hm⟩⟩ := by
  rw [← boundaryExpand_iterate_from_first ℓ next a i, ← Function.iterate_add_apply]
  simpa only [Nat.add_comm m i.val] using
    boundaryExpand_iterate_from_first ℓ next a ⟨i.val + m, hm⟩

theorem boundaryExpand_iterate_from_previous (ℓ : α → ℕ) (next : Equiv.Perm α) (a : α) (i : Fin (ℓ a + 1)) :
    ((boundaryExpandNext ℓ next)^[i.val + 1])
        (boundaryLastEmbedding ℓ (next.symm a)) = ⟨a, i⟩ := by
  rw [Function.iterate_succ_apply]
  change ((boundaryExpandNext ℓ next)^[i.val])
    (boundaryExpandNext ℓ next ⟨next.symm a, Fin.last (ℓ (next.symm a))⟩) = _
  rw [boundaryExpandNext_apply_last, next.apply_symm_apply]
  exact boundaryExpand_iterate_from_first ℓ next a i

theorem boundaryExpand_firstReturn_previous (ℓ : α → ℕ) (next : Equiv.Perm α) (a : α) :
    FirstReturn.IsFirst (boundaryExpandNext ℓ next) (boundaryRetainedSet ℓ)
      (boundaryLastEmbedding ℓ (next.symm a)) (ℓ a + 1) := by
  refine ⟨by omega, ?_, ?_⟩
  · have hh := boundaryExpand_iterate_from_previous ℓ next a (Fin.last (ℓ a))
    change ((boundaryExpandNext ℓ next)^[ℓ a + 1])
      (boundaryLastEmbedding ℓ (next.symm a)) = boundaryLastEmbedding ℓ a at hh
    rw [hh]
    exact boundaryLastEmbedding_mem ℓ a
  · intro k hk hkn hmem
    let i : Fin (ℓ a + 1) := ⟨k - 1, by omega⟩
    have hi : i.val + 1 = k := by dsimp [i]; omega
    have hh := boundaryExpand_iterate_from_previous ℓ next a i
    rw [hi] at hh
    rw [hh, boundaryRetainedSet_mem_iff] at hmem
    change k - 1 = ℓ a at hmem
    omega

/-- Every position first arrives at the retained last position of its own block. -/
theorem boundaryExpand_arrival (ℓ : α → ℕ) (next : Equiv.Perm α)
    (a : α) (i : Fin (ℓ a + 1)) :
    Arrival (boundaryExpandNext ℓ next) (boundaryRetainedSet ℓ)
      ⟨a, i⟩ (boundaryLastEmbedding ℓ a) := by
  have hi : i.val ≤ ℓ a := Nat.le_of_lt_succ i.isLt
  refine arrival_of_length_certificate (n := ℓ a - i.val)
    (boundaryLastEmbedding_mem ℓ a) ?_ (fun m hm => ?_)
  · rw [boundaryExpand_iterate_inside ℓ next a i _ (by omega)]
    exact boundarySlot_ext_of_face_val rfl (Nat.add_sub_of_le hi)
  · rw [boundaryExpand_iterate_inside ℓ next a i _ (by omega), boundaryRetainedSet_mem_iff]
    change i.val + m ≠ ℓ a
    omega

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

/-- The first positive retained hit after the last side of block `a` is the
last side of block `next a`, even when that next block has zero interior. -/
theorem boundaryExpand_nextHit (ℓ : α → ℕ) (next : Equiv.Perm α) (a : α) :
    NextHit (boundaryExpandNext ℓ next) (boundaryRetainedSet ℓ)
      (boundaryLastEmbedding ℓ a) (boundaryLastEmbedding ℓ (next a)) := by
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

section Charts

variable {α β : Type}

private theorem boundaryChart_firstReturn (p : Equiv.Perm α) (ℓ : α → ℕ)
    (q : Equiv.Perm β) (e : BoundarySlots ℓ ≃ β)
    (he : ∀ x, e (boundaryExpandNext ℓ p x) = q (e x)) (a : α) :
    IsFirst q (e '' boundaryRetainedSet ℓ)
      (e (boundaryLastEmbedding ℓ (p.symm a))) (ℓ a + 1) := by
  have hc : Function.Semiconj e (boundaryExpandNext ℓ p) q := he
  have hraw := boundaryExpand_firstReturn_previous ℓ p a
  refine ⟨hraw.pos, ?_, ?_⟩
  · rw [← hc.iterate_right]
    exact Set.mem_image_of_mem _ hraw.hit
  · intro k hk hkn hmem
    rw [← hc.iterate_right] at hmem
    exact hraw.avoid k hk hkn (e.injective.mem_set_image.mp hmem)

/-- The full block lengths are forced by the actual original successor
and the labelled retained-last occurrences. -/
theorem boundaryChart_lengths_eq [Fintype α] [Fintype β]
    (p : Equiv.Perm α) (ℓ m : α → ℕ) (q : Equiv.Perm β)
    (e : BoundarySlots ℓ ≃ β) (f : BoundarySlots m ≃ β)
    (he : ∀ x, e (boundaryExpandNext ℓ p x) = q (e x))
    (hf : ∀ x, f (boundaryExpandNext m p x) = q (f x))
    (hlast : ∀ a, e ⟨a, Fin.last (ℓ a)⟩ = f ⟨a, Fin.last (m a)⟩) :
    ∀ a, ℓ a = m a := by
  intro a
  have hset : e '' boundaryRetainedSet ℓ = f '' boundaryRetainedSet m := by
    simp only [boundaryRetainedSet, ← Set.range_comp']
    exact congrArg Set.range (funext hlast)
  have hfirst := boundaryChart_firstReturn p ℓ q e he a
  have hother := boundaryChart_firstReturn p m q f hf a
  have hprevious := hlast (p.symm a)
  change e (boundaryLastEmbedding ℓ (p.symm a)) =
    f (boundaryLastEmbedding m (p.symm a)) at hprevious
  rw [hset, hprevious] at hfirst
  exact Nat.add_right_cancel (hfirst.unique hother)

/-- Equality holds at every literal position; the finite cast changes
only its bound. -/
theorem boundaryChart_apply_eq [Fintype α] [Fintype β]
    (p : Equiv.Perm α) (ℓ m : α → ℕ) (q : Equiv.Perm β)
    (e : BoundarySlots ℓ ≃ β) (f : BoundarySlots m ≃ β)
    (he : ∀ x, e (boundaryExpandNext ℓ p x) = q (e x))
    (hf : ∀ x, f (boundaryExpandNext m p x) = q (f x))
    (hlast : ∀ a, e ⟨a, Fin.last (ℓ a)⟩ = f ⟨a, Fin.last (m a)⟩)
    (a : α) (i : Fin (ℓ a + 1)) :
    e ⟨a, i⟩ = f ⟨a, Fin.cast
      (congrArg (fun L => L + 1) (boundaryChart_lengths_eq p ℓ m q e f he hf hlast a)) i⟩ := by
  let j : Fin (m a + 1) := Fin.cast
    (congrArg (fun L => L + 1) (boundaryChart_lengths_eq p ℓ m q e f he hf hlast a)) i
  change e ⟨a, i⟩ = f ⟨a, j⟩
  rw [← boundaryExpand_iterate_from_previous ℓ p a i,
    ← boundaryExpand_iterate_from_previous m p a j,
    Function.Semiconj.iterate_right he, Function.Semiconj.iterate_right hf]
  exact congrArg (q^[i.val + 1]) (hlast (p.symm a))

end Charts

end

end GinibreProducts.Ribbon.SignedPairing
