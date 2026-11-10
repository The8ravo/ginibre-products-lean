import GinibreProducts.Ribbon.BoundaryExpansionReturn

/-!
# Literal ordinal coordinates of an expanded boundary interval

Starting after the last retained occurrence of the preceding core side,
the next positions are exactly the finite positions of the current block.
The first positive retained return has the full block width, including its
last occurrence.  A singleton core circuit therefore retains the entire
original interval.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SignedPairing
noncomputable section

variable {α : Type*} (ℓ : α → ℕ) (next : Equiv.Perm α)

theorem boundaryExpand_iterate_from_first (a : α) (i : Fin (ℓ a + 1)) :
    ((boundaryExpandNext ℓ next)^[i.val]) (⟨a, 0⟩ : BoundarySlots ℓ) = ⟨a, i⟩ := by
  have main : ∀ n : ℕ, ∀ hn : n ≤ ℓ a,
      ((boundaryExpandNext ℓ next)^[n]) (⟨a, 0⟩ : BoundarySlots ℓ) =
        ⟨a, ⟨n, by omega⟩⟩ := by
    intro n
    induction n with
    | zero => intro hn; simp
    | succ n ih =>
      intro hn
      rw [Function.iterate_succ_apply', ih (by omega)]
      let j : Fin (ℓ a) := ⟨n, by omega⟩
      change boundaryExpandNext ℓ next ⟨a, j.castSucc⟩ = ⟨a, j.succ⟩
      exact boundaryExpandNext_apply_interior ℓ next a j
  exact main i.val (by have := i.isLt; omega)

theorem boundaryExpand_iterate_from_previous (a : α) (i : Fin (ℓ a + 1)) :
    ((boundaryExpandNext ℓ next)^[i.val + 1])
        (boundaryLastEmbedding ℓ (next.symm a)) = ⟨a, i⟩ := by
  rw [Function.iterate_succ_apply]
  change ((boundaryExpandNext ℓ next)^[i.val])
    (boundaryExpandNext ℓ next ⟨next.symm a, Fin.last (ℓ (next.symm a))⟩) = _
  rw [boundaryExpandNext_apply_last, next.apply_symm_apply]
  exact boundaryExpand_iterate_from_first ℓ next a i

theorem boundaryExpand_firstReturn_previous (a : α) :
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

end
end GinibreProducts.Ribbon.SignedPairing

namespace GinibreProducts.Ribbon.SignedPairing
noncomputable section

open FirstReturn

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
  have hprevious := hlast (p.symm a)
  change e (boundaryLastEmbedding ℓ (p.symm a)) =
    f (boundaryLastEmbedding m (p.symm a)) at hprevious
  calc
    e ⟨a, i⟩ = (q^[i.val + 1]) (e (boundaryLastEmbedding ℓ (p.symm a))) := by
      rw [← Function.Semiconj.iterate_right he, boundaryExpand_iterate_from_previous]
    _ = (q^[i.val + 1]) (f (boundaryLastEmbedding m (p.symm a))) :=
      congrArg (q^[i.val + 1]) hprevious
    _ = f ⟨a, j⟩ := by
      change (q^[j.val + 1]) (f (boundaryLastEmbedding m (p.symm a))) = _
      rw [← Function.Semiconj.iterate_right hf, boundaryExpand_iterate_from_previous]

end
end GinibreProducts.Ribbon.SignedPairing
