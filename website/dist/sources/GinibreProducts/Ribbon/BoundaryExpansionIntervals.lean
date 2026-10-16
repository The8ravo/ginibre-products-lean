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

theorem boundaryExpand_returnTime_last [Finite α] (a : α) :
    FirstReturn.returnTime (boundaryExpandNext ℓ next) (boundaryRetainedSet ℓ)
      (boundaryRetainedEquiv ℓ (next.symm a)) = ℓ a + 1 :=
  (FirstReturn.returnTime_spec (boundaryExpandNext ℓ next) (boundaryRetainedSet ℓ)
    (boundaryRetainedEquiv ℓ (next.symm a))).unique
      (boundaryExpand_firstReturn_previous ℓ next a)

end
end GinibreProducts.Ribbon.SignedPairing
