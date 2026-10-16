import GinibreProducts.Ribbon.BoundaryGap

/-!
# Ordered positions before first arrival

An actual first-arrival arc never repeats a position before its retained
endpoint. This requires neither injectivity of the original map nor a
minimal-period assumption. The original iterate supplies the coordinates,
including the zero-length arc.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FirstReturn.ArrivalSegment

variable {α : Type*} (p : α → α) (A : Set α) (x y : α) (n : ℕ)
    (hy : y ∈ A) (hend : (p^[n]) x = y)
    (havoid : ∀ i : ℕ, i < n → (p^[i]) x ∉ A)

include hy hend havoid

theorem no_repeat {i j : ℕ} (hij : i < j) (hj : j ≤ n) :
    (p^[i]) x ≠ (p^[j]) x := by
  intro heq
  have hsmall : (p^[n - j + i]) x = y := by
    calc
      (p^[n - j + i]) x = (p^[n - j]) ((p^[i]) x) :=
        Function.iterate_add_apply p (n - j) i x
      _ = (p^[n - j]) ((p^[j]) x) := congrArg (p^[n - j]) heq
      _ = (p^[n - j + j]) x := (Function.iterate_add_apply p (n - j) j x).symm
      _ = (p^[n]) x := by rw [Nat.sub_add_cancel hj]
      _ = y := hend
  exact havoid (n - j + i) (by omega) (hsmall.symm ▸ hy)

theorem iterate_injective :
    Function.Injective (fun i : Fin (n + 1) => (p^[i.val]) x) := by
  intro i j heq
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact no_repeat p A x y n hy hend havoid hij (by omega) heq
  · exact no_repeat p A x y n hy hend havoid hji (by omega) heq.symm

/-- All positions, including the final retained occurrence, in their literal order. -/
def embedding : Fin (n + 1) ↪ α :=
  ⟨fun i => (p^[i.val]) x, iterate_injective p A x y n hy hend havoid⟩

@[simp] theorem embedding_val (i : Fin (n + 1)) :
    embedding p A x y n hy hend havoid i = (p^[i.val]) x := rfl

@[simp] theorem embedding_last :
    embedding p A x y n hy hend havoid ⟨n, by omega⟩ = y := hend

theorem embedding_succ (i : Fin n) :
    embedding p A x y n hy hend havoid ⟨i.val + 1, by omega⟩ =
      p (embedding p A x y n hy hend havoid ⟨i.val, by omega⟩) :=
  Function.iterate_succ_apply' p i.val x

/-- Exactly the original omitted positions preceding the first retained hit. -/
def internalEmbedding : Fin n ↪ {z : α // z ∉ A} where
  toFun i := ⟨(p^[i.val]) x, havoid i.val i.isLt⟩
  inj' i j heq := by
    have hval := congrArg Subtype.val heq
    have h := iterate_injective p A x y n hy hend havoid
      (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hval
    exact Fin.ext (congrArg (fun k : Fin (n + 1) => k.val) h)

@[simp] theorem internalEmbedding_val (i : Fin n) :
    (internalEmbedding p A x y n hy hend havoid i).val = (p^[i.val]) x := rfl

theorem internal_ne_endpoint (i : Fin n) :
    (internalEmbedding p A x y n hy hend havoid i).val ≠ y := by
  intro heq
  change (p^[i.val]) x = y at heq
  exact havoid i.val i.isLt (heq.symm ▸ hy)

end GinibreProducts.Ribbon.FirstReturn.ArrivalSegment

namespace GinibreProducts.Ribbon.FirstReturn

variable {α : Type*}

/-- First arrival carries a finite, repetition-free ordered arc. -/
theorem Arrival.exists_ordered_segment {p : α → α} {A : Set α} {x y : α}
    (h : Arrival p A x y) :
    ∃ n : ℕ, (p^[n]) x = y ∧
      (∀ i : ℕ, i < n → (p^[i]) x ∉ A) ∧
      Function.Injective (fun i : Fin (n + 1) => (p^[i.val]) x) := by
  obtain ⟨n, hend, havoid⟩ := h.length_certificate
  exact ⟨n, hend, havoid,
    ArrivalSegment.iterate_injective p A x y n h.end_mem hend havoid⟩

end GinibreProducts.Ribbon.FirstReturn
