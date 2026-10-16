import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases

/-!
# Cyclic coordinates on a three-element set

A permutation of three elements with no fixed point and no orbit of length
two admits coordinates in which it is exactly `finRotate 3`.  The statement
is independent of graph representations and may therefore be applied to
the half-edges incident to any trivalent vertex.
-/

namespace GinibreProducts.Decorations

variable {α : Type*} [Fintype α]

/-- An explicitly based cyclic coordinate system for a permutation on three
elements.  The coordinate `0` can be prescribed in advance. -/
theorem exists_based_threeCycleEquiv
    (hcard : Fintype.card α = 3) (next : Equiv.Perm α)
    (hfix : ∀ a, next a ≠ a) (htwo : ∀ a, next (next a) ≠ a) (a : α) :
    ∃ e : Fin 3 ≃ α, e 0 = a ∧ ∀ i, e (finRotate 3 i) = next (e i) := by
  classical
  let f : Fin 3 → α := fun i =>
    if i = 0 then a else if i = 1 then next a else next (next a)
  have h01 : a ≠ next a := (hfix a).symm
  have h02 : a ≠ next (next a) := (htwo a).symm
  have h12 : next a ≠ next (next a) := (hfix (next a)).symm
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2
      ⟨hinj, by simpa only [Fintype.card_fin] using hcard.symm⟩
  have hcycle : next (next (next a)) = a := by
    obtain ⟨i, hi⟩ := hbij.surjective (next (next (next a)))
    fin_cases i
    · simpa [f] using hi.symm
    · exact False.elim (htwo a (next.injective (by simpa [f] using hi.symm)))
    · exact False.elim (hfix (next (next a)) (by simpa [f] using hi.symm))
  refine ⟨Equiv.ofBijective f hbij, ?_, ?_⟩
  · rfl
  · intro i
    change f (finRotate 3 i) = next (f i)
    fin_cases i
    · rfl
    · rfl
    · change a = next (next (next a))
      exact hcycle.symm

/-- Any fixed-point-free permutation without a two-cycle on a three-element
type is conjugate to the standard cyclic rotation. -/
theorem exists_threeCycleEquiv
    (hcard : Fintype.card α = 3) (next : Equiv.Perm α)
    (hfix : ∀ a, next a ≠ a) (htwo : ∀ a, next (next a) ≠ a) :
    ∃ e : Fin 3 ≃ α, ∀ i, e (finRotate 3 i) = next (e i) := by
  have hpos : 0 < Fintype.card α := by rw [hcard]; decide
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp hpos
  obtain ⟨e, _, he⟩ := exists_based_threeCycleEquiv hcard next hfix htwo a
  exact ⟨e, he⟩

/-- The same cyclic coordinates, oriented as a map from the underlying type
to `Fin 3`, for reindexing finite sums and products. -/
theorem exists_threeCycleCoordinates
    (hcard : Fintype.card α = 3) (next : Equiv.Perm α)
    (hfix : ∀ a, next a ≠ a) (htwo : ∀ a, next (next a) ≠ a) :
    ∃ e : α ≃ Fin 3, ∀ a, e (next a) = finRotate 3 (e a) := by
  obtain ⟨e, he⟩ := exists_threeCycleEquiv hcard next hfix htwo
  refine ⟨e.symm, fun a => ?_⟩
  apply e.injective
  simpa only [Equiv.apply_symm_apply] using (he (e.symm a)).symm

end GinibreProducts.Decorations
