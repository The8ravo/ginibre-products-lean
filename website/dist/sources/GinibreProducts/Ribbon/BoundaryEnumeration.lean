import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Enumerating the actual occurrences of a finite boundary circuit

The enumeration is given by powers of the supplied successor, starting
at the supplied occurrence.  Its inverse is proved from transitivity;
neither a list of the circuit nor an inverse enumeration is assumed.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

noncomputable section

namespace BoundaryEnumeration

variable {α : Type*} [Fintype α] (p : Equiv.Perm α) (root : α)
    (hcycle : ∀ x y : α, p.SameCycle x y)

include hcycle in
theorem isCycleOn : p.IsCycleOn (Finset.univ : Finset α) := by
  classical
  refine ⟨?_, ?_⟩
  · simpa only [Finset.coe_univ] using p.bijective.bijOn_univ
  · intro x _ y _
    exact hcycle x y

/-- Every original occurrence appears exactly once, even when matrix
colors or supporting vertices repeat around the boundary. -/
def equiv : ZMod (Fintype.card α) ≃ α := by
  classical
  haveI : Nonempty α := ⟨root⟩
  haveI : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  refine Equiv.ofBijective (fun i => (p ^ i.val) root)
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨?_, ZMod.card _⟩)
  intro x
  obtain ⟨n, hn, hnx⟩ := (isCycleOn p hcycle).exists_pow_eq
    (Finset.mem_univ root) (Finset.mem_univ x)
  have hlt : n < Fintype.card α := by simpa only [Finset.card_univ] using hn
  refine ⟨(n : ZMod (Fintype.card α)), ?_⟩
  simpa only [ZMod.val_natCast_of_lt hlt] using hnx

@[simp] theorem equiv_apply (i : ZMod (Fintype.card α)) :
    equiv p root hcycle i = (p ^ i.val) root := rfl

@[simp] theorem equiv_zero : equiv p root hcycle 0 = root := by
  rw [equiv_apply, ZMod.val_zero, pow_zero]
  rfl

/-- This enumeration conjugates the actual circuit successor to the
literal cyclic successor on its slots. -/
theorem equiv_add_one (i : ZMod (Fintype.card α)) :
    equiv p root hcycle (i + 1) = p (equiv p root hcycle i) := by
  classical
  haveI : Nonempty α := ⟨root⟩
  haveI : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  have hadd : (i + 1).val = (i.val + 1) % Fintype.card α := by
    rw [← ZMod.val_natCast (Fintype.card α) (i.val + 1), Nat.cast_add,
      Nat.cast_one, ZMod.natCast_zmod_val]
  rw [equiv_apply, equiv_apply, ← Equiv.Perm.mul_apply, ← pow_succ']
  exact ((isCycleOn p hcycle).pow_apply_eq_pow_apply (Finset.mem_univ root)).2
    (by simpa only [Finset.card_univ, hadd] using
      Nat.mod_modEq (i.val + 1) (Fintype.card α))

end BoundaryEnumeration

end
end GinibreProducts.Ribbon
