import GinibreProducts.Ribbon.FaceCircuits
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card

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

/-- Position `i` is the original occurrence reached after `i` actual steps. -/
def toOccurrence (i : ZMod (Fintype.card α)) : α := (p ^ i.val) root

include hcycle in
theorem toOccurrence_injective : Function.Injective (toOccurrence p root) := by
  classical
  haveI : Nonempty α := ⟨root⟩
  haveI : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  intro i j hij
  apply ZMod.val_injective (Fintype.card α)
  have hh := ((isCycleOn p hcycle).pow_apply_eq_pow_apply (Finset.mem_univ root)).mp hij
  change i.val % (Finset.univ : Finset α).card =
    j.val % (Finset.univ : Finset α).card at hh
  simpa only [Finset.card_univ, Nat.mod_eq_of_lt i.val_lt,
    Nat.mod_eq_of_lt j.val_lt] using hh

include hcycle in
theorem toOccurrence_surjective : Function.Surjective (toOccurrence p root) := by
  classical
  intro x
  obtain ⟨n, hn, hnx⟩ := (isCycleOn p hcycle).exists_pow_eq
    (Finset.mem_univ root) (Finset.mem_univ x)
  have hlt : n < Fintype.card α := by simpa only [Finset.card_univ] using hn
  refine ⟨(n : ZMod (Fintype.card α)), ?_⟩
  change (p ^ ((n : ZMod (Fintype.card α))).val) root = x
  rw [ZMod.val_natCast_of_lt hlt]
  exact hnx

/-- Every original occurrence appears exactly once, even when matrix
colors or supporting vertices repeat around the boundary. -/
def equiv : ZMod (Fintype.card α) ≃ α :=
  Equiv.ofBijective (toOccurrence p root)
    ⟨toOccurrence_injective p root hcycle, toOccurrence_surjective p root hcycle⟩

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
  have hi := i.val_lt
  by_cases hlast : i.val + 1 = Fintype.card α
  · have hz : i + 1 = (0 : ZMod (Fintype.card α)) := by
      rw [← ZMod.natCast_zmod_val i, ← Nat.cast_one, ← Nat.cast_add, hlast,
        ZMod.natCast_self]
    rw [hz, equiv_zero, equiv_apply]
    have hcard := (isCycleOn p hcycle).pow_card_apply (Finset.mem_univ root)
    rw [Finset.card_univ] at hcard
    have hpow : p ((p ^ i.val) root) = (p ^ (i.val + 1)) root := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [hpow, hlast, hcard]
  · have hlt : i.val + 1 < Fintype.card α := by omega
    have hv : (i + 1).val = i.val + 1 := by
      rw [← ZMod.natCast_zmod_val i, ← Nat.cast_one, ← Nat.cast_add,
        ZMod.val_natCast_of_lt hlt, ZMod.val_natCast_of_lt hi]
    rw [equiv_apply, equiv_apply, hv, pow_succ', Equiv.Perm.mul_apply]

end BoundaryEnumeration

namespace FaceOrientation

variable {α : Type*} [Fintype α] {M : FlagMap α} (O : FaceOrientation M)

local instance : Fintype O.StartFlag := Fintype.ofFinite _

/-- Starting from an actual marked occurrence, a one-face ribbon is
enumerated by its original prescribed oriented steps. -/
def oneFaceEnumeration (e : M.Face ≃ PUnit) (root : O.StartFlag) :
    ZMod (Fintype.card O.StartFlag) ≃ O.StartFlag :=
  BoundaryEnumeration.equiv O.boundaryStep root (fun f g =>
    (O.face_iff_boundaryStep_sameCycle f g).mp
      (Quotient.exact (e.injective (Subsingleton.elim _ _))))

@[simp] theorem oneFaceEnumeration_zero (e : M.Face ≃ PUnit) (root : O.StartFlag) :
    O.oneFaceEnumeration e root 0 = root :=
  BoundaryEnumeration.equiv_zero _ _ _

theorem oneFaceEnumeration_add_one (e : M.Face ≃ PUnit) (root : O.StartFlag)
    (i : ZMod (Fintype.card O.StartFlag)) :
    O.oneFaceEnumeration e root (i + 1) = O.boundaryStep (O.oneFaceEnumeration e root i) :=
  BoundaryEnumeration.equiv_add_one _ _ _ i

end FaceOrientation
end
end GinibreProducts.Ribbon
