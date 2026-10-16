import Mathlib.Logic.Relation
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.Card

/-! Generated flag orbits and rigidity of automorphisms.

A flag map supplies three permutations, but orbit arguments need only an indexed
family of permutations. The results here therefore apply without any finiteness
or involution hypotheses. In particular, an automorphism of a connected flag
system is determined by the image of one flag.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

/-- A family of permutations that generate the flag connectivity relation. -/
structure PermutationSystem (Index : Type*) (Flag : Type*) where
  generator : Index → Equiv.Perm Flag

namespace PermutationSystem

variable {Index Flag Other : Type*}

/-- One generator step. -/
def Step (S : PermutationSystem Index Flag) (x y : Flag) : Prop :=
  ∃ i, S.generator i x = y

/-- Flags in the same generated orbit. -/
def Connected (S : PermutationSystem Index Flag) : Flag → Flag → Prop :=
  Relation.EqvGen S.Step

/-- The connected-component equivalence relation. -/
def orbitSetoid (S : PermutationSystem Index Flag) : Setoid Flag :=
  Relation.EqvGen.setoid S.Step

/-- Every pair of flags belongs to one generated orbit. -/
def IsConnected (S : PermutationSystem Index Flag) : Prop :=
  ∀ x y, S.Connected x y

variable (S : PermutationSystem Index Flag)

@[refl] theorem connected_refl (x : Flag) : S.Connected x x :=
  Relation.EqvGen.refl x

theorem connected_symm {x y : Flag} (h : S.Connected x y) : S.Connected y x :=
  Relation.EqvGen.symm x y h

theorem connected_trans {x y z : Flag} (hxy : S.Connected x y)
    (hyz : S.Connected y z) : S.Connected x z :=
  Relation.EqvGen.trans x y z hxy hyz

theorem connected_generator (i : Index) (x : Flag) :
    S.Connected x (S.generator i x) :=
  Relation.EqvGen.rel x _ ⟨i, rfl⟩

/-- A function commuting with generators preserves generated components. -/
theorem connected_map (T : PermutationSystem Index Other) (f : Flag → Other)
    (hf : ∀ i x, f (S.generator i x) = T.generator i (f x))
    {x y : Flag} (h : S.Connected x y) : T.Connected (f x) (f y) := by
  induction h with
  | rel x y h =>
      rcases h with ⟨i, rfl⟩
      exact Relation.EqvGen.rel _ _ ⟨i, (hf i x).symm⟩
  | refl x => exact T.connected_refl (f x)
  | symm x y _ ih => exact T.connected_symm ih
  | trans x y z _ _ hxy hyz => exact T.connected_trans hxy hyz

/-- Agreement of two commuting functions propagates along a generated orbit. -/
theorem agreement_iff_of_connected (T : PermutationSystem Index Other)
    (f g : Flag → Other)
    (hf : ∀ i x, f (S.generator i x) = T.generator i (f x))
    (hg : ∀ i x, g (S.generator i x) = T.generator i (g x))
    {x y : Flag} (h : S.Connected x y) : f x = g x ↔ f y = g y := by
  induction h with
  | rel x y h =>
      rcases h with ⟨i, rfl⟩
      rw [hf, hg]
      exact (T.generator i).injective.eq_iff.symm
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ hxy hyz => exact hxy.trans hyz

/-- On a connected system, commuting functions are determined by one value. -/
theorem hom_ext (hS : S.IsConnected) (T : PermutationSystem Index Other)
    (f g : Flag → Other)
    (hf : ∀ i x, f (S.generator i x) = T.generator i (f x))
    (hg : ∀ i x, g (S.generator i x) = T.generator i (g x))
    (x : Flag) (hx : f x = g x) : f = g := by
  funext y
  exact (S.agreement_iff_of_connected T f g hf hg (hS x y)).mp hx

/-- A generator-preserving permutation of the flags. -/
def Automorphism :=
  {e : Equiv.Perm Flag // ∀ i x, e (S.generator i x) = S.generator i (e x)}

/-- Evaluation at any flag is injective for connected systems. -/
theorem automorphism_eval_injective (hS : S.IsConnected) (x : Flag) :
    Function.Injective (fun e : S.Automorphism => e.val x) := by
  intro e f h
  apply Subtype.ext
  apply Equiv.ext
  intro y
  exact (S.agreement_iff_of_connected S e.val f.val e.property f.property
    (hS x y)).mp h

/-- An automorphism fixing one flag of a connected system fixes every flag. -/
theorem automorphism_eq_refl_of_fixed (hS : S.IsConnected)
    (e : Equiv.Perm Flag)
    (he : ∀ i x, e (S.generator i x) = S.generator i (e x))
    (x : Flag) (hx : e x = x) : e = Equiv.refl Flag := by
  apply Equiv.ext
  intro y
  exact (S.agreement_iff_of_connected S e id he (fun _ _ => rfl)
    (hS x y)).mp hx

/-- The number of automorphisms is at most the number of flags. -/
theorem card_automorphism_le [Fintype Flag] [Fintype S.Automorphism]
    (hS : S.IsConnected) (x : Flag) :
    Fintype.card S.Automorphism ≤ Fintype.card Flag :=
  Fintype.card_le_of_injective _ (S.automorphism_eval_injective hS x)

end PermutationSystem

end GinibreProducts.Ribbon
