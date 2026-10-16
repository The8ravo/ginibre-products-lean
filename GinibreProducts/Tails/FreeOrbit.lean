import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Counting free finite group actions

This module gives a denominator-free version of the orbit count used when
passing from labeled ribbon maps to unlabeled rooted maps. The freeness
assumption is stated directly in terms of fixed points.
-/

set_option autoImplicit false

namespace GinibreProducts.Tails

/-- A finite free action has exactly `|X| / |G|` orbits, stated without
division in `ℕ`. The action may have no points. -/
theorem card_eq_card_group_mul_card_orbits
    (G X : Type*) [Group G] [MulAction G X]
    [Fintype G] [Fintype X]
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    Fintype.card X = Fintype.card G *
      Nat.card (Quotient (MulAction.orbitRel G X)) := by
  classical
  letI : IsCancelSMul G X :=
    isCancelSMul_iff_eq_one_of_smul_eq.mpr hfree
  letI : Fintype (Quotient (MulAction.orbitRel G X)) := Fintype.ofFinite _
  have hstab (x : X) : Fintype.card (MulAction.stabilizer G x) = 1 := by
    calc
      Fintype.card (MulAction.stabilizer G x) =
          Nat.card (MulAction.stabilizer G x) := Fintype.card_eq_nat_card
      _ = 1 := by simp [IsCancelSMul.stabilizer_eq_bot, Subgroup.card_bot]
  have h := MulAction.card_eq_sum_card_group_div_card_stabilizer G X
  simpa [hstab, Nat.card_eq_fintype_card, Finset.sum_const,
    mul_comm] using h

/-- The subgroup-stabilizer form allows freeness to be supplied in the
form naturally obtained from a rooted-map rigidity theorem. -/
theorem card_eq_card_group_mul_card_orbits_of_stabilizers
    (G X : Type*) [Group G] [MulAction G X]
    [Fintype G] [Fintype X]
    (hstab : ∀ x : X, MulAction.stabilizer G x = ⊥) :
    Fintype.card X = Fintype.card G *
      Nat.card (Quotient (MulAction.orbitRel G X)) := by
  apply card_eq_card_group_mul_card_orbits G X
  intro g x hg
  have hs : g ∈ MulAction.stabilizer G x := MulAction.mem_stabilizer_iff.mpr hg
  rw [hstab x] at hs
  exact (Subgroup.mem_bot).mp hs

end GinibreProducts.Tails
