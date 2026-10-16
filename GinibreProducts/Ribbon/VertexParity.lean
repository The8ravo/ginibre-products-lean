import GinibreProducts.Ribbon.Flags
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Nat.Init
import Mathlib.Data.Fintype.EquivFin

/-!
# The two directions around a vertex

The union of two free matchings has a two-coloring.  We prove this for
finite types by splitting each orbit of the two involutions into the two
cycles of their product.  No surface orientation is needed.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

namespace TwoFreeInvolutions

variable {α : Type*} (p q : Equiv.Perm α)
variable (hp : Function.Involutive p) (hq : Function.Involutive q)

include hp hq

private theorem rotation_reflection_rotation (x : α) :
    (p * q) (p ((p * q) x)) = p x := by
  change p (q (p (p (q x)))) = p x
  rw [hp (q x), hq x]

/-- An alternating word of odd length cannot fix a point. -/
theorem reflection_pow_ne (fp : ∀ x, p x ≠ x) (fq : ∀ x, q x ≠ x)
    (n : ℕ) (x : α) : p (((p * q) ^ n) x) ≠ x := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => simpa using fp x
  | one =>
      change p (p (q x)) ≠ x
      rw [hp (q x)]
      exact fq x
  | more n ih _ =>
      intro h
      apply ih ((p * q) x)
      have he : (p * q) ^ (n + 2) = (p * q) * ((p * q) ^ n * (p * q)) := by
        rw [pow_succ', pow_succ]
      have hh := congrArg (p * q) h
      rw [he] at hh
      change (p * q) (p ((p * q) (((p * q) ^ n) ((p * q) x)))) =
        (p * q) x at hh
      rw [rotation_reflection_rotation p q hp hq] at hh
      exact hh

/-- The two possible directions at a point lie in different rotation cycles. -/
theorem not_sameCycle_reflection [Finite α]
    (fp : ∀ x, p x ≠ x) (fq : ∀ x, q x ≠ x) (x : α) :
    ¬(p * q).SameCycle x (p x) := by
  intro h
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  apply reflection_pow_ne p q hp hq fp fq n x
  rw [hn, hp x]

/-- Two free involutions on a finite type admit a common two-coloring. -/
theorem exists_coloring [Finite α]
    (fp : ∀ x, p x ≠ x) (fq : ∀ x, q x ≠ x) :
    ∃ side : α → Bool, (∀ x, side (p x) = !side x) ∧
      (∀ x, side (q x) = !side x) := by
  classical
  let C := Quotient (Equiv.Perm.SameCycle.setoid (p * q))
  letI : Fintype C := Fintype.ofFinite C
  let g : α → Fin (Fintype.card C) :=
    fun x => Fintype.equivFin C (Quotient.mk _ x)
  have hg (x y : α) : g x = g y ↔ (p * q).SameCycle x y := by
    change Fintype.equivFin C (Quotient.mk _ x) =
      Fintype.equivFin C (Quotient.mk _ y) ↔ _
    rw [(Fintype.equivFin C).injective.eq_iff]
    constructor
    · intro h
      exact Quotient.exact h
    · intro h
      exact Quotient.sound (s := Equiv.Perm.SameCycle.setoid (p * q)) h
  have hne (x : α) : g x ≠ g (p x) := by
    intro h
    exact not_sameCycle_reflection p q hp hq fp fq x ((hg x (p x)).mp h)
  have hqp (x : α) : g (q x) = g (p x) := by
    apply (hg _ _).mpr
    apply Equiv.Perm.sameCycle_apply_left.mp
    have he : (p * q) (q x) = p x := by
      change p (q (q x)) = p x
      rw [hq x]
    simpa only [he] using (Equiv.Perm.SameCycle.refl (p * q) (p x))
  have hpq (x : α) : g (p (q x)) = g x := by
    apply (hg _ _).mpr
    change (p * q).SameCycle ((p * q) x) x
    exact Equiv.Perm.SameCycle.rfl.apply_left
  have hflip (x : α) : decide (g (p x) < g x) = !decide (g x < g (p x)) := by
    rw [← decide_not]
    apply decide_eq_decide.mpr
    constructor
    · exact fun h => not_lt_of_ge h.le
    · intro h
      exact lt_of_le_of_ne (le_of_not_gt h) (hne x).symm
  refine ⟨fun x => decide (g x < g (p x)), ?_, ?_⟩
  · intro x
    dsimp only
    rw [hp x]
    exact hflip x
  · intro x
    dsimp only
    rw [hqp x, hpq x]
    exact hflip x
end TwoFreeInvolutions

namespace FlagMap

variable {α : Type*} (M : FlagMap α)

/-- A local direction can be chosen consistently around every vertex. -/
theorem exists_vertexParity [Finite α] :
    ∃ side : α → Bool, (∀ f, side (M.r1 f) = !side f) ∧
      (∀ f, side (M.r2 f) = !side f) :=
  TwoFreeInvolutions.exists_coloring M.r1 M.r2 M.involutive1 M.involutive2
    M.free1 M.free2

end FlagMap

end GinibreProducts.Ribbon

