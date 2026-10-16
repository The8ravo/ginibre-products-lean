import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic

/-!
# Counting assignments by indicator sums

For a finite domain, summing the indicator of a decidable predicate counts
the elements satisfying it. The real-valued version is the natural-number
cardinality cast to the reals.
-/

set_option autoImplicit false

open scoped BigOperators

namespace GinibreProducts.Pairings

theorem sum_indicator_nat_eq_card (X : Type*) [Fintype X]
    (p : X → Prop) [DecidablePred p] :
    (∑ x : X, if p x then (1 : ℕ) else 0) = Fintype.card {x : X // p x} := by
  rw [Fintype.card_subtype, Finset.card_filter]

theorem sum_indicator_real_eq_natCast (X : Type*) [Fintype X]
    (p : X → Prop) [DecidablePred p] :
    (∑ x : X, if p x then (1 : ℝ) else 0) =
      ((∑ x : X, if p x then (1 : ℕ) else 0 : ℕ) : ℝ) := by
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem sum_indicator_real_eq_card (X : Type*) [Fintype X]
    (p : X → Prop) [DecidablePred p] :
    (∑ x : X, if p x then (1 : ℝ) else 0) =
      (Fintype.card {x : X // p x} : ℝ) := by
  rw [sum_indicator_real_eq_natCast, sum_indicator_nat_eq_card]

end GinibreProducts.Pairings

