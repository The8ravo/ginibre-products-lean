import GinibreProducts.Tails.RelabelAction
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting labeled marked vertex presentations

The finite code consists of a vertex permutation, an edge-pairing
permutation, one Boolean twist per dart, and `s` marked oriented flags.
Restrictions on rotations and pairings enter only through containing
finsets; no formula for their cardinalities is presumed here.
-/

set_option autoImplicit false

namespace GinibreProducts.Tails.LabeledDescriptionBound

open RelabelAction

variable {n s : ℕ}

abbrev Permutations (n : ℕ) := Equiv.Perm (Fin n)

/-- A code in which the first two coordinates belong to specified finite
collections of permutations. -/
def boundedCode (C : InvariantPredicate (Fin n) s)
    (R P : Finset (Permutations n))
    (hR : ∀ M : RestrictedData C, M.1.presentation.rotation ∈ R)
    (hP : ∀ M : RestrictedData C, M.1.presentation.partner ∈ P)
    (M : RestrictedData C) :
    {r : Permutations n // r ∈ R} × {p : Permutations n // p ∈ P} ×
      (Fin n → Bool) × (Fin s → Fin n × Bool) :=
  (⟨M.1.presentation.rotation, hR M⟩,
    ⟨M.1.presentation.partner, hP M⟩,
    M.1.presentation.twist, M.1.marks)

theorem boundedCode_injective (C : InvariantPredicate (Fin n) s)
    (R P : Finset (Permutations n))
    (hR : ∀ M : RestrictedData C, M.1.presentation.rotation ∈ R)
    (hP : ∀ M : RestrictedData C, M.1.presentation.partner ∈ P) :
    Function.Injective (boundedCode C R P hR hP) := by
  intro M L h
  apply Subtype.ext
  apply code_injective
  apply Prod.ext
  · exact congrArg (fun x => x.1.1) h
  · apply Prod.ext
    · exact congrArg (fun x => x.2.1.1) h
    · apply Prod.ext
      · exact congrArg (fun x => x.2.2.1) h
      · exact congrArg (fun x => x.2.2.2) h

/-- Number of bounded codes. The `2 ^ n` records all possible symmetric
edge-twist assignments only as an upper bound; pairing symmetry can reduce
the actual number. -/
theorem card_boundedCode_type (R P : Finset (Permutations n)) :
    Fintype.card
      ({r : Permutations n // r ∈ R} × {p : Permutations n // p ∈ P} ×
        (Fin n → Bool) × (Fin s → Fin n × Bool)) =
      R.card * P.card * 2 ^ n * (2 * n) ^ s := by
  classical
  simp [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
    mul_comm, mul_left_comm, mul_assoc]

/-- Every class of admissible labeled presentations injects into the finite
array of rotation, pairing, twist, and mark choices. -/
theorem card_restrictedData_le (C : InvariantPredicate (Fin n) s)
    (R P : Finset (Permutations n))
    (hR : ∀ M : RestrictedData C, M.1.presentation.rotation ∈ R)
    (hP : ∀ M : RestrictedData C, M.1.presentation.partner ∈ P) :
    Fintype.card (RestrictedData C) ≤
      R.card * P.card * 2 ^ n * (2 * n) ^ s := by
  classical
  calc
    Fintype.card (RestrictedData C) ≤
        Fintype.card
          ({r : Permutations n // r ∈ R} × {p : Permutations n // p ∈ P} ×
            (Fin n → Bool) × (Fin s → Fin n × Bool)) :=
      Fintype.card_le_of_injective _ (boundedCode_injective C R P hR hP)
    _ = R.card * P.card * 2 ^ n * (2 * n) ^ s :=
      card_boundedCode_type R P

end GinibreProducts.Tails.LabeledDescriptionBound
