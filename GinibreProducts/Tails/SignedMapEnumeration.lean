import GinibreProducts.Tails.MapCount
import GinibreProducts.Tails.RelabelAction
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.BigOperators

/-! Counting connected marked signed maps by their labeled presentations. -/

set_option autoImplicit false

namespace GinibreProducts.Tails

open RelabelAction

variable {E s : ℕ}

/-- Isomorphism classes of a relabel-invariant family of marked signed
vertex presentations with `2E` half-edges. -/
abbrev SignedMapClasses
    (C : InvariantPredicate (Fin (2 * E)) s) :=
  Quotient (MulAction.orbitRel
    (Equiv.Perm (Fin (2 * E))) (RestrictedData C))

/-- Connectedness and an indexed mark make the relabeling action free. -/
theorem card_signedMapClasses_mul_factorial
    (C : InvariantPredicate (Fin (2 * E)) s)
    (hs : 0 < s)
    (hconnected : ∀ M, C.valid M → M.presentation.IsConnected) :
    Fintype.card (RestrictedData C) =
      (2 * E).factorial * Nat.card (SignedMapClasses C) := by
  classical
  let G := Equiv.Perm (Fin (2 * E))
  let X := RestrictedData C
  letI : IsCancelSMul G X := isCancelSMul_iff_eq_one_of_smul_eq.mpr fun p M h =>
    restricted_relabel_free C hconnected ⟨0, hs⟩ M p h
  letI : Fintype (SignedMapClasses C) := Fintype.ofFinite _
  have e : X ≃ SignedMapClasses C × G :=
    MulAction.selfEquivOrbitsQuotientProd (fun b => IsCancelSMul.stabilizer_eq_bot b)
  simpa [X, G, Fintype.card_prod, Nat.card_eq_fintype_card, Fintype.card_perm, mul_comm]
    using Fintype.card_congr e

private theorem card_labeled_presentations_le
    (C : InvariantPredicate (Fin (2 * E)) s)
    (R P : Finset (Equiv.Perm (Fin (2 * E))))
    (hR : ∀ M : RestrictedData C, M.1.presentation.rotation ∈ R)
    (hP : ∀ M : RestrictedData C, M.1.presentation.partner ∈ P) :
    Fintype.card (RestrictedData C) ≤ R.card * P.card * (4 ^ E * (4 * E) ^ s) := by
  classical
  let Code := R × P × (Fin (2 * E) → Bool) × (Fin s → Fin (2 * E) × Bool)
  let encode (M : RestrictedData C) : Code :=
    (⟨M.1.presentation.rotation, hR M⟩, ⟨M.1.presentation.partner, hP M⟩,
      M.1.presentation.twist, M.1.marks)
  have hencode : Function.Injective encode := by
    intro M L h
    apply Subtype.ext
    exact code_injective (congrArg (fun c : Code => (c.1.1, c.2.1.1, c.2.2)) h)
  have htwist : 2 ^ (2 * E) = 4 ^ E := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, pow_mul]
  have hmark : (2 * E) * 2 = 4 * E := by omega
  calc
    _ ≤ Fintype.card Code := Fintype.card_le_of_injective encode hencode
    _ = _ := by simp [Code, Fintype.card_prod, Fintype.card_coe, htwist, hmark, mul_assoc]

/-- Bound the number of connected marked signed maps using the cardinalities
of the sets of admissible vertex rotations and edge pairings. -/
theorem card_signedMapClasses_le
    (C : InvariantPredicate (Fin (2 * E)) s)
    (R P : Finset (Equiv.Perm (Fin (2 * E))))
    (hs : 0 < s) (hE : 0 < E) {V h : ℕ} (hEV : V + h = E)
    (hconnected : ∀ M, C.valid M → M.presentation.IsConnected)
    (hR : ∀ M : RestrictedData C, M.1.presentation.rotation ∈ R)
    (hP : ∀ M : RestrictedData C, M.1.presentation.partner ∈ P)
    (hrotation : R.card * V.factorial ≤ 4 ^ E * (2 * E).factorial)
    (hpairing : P.card * E.factorial ≤ (2 * E).factorial) :
    Nat.card (SignedMapClasses C) ≤
      (64 * 4 ^ s) ^ E * E ^ (h + s) := by
  have hdescriptions : (2 * E).factorial * Nat.card (SignedMapClasses C) ≤
      R.card * P.card * (4 ^ E * (4 * E) ^ s) := by
    rw [← card_signedMapClasses_mul_factorial C hs hconnected]
    exact card_labeled_presentations_le C R P hR hP
  have hbase := orbit_count_transfer
    (Nat.factorial_pos _) (Nat.factorial_pos _) (Nat.factorial_pos _)
    hrotation hpairing hdescriptions (factorial_map_count_bound hEV)
  have hpower : (4 ^ E) ^ 2 * 4 ^ E = 64 ^ E := by
    calc
      _ = (4 ^ E) ^ 3 := by ring
      _ = (4 ^ 3) ^ E := by rw [← pow_mul, ← pow_mul, Nat.mul_comm E 3]
      _ = _ := by norm_num
  have hfixed : 4 ^ s ≤ (4 ^ s) ^ E := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (pow_pos (by decide : 0 < (4 : ℕ)) s) hE
  calc
    _ ≤ (4 ^ E) ^ 2 * E ^ h * (4 ^ E * (4 * E) ^ s) := hbase
    _ = ((4 ^ E) ^ 2 * 4 ^ E) * ((4 * E) ^ s * E ^ h) := by ac_rfl
    _ = 64 ^ E * 4 ^ s * E ^ (h + s) := by rw [hpower, mul_pow, pow_add]; ring
    _ ≤ 64 ^ E * (4 ^ s) ^ E * E ^ (h + s) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hfixed)
    _ = _ := by rw [mul_pow]

end GinibreProducts.Tails
