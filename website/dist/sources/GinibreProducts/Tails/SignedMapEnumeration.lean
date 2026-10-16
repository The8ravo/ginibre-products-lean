import GinibreProducts.Tails.MapCountFinalArithmetic
import GinibreProducts.Tails.FreeOrbit
import GinibreProducts.Tails.LabeledDescriptionBound

/-!
# Counting marked signed maps through actual labeled presentations

The objects here are vertex-rotation, edge-pairing, and strip-twist data with
an oriented flag marked on each indexed face. The quotient is by genuine dart
relabeling. A connected presentation with at least one mark has a free label
action, so its orbit count has the full factorial denominator. The remaining
rotation and pairing cardinal estimates are passed as explicit proved inputs.
-/

set_option autoImplicit false

namespace GinibreProducts.Tails

open RelabelAction LabeledDescriptionBound

variable {E s : ℕ}

/-- Isomorphism classes of a relabel-invariant family of marked signed
vertex presentations with `2E` half-edges. -/
abbrev SignedMapClasses
    (C : InvariantPredicate (Fin (2 * E)) s) :=
  Quotient (MulAction.orbitRel
    (Equiv.Perm (Fin (2 * E))) (RestrictedData C))

/-- Connectedness and one indexed oriented mark remove every nontrivial
automorphism of a labeled presentation. -/
theorem card_signedMapClasses_mul_factorial
    (C : InvariantPredicate (Fin (2 * E)) s)
    (hs : 0 < s)
    (hconnected : ∀ M, C.valid M → M.presentation.IsConnected) :
    Fintype.card (RestrictedData C) =
      (2 * E).factorial * Nat.card (SignedMapClasses C) := by
  classical
  have hfree : ∀ (p : Equiv.Perm (Fin (2 * E)))
      (M : RestrictedData C), p • M = M → p = 1 := by
    intro p M h
    exact restricted_relabel_free C hconnected ⟨0, hs⟩ M p h
  have hcard := card_eq_card_group_mul_card_orbits
    (Equiv.Perm (Fin (2 * E))) (RestrictedData C) hfree
  simpa only [Fintype.card_perm, Fintype.card_fin] using hcard

/-- The manuscript's `C_s^E E^(h+s)` map bound for a concrete family of
connected, marked signed presentations. The rotation and pairing hypotheses
are finite cardinal statements about the chosen containing sets; they can be
verified independently without changing the orbit-count proof. -/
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
  classical
  have htwist : 2 ^ (2 * E) = 4 ^ E := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, pow_mul]
  have hmark : 2 * (2 * E) = 4 * E := by omega
  have hdescriptions : (2 * E).factorial * Nat.card (SignedMapClasses C) ≤
      R.card * P.card * (4 ^ E * (4 * E) ^ s) := by
    rw [← card_signedMapClasses_mul_factorial C hs hconnected]
    simpa only [htwist, hmark, mul_assoc] using
      card_restrictedData_le C R P hR hP
  exact map_count_C_pow hE hEV hrotation hpairing hdescriptions

end GinibreProducts.Tails
