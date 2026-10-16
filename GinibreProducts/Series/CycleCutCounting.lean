import GinibreProducts.Series.CycleLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Marked-cut counting

These finite identities explain the denominators in the cycle formulas once
the geometric reconstruction supplies the sets of cuts.  The argument counts
cuts attached to an already marked and oriented face; it never quotients
periodic block sequences by a cyclic group.
-/

namespace GinibreProducts

noncomputable section

/-- If each object has exactly `d u>0` marked cuts, dividing each cut's
weight by `d u` recovers the uncut weighted sum. -/
theorem sum_markedCuts_div_card
    {U : Type*} [Fintype U]
    (Cuts : U → Type*) [∀ u, Fintype (Cuts u)]
    (d : U → ℕ) (hd : ∀ u, 0 < d u)
    (hcard : ∀ u, Fintype.card (Cuts u) = d u)
    (w : U → ℚ) :
    (∑ u : U, ∑ _c : Cuts u, w u / (d u : ℚ)) =
      ∑ u : U, w u := by
  apply Finset.sum_congr rfl
  intro u hu
  have hdq : (d u : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hd u)
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [show (Finset.univ : Finset (Cuts u)).card = d u from hcard u]
  field_simp [hdq]

/-- A Möbius cycle with `r` lower turns has `2r` cut corners.  The
geometric proof that its actual cut fiber has this cardinality is kept as the
explicit hypothesis `hcard`. -/
theorem sum_oneFaceCuts
    {U : Type*} [Fintype U]
    (Cuts : U → Type*) [∀ u, Fintype (Cuts u)]
    (r : U → ℕ) (hr : ∀ u, 0 < r u)
    (hcard : ∀ u, Fintype.card (Cuts u) = 2 * r u)
    (w : U → ℚ) :
    (∑ u : U, ∑ _c : Cuts u, w u / (2 * (r u : ℚ))) =
      ∑ u : U, w u := by
  have h := sum_markedCuts_div_card Cuts (fun u => 2 * r u)
    (fun u => by have h := hr u; positivity) hcard w
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

/-- For an annular cycle, marking a cut on the first face gives `r`
choices. -/
theorem sum_twoFaceCuts
    {U : Type*} [Fintype U]
    (Cuts : U → Type*) [∀ u, Fintype (Cuts u)]
    (r : U → ℕ) (hr : ∀ u, 0 < r u)
    (hcard : ∀ u, Fintype.card (Cuts u) = r u)
    (w : U → ℚ) :
    (∑ u : U, ∑ _c : Cuts u, w u / (r u : ℚ)) =
      ∑ u : U, w u :=
  sum_markedCuts_div_card Cuts r hr hcard w

/-- Summing an equal weight over a Boolean index gives a factor of two.
Applying this identity to original real Wick gluings additionally requires
a bijection identifying their orientation classes with this Boolean index;
that geometric identification is not proved by this algebraic identity. -/
theorem two_real_orientation_classes (w : ℚ) :
    (∑ _b : Bool, w) = 2 * w := by
  simp

end
end GinibreProducts
