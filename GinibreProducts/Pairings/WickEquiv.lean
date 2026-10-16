import GinibreProducts.Pairings.Basic
import GinibreProducts.Probability.WickMatching

/-!
# The matching enumeration and the Gaussian Wick matching type

The finite regression tests enumerate involutive permutations.  The Gaussian
Wick expansion uses a structure containing a partner map and its laws.  This
module identifies these two representations without changing any partner.
-/

set_option autoImplicit false

namespace GinibreProducts.Pairings

/-- Regard an enumerated pairing permutation as a Wick matching. -/
def toWickMatching {n : ℕ} (M : GinibreProducts.PerfectMatching n) :
    Probability.PerfectMatching (Fin n) where
  partner := M.partner
  involutive := M.property.1
  no_fixed := M.property.2

/-- An involutive partner map is its own inverse, hence is a permutation. -/
def ofWickMatching {n : ℕ} (M : Probability.PerfectMatching (Fin n)) :
    GinibreProducts.PerfectMatching n :=
  ⟨{ toFun := M.partner
     invFun := M.partner
     left_inv := M.involutive
     right_inv := M.involutive },
    M.involutive, M.no_fixed⟩

@[simp] theorem toWickMatching_partner {n : ℕ}
    (M : GinibreProducts.PerfectMatching n) (i : Fin n) :
    (toWickMatching M).partner i = M.partner i := rfl

@[simp] theorem ofWickMatching_partner {n : ℕ}
    (M : Probability.PerfectMatching (Fin n)) (i : Fin n) :
    (ofWickMatching M).partner i = M.partner i := rfl

@[simp] theorem ofWickMatching_toWickMatching {n : ℕ}
    (M : GinibreProducts.PerfectMatching n) :
    ofWickMatching (toWickMatching M) = M := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  rfl

@[simp] theorem toWickMatching_ofWickMatching {n : ℕ}
    (M : Probability.PerfectMatching (Fin n)) :
    toWickMatching (ofWickMatching M) = M := by
  apply Probability.WickMatching.perfectMatching_ext
  intro i
  rfl

/-- The permutation enumeration covers exactly the actual Wick matching type. -/
def perfectMatchingWickEquiv (n : ℕ) :
    GinibreProducts.PerfectMatching n ≃ Probability.PerfectMatching (Fin n) where
  toFun := toWickMatching
  invFun := ofWickMatching
  left_inv := ofWickMatching_toWickMatching
  right_inv := toWickMatching_ofWickMatching

/-- Every finite count proved by permutation enumeration transfers to Wick's sum. -/
theorem card_wickMatching_eq (n : ℕ) :
    Fintype.card (Probability.PerfectMatching (Fin n)) =
      Fintype.card (GinibreProducts.PerfectMatching n) :=
  (Fintype.card_congr (perfectMatchingWickEquiv n)).symm

end GinibreProducts.Pairings
