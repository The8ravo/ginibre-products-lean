import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Rotate
import Lean.Elab.Tactic.Omega

/-!
# The cyclic first-step sign bound

Here `true` means that a half-edge decreases away from its vertex. The number
of minus signs minus the number of consecutive minus--minus pairs is bounded
by the degree minus two whenever the degree is at least three. This is the
local counting statement used in `decoration-color-exponent` in the manuscript.

The proof first establishes a stronger fact for any injective successor map
on a finite type: minus-to-plus transitions account for at most half the
positions. The map from transitions to their successors is injective, so there
are at least as many plus positions as transitions. This proof includes the
two constant sign sequences without separate cases.
-/

namespace GinibreProducts.Decorations

variable {α : Type*} [Fintype α]

/-- Number of first steps that decrease away from the vertex. -/
def minusCount (sign : α → Bool) : ℕ :=
  (Finset.univ.filter fun i => sign i = true).card

/-- Number of first steps that increase away from the vertex. -/
def plusCount (sign : α → Bool) : ℕ :=
  (Finset.univ.filter fun i => sign i ≠ true).card

/-- Number of consecutive pairs of decreasing first steps. -/
def adjacentMinusCount (sign : α → Bool) (next : α → α) : ℕ :=
  ((Finset.univ.filter fun i => sign i = true).filter
    fun i => sign (next i) = true).card

/-- Number of transitions from a decreasing to an increasing first step. -/
def minusPlusCount (sign : α → Bool) (next : α → α) : ℕ :=
  ((Finset.univ.filter fun i => sign i = true).filter
    fun i => sign (next i) ≠ true).card

theorem minusCount_add_plusCount (sign : α → Bool) :
    minusCount sign + plusCount sign = Fintype.card α := by
  unfold minusCount plusCount
  simpa only [Finset.card_univ] using
    (Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : α => sign i = true))

/-- Every minus sign either continues a minus pair or ends a minus run. -/
theorem adjacentMinusCount_add_minusPlusCount
    (sign : α → Bool) (next : α → α) :
    adjacentMinusCount sign next + minusPlusCount sign next = minusCount sign := by
  exact Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun i => sign i = true)
    (fun i => sign (next i) = true)

theorem minusPlusCount_le_minusCount (sign : α → Bool) (next : α → α) :
    minusPlusCount sign next ≤ minusCount sign := by
  unfold minusPlusCount minusCount
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Distinct minus-to-plus transitions have distinct plus successors. -/
theorem minusPlusCount_le_plusCount (sign : α → Bool) (next : α → α)
    (hinj : Function.Injective next) :
    minusPlusCount sign next ≤ plusCount sign := by
  unfold minusPlusCount plusCount
  apply Finset.card_le_card_of_injOn next
  · intro i hi
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro i _hi j _hj hij
    exact hinj hij

/-- Minus-to-plus transitions occupy at most half of all positions. -/
theorem twice_minusPlusCount_le_card (sign : α → Bool) (next : α → α)
    (hinj : Function.Injective next) :
    2 * minusPlusCount sign next ≤ Fintype.card α := by
  have hminus := minusPlusCount_le_minusCount sign next
  have hplus := minusPlusCount_le_plusCount sign next hinj
  have htotal := minusCount_add_plusCount sign
  omega

/-- The subtraction-free local color-exponent bound for any injective successor. -/
theorem minusCount_le_adjacentMinusCount_add_card_sub_two
    (sign : α → Bool) (next : α → α) (hinj : Function.Injective next)
    (hcard : 3 ≤ Fintype.card α) :
    minusCount sign ≤ adjacentMinusCount sign next + (Fintype.card α - 2) := by
  have hpartition := adjacentMinusCount_add_minusPlusCount sign next
  have hhalf := twice_minusPlusCount_le_card sign next hinj
  omega

/-- The local color-exponent bound, with natural-number subtraction. -/
theorem minusCount_sub_adjacentMinusCount_le_card_sub_two
    (sign : α → Bool) (next : α → α) (hinj : Function.Injective next)
    (hcard : 3 ≤ Fintype.card α) :
    minusCount sign - adjacentMinusCount sign next ≤ Fintype.card α - 2 := by
  have hbound :=
    minusCount_le_adjacentMinusCount_add_card_sub_two sign next hinj hcard
  omega

/-- The local color-exponent bound as an integer inequality. -/
theorem minusCount_sub_adjacentMinusCount_le_card_sub_two_int
    (sign : α → Bool) (next : α → α) (hinj : Function.Injective next)
    (hcard : 3 ≤ Fintype.card α) :
    (minusCount sign : ℤ) - (adjacentMinusCount sign next : ℤ) ≤
      (Fintype.card α : ℤ) - 2 := by
  have hbound :=
    minusCount_le_adjacentMinusCount_add_card_sub_two sign next hinj hcard
  omega

/-- Manuscript bound for `r` signs in their cyclic order; `true` means minus. -/
theorem cyclic_minusCount_le_adjacentMinusCount_add
    {r : ℕ} (sign : Fin r → Bool) (hr : 3 ≤ r) :
    minusCount sign ≤ adjacentMinusCount sign (finRotate r) + (r - 2) := by
  simpa only [Fintype.card_fin] using
    minusCount_le_adjacentMinusCount_add_card_sub_two
      sign (finRotate r) (finRotate r).injective (by simpa using hr)

/-- For `r ≥ 3`, minus signs minus cyclic minus--minus pairs is at most `r - 2`. -/
theorem cyclic_minusCount_sub_adjacentMinusCount_le
    {r : ℕ} (sign : Fin r → Bool) (hr : 3 ≤ r) :
    minusCount sign - adjacentMinusCount sign (finRotate r) ≤ r - 2 := by
  simpa only [Fintype.card_fin] using
    minusCount_sub_adjacentMinusCount_le_card_sub_two
      sign (finRotate r) (finRotate r).injective (by simpa using hr)

/-- Integer version of the manuscript's cyclic sign inequality. -/
theorem cyclic_minusCount_sub_adjacentMinusCount_le_int
    {r : ℕ} (sign : Fin r → Bool) (hr : 3 ≤ r) :
    (minusCount sign : ℤ) - (adjacentMinusCount sign (finRotate r) : ℤ) ≤
      (r : ℤ) - 2 := by
  simpa only [Fintype.card_fin] using
    minusCount_sub_adjacentMinusCount_le_card_sub_two_int
      sign (finRotate r) (finRotate r).injective (by simpa using hr)

end GinibreProducts.Decorations
