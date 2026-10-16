import GinibreProducts.Ribbon.CornerFactors
import GinibreProducts.Series.PartialContourCounting

/-!
# Literal partial-contour interpretations of the corner table

Every coefficient below counts actual compatible finite matchings.  The
upper grading includes the fixed peak, so its degree-zero carrier is
empty. Pointing chooses an original occurrence, including the separately
retained terminal corner at upper depth zero.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon
noncomputable section
attribute [local instance] Classical.propDecidable

open Series.TreeContour PowerSeries

def CornerContourAtPeaks (K : ℕ) [NeZero K] (phase : ZMod (2 * K))
    (c : CornerFactors.Corner) (n : ℕ) : Type :=
  match c.passage with
  | .monotone => PartialGinibreContour K phase (2 * K * n)
  | .lower => LowerPartialContour K c.color n
  | .upper => UpperPartialAtPeaks K c.color n

def PointedCornerContourAtPeaks (K : ℕ) [NeZero K] (phase : ZMod (2 * K))
    (c : CornerFactors.Corner) (n : ℕ) : Type :=
  match c.passage with
  | .monotone => PartialGinibreContour K phase (2 * K * n) × FullColorKMark K phase n
  | .lower => LowerMarkedPartialContour K c.color n
  | .upper => PointedUpperPartialAtPeaks K c.color n

instance cornerContourAtPeaksFintype (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (c : CornerFactors.Corner) (n : ℕ) :
    Fintype (CornerContourAtPeaks K phase c n) := by
  rcases c with ⟨i, p⟩
  cases p <;> unfold CornerContourAtPeaks <;> infer_instance

instance pointedCornerContourAtPeaksFintype (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (c : CornerFactors.Corner) (n : ℕ) :
    Fintype (PointedCornerContourAtPeaks K phase c n) := by
  rcases c with ⟨i, p⟩
  cases p <;> unfold PointedCornerContourAtPeaks <;> infer_instance

theorem natCard_cornerContourAtPeaks (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (c : CornerFactors.Corner) (n : ℕ)
    (hc : CornerFactors.Admissible K c) :
    Nat.card (CornerContourAtPeaks K phase c n) =
      coeff n (CornerFactors.sideFactor K X (fussCatalanSeries K) c) := by
  rcases c with ⟨i, p⟩
  cases p with
  | monotone =>
      simpa only [CornerContourAtPeaks, CornerFactors.sideFactor_monotone,
        ← Nat.card_eq_fintype_card] using
        card_monotonePartialContour K n phase
  | lower =>
      simpa only [CornerContourAtPeaks, CornerFactors.sideFactor_lower,
        ← Nat.card_eq_fintype_card] using
        card_lowerPartialContour K i n hc
  | upper =>
      simpa only [CornerContourAtPeaks, CornerFactors.sideFactor_upper,
        ← Nat.card_eq_fintype_card] using
        card_upperPartialAtPeaks K i n hc.1 hc.2

theorem natCard_pointedCornerContourAtPeaks (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (c : CornerFactors.Corner) (n : ℕ)
    (hc : CornerFactors.Admissible K c) :
    Nat.card (PointedCornerContourAtPeaks K phase c n) =
      n * coeff n (CornerFactors.sideFactor K X (fussCatalanSeries K) c) := by
  rcases c with ⟨i, p⟩
  cases p with
  | monotone =>
      simpa only [PointedCornerContourAtPeaks, CornerFactors.sideFactor_monotone,
        ← Nat.card_eq_fintype_card] using
        card_markedMonotonePartialContour K n phase
  | lower =>
      simpa only [PointedCornerContourAtPeaks, CornerFactors.sideFactor_lower,
        ← Nat.card_eq_fintype_card] using
        card_lowerMarkedPartialContour K i n hc
  | upper =>
      simpa only [PointedCornerContourAtPeaks, CornerFactors.sideFactor_upper,
        ← Nat.card_eq_fintype_card] using
        card_pointedUpperPartialAtPeaks K i n hc.1 hc.2

theorem natCard_cornerContourFamily {α : Type*} [Fintype α]
    (K : ℕ) [NeZero K] (phase : α → ZMod (2 * K))
    (c : α → CornerFactors.Corner) (n : α → ℕ)
    (hc : ∀ a, CornerFactors.Admissible K (c a)) :
    Nat.card (∀ a, CornerContourAtPeaks K (phase a) (c a) (n a)) =
      ∏ a, coeff (n a) (CornerFactors.sideFactor K X (fussCatalanSeries K) (c a)) := by
  rw [Nat.card_pi]
  apply Finset.prod_congr rfl
  intro a _
  exact natCard_cornerContourAtPeaks K (phase a) (c a) (n a) (hc a)

end
end GinibreProducts.Ribbon
