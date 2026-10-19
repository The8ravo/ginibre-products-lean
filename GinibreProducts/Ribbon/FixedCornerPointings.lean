import GinibreProducts.Ribbon.OwnedCornerSeries

/-!
# Pointing prescribed retained corners

The indices below are the actual retained corner occurrences. A labelled
mark is confined to its prescribed corner, rather than to a whole edge
side. The original local contour and its literal peak occurrence are both
retained. No graph reconstruction correspondence is assumed here.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon
noncomputable section
open OwnedCornerSeries PowerSeries Series.TreeContour

variable {A J : Type*} [Fintype A] [Fintype J]

/-- Independent corner restorations with labelled points in fixed corners. -/
abbrev FixedCornerPointings (K : ℕ) [NeZero K]
    (phase : A → ZMod (2 * K)) (c : A → CornerFactors.Corner)
    (n : A → ℕ) (markedCorner : J → A) :=
  Sigma fun T : ((a : A) → CornerContourAtPeaks K (phase a) (c a) (n a)) =>
    (j : J) → CornerMark K (phase (markedCorner j)) (c (markedCorner j))
      (n (markedCorner j)) (T (markedCorner j))

instance fixedCornerPointingsFintype (K : ℕ) [NeZero K]
    (phase : A → ZMod (2 * K)) (c : A → CornerFactors.Corner)
    (n : A → ℕ) (markedCorner : J → A) :
    Fintype (FixedCornerPointings K phase c n markedCorner) := by
  classical
  unfold FixedCornerPointings
  infer_instance

/-- Each marked corner contributes its own grade; no whole-side factor
is inserted. This remains valid when different labels share a corner. -/
theorem natCard_fixedCornerPointings (K : ℕ) [NeZero K]
    (phase : A → ZMod (2 * K)) (c : A → CornerFactors.Corner)
    (n : A → ℕ) (markedCorner : J → A)
    (hc : ∀ a, CornerFactors.Admissible K (c a)) :
    Nat.card (FixedCornerPointings K phase c n markedCorner) =
      (∏ j, n (markedCorner j)) *
        ∏ a, coeff (n a) (CornerFactors.sideFactor K X (fussCatalanSeries K) (c a)) := by
  classical
  unfold FixedCornerPointings
  rw [Nat.card_sigma]
  calc
    (∑ T : ((a : A) → CornerContourAtPeaks K (phase a) (c a) (n a)),
      Nat.card ((j : J) → CornerMark K (phase (markedCorner j)) (c (markedCorner j))
        (n (markedCorner j)) (T (markedCorner j)))) =
      ∑ _T : ((a : A) → CornerContourAtPeaks K (phase a) (c a) (n a)),
        (∏ j, n (markedCorner j)) := by
      apply Finset.sum_congr rfl
      intro T _
      rw [Nat.card_pi]
      apply Finset.prod_congr rfl
      intro j _
      exact natCard_cornerMark K _ _ _ _ (hc (markedCorner j))
    _ = (∏ j, n (markedCorner j)) *
        Nat.card ((a : A) → CornerContourAtPeaks K (phase a) (c a) (n a)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.card_eq_fintype_card]
      exact Nat.mul_comm _ _
    _ = _ := by rw [natCard_cornerContourFamily K phase c n hc]

end
end GinibreProducts.Ribbon
