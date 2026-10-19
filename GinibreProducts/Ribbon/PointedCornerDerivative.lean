import GinibreProducts.Ribbon.BoundaryCornerSeries
import Mathlib.RingTheory.PowerSeries.Derivative

/-! A point at a prescribed corner differentiates that corner factor. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section
open PowerSeries Series.TreeContour

/-- An actual original color-K corner, in the designated retained corner,
is counted by `X * derivative` of that corner's own series. -/
theorem natCard_pointedCorner_eq_coeff_derivative (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (c : CornerFactors.Corner) (n : ℕ)
    (hc : CornerFactors.Admissible K c) :
    Nat.card (PointedCornerContourAtPeaks K phase c n) =
      coeff n (X * derivative ℕ (CornerFactors.sideFactor K X (fussCatalanSeries K) c)) := by
  rw [natCard_pointedCornerContourAtPeaks K phase c n hc]
  cases n with
  | zero => simp
  | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative]
      exact Nat.mul_comm _ _

end
end GinibreProducts.Ribbon
