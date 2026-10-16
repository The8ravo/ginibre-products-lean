import GinibreProducts.Limits.WeightedErrors
import GinibreProducts.Limits.PositiveKernelConvolution

/-! Finite convolution with a separate endpoint-tail bound. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits
noncomputable section

/-- An interior relative error, the missing coefficient mass, and the actual
large-shift convolution remainder control the full convolution.  No uniform
pointwise bound on the raw singular kernel is required. -/
theorem abs_finite_convolution_sub_mass_le {Q : Type*} [DecidableEq Q]
    (rect small : Finset Q) (hSmall : small ⊆ rect) (q F : Q → ℝ)
    (W L δ T R : ℝ) (hq : ∀ p, 0 ≤ q p) (hF : ∀ p, 0 ≤ F p)
    (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hMass : (∑ p ∈ small, q p) ≤ W)
    (hMassTail : W - (∑ p ∈ small, q p) ≤ T)
    (hLocal : ∀ p ∈ small, |F p - L| ≤ δ * L)
    (hRemainder : (∑ p ∈ rect \ small, q p * F p) ≤ R) :
    |(∑ p ∈ rect, q p * F p) - W * L| ≤ δ * L * W + R + L * T := by
  let s : ℝ := ∑ p ∈ small, q p
  let tail : ℝ := ∑ p ∈ rect \ small, q p * F p
  have hTail0 : 0 ≤ tail :=
    Finset.sum_nonneg (fun p _ => mul_nonneg (hq p) (hF p))
  have hRemaining0 : 0 ≤ W - s := sub_nonneg.mpr hMass
  have hLocalSum : |(∑ p ∈ small, q p * F p) - L * s| ≤ δ * L * s := by
    have h := abs_sum_sub_weighted_le small (fun p => q p * F p) q L 1 δ (by
      intro p hp
      have h := mul_le_mul_of_nonneg_left (hLocal p hp) (hq p)
      have hEq : q p * F p - L * q p * 1 = q p * (F p - L) := by ring
      rw [hEq, abs_mul, abs_of_nonneg (hq p)]
      exact h.trans_eq (by ring))
    simpa only [mul_one] using h
  have hSplit : (∑ p ∈ rect, q p * F p) = (∑ p ∈ small, q p * F p) + tail := by
    have h := Finset.sum_sdiff (f := fun p => q p * F p) hSmall
    dsimp [tail]
    linarith
  have hErrorSplit : (∑ p ∈ rect, q p * F p) - W * L =
      ((∑ p ∈ small, q p * F p) - L * s) + (tail - (W - s) * L) := by
    rw [hSplit]
    ring
  rw [hErrorSplit]
  calc
    _ ≤ |(∑ p ∈ small, q p * F p) - L * s| + |tail - (W - s) * L| := abs_add_le _ _
    _ ≤ δ * L * s + (tail + (W - s) * L) := by
      apply add_le_add hLocalSum
      apply abs_le.mpr
      constructor <;> linarith [mul_nonneg hRemaining0 hL]
    _ ≤ δ * L * W + R + L * T := by
      have hMain := mul_le_mul_of_nonneg_left hMass (mul_nonneg hδ hL)
      have hTail := mul_le_mul_of_nonneg_left hMassTail hL
      dsimp [s, tail] at *
      nlinarith

end
end GinibreProducts.Limits
