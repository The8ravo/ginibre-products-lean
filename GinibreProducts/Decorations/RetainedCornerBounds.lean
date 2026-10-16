import GinibreProducts.Decorations.GraphWeights
import GinibreProducts.Decorations.CriticalTreeBounds

/-! Uniform bounds for the literal retained-corner table. -/

set_option autoImplicit false

namespace GinibreProducts.Decorations

noncomputable def cornerSignDamping (K : ℕ) (a b : Bool) : ℝ :=
  if a = true ∧ b = true then ((K : ℝ) + 1)⁻¹ else 1

theorem cornerSignDamping_nonneg (K : ℕ) (a b : Bool) :
    0 ≤ cornerSignDamping K a b := by
  unfold cornerSignDamping
  split_ifs <;> positivity

/-- Every minus-minus corner supplies the inverse color-count factor;
the remaining tree mass is bounded by one absolute constant. -/
theorem retainedCornerFactor_le_signDamping {K c : ℕ} (hK : 0 < K)
    (hc : c ≤ K) (a b : Bool) :
    retainedCornerFactor K c a b ≤ Real.exp 2 * cornerSignDamping K a b := by
  have he : Ribbon.CornerFactors.exposed K (retainedCorner c a b) ≤ K + 1 := by
    cases a <;> cases b <;>
      simp [retainedCorner, Ribbon.CornerFactors.exposed]
    all_goals omega
  have ht := tau_pow_le_exp_two_mul (C := 1)
    (ν := Ribbon.CornerFactors.exposed K (retainedCorner c a b)) hK
    (by simpa using he)
  have hτ : tau K ^ Ribbon.CornerFactors.exposed K (retainedCorner c a b) ≤
      Real.exp 2 := by simpa using ht
  cases a <;> cases b
  · simpa [retainedCorner, Ribbon.CornerFactors.exposed,
      cornerSignDamping] using hτ
  · simpa [retainedCorner, Ribbon.CornerFactors.exposed,
      cornerSignDamping] using hτ
  · simpa [retainedCorner, Ribbon.CornerFactors.exposed,
      cornerSignDamping] using hτ
  · rw [retainedCornerFactor_minus_minus]
    simp only [retainedCorner, Ribbon.CornerFactors.exposed] at hτ
    have hr : rho K ≤ ((K : ℝ) + 1)⁻¹ := by
      simpa only [one_div] using rho_le_inverse_colorCount hK
    have hm := mul_le_mul hr hτ (pow_nonneg (tau_pos hK).le _)
      (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (K : ℝ) + 1))
    simpa [cornerSignDamping, mul_comm] using hm

end GinibreProducts.Decorations
