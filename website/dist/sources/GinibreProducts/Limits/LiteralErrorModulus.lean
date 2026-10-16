import GinibreProducts.Decorations.SideFiniteFactors
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The common cutoff modulus for the literal singular coefficient array.
The cutoff depends on its integer parameter alone, before choosing the
factor count or any decoration. -/

set_option autoImplicit false
open Filter Topology

namespace GinibreProducts.Limits
noncomputable section

open Decorations

private theorem natCast_add_one_tendsto_atTop :
    Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨n, hn⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop n] with m hm
  have hnm : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
  linarith

def literalEdgeModulus (m : ℕ) : ℝ :=
  25 / ((m : ℝ) + 1) +
    25932 * sideFiniteCoefficientConstant ^ 2 * ((m : ℝ) + 1) ^ (-1 / 2 : ℝ)

theorem literalEdgeModulus_nonneg (m : ℕ) : 0 ≤ literalEdgeModulus m := by
  unfold literalEdgeModulus
  positivity

theorem literalEdgeModulus_tendsto_zero : Tendsto literalEdgeModulus atTop (𝓝 0) := by
  unfold literalEdgeModulus
  have hInv := tendsto_inv_atTop_zero.comp natCast_add_one_tendsto_atTop
  have hRpow : Tendsto (fun m : ℕ => ((m : ℝ) + 1) ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        natCast_add_one_tendsto_atTop
  have hFirst : Tendsto (fun m : ℕ => 25 / ((m : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using hInv.const_mul 25
  simpa only [zero_add, mul_zero] using
    hFirst.add (hRpow.const_mul (25932 * sideFiniteCoefficientConstant ^ 2))

theorem literal_cutoff_ratio_le (m : ℕ) :
    (44 + 6 * (m : ℝ)) / ((2 * (m + 1) ^ 2 : ℕ) : ℝ) ≤ 25 / ((m : ℝ) + 1) := by
  have hDen : (0 : ℝ) < ((2 * (m + 1) ^ 2 : ℕ) : ℝ) := by positivity
  apply (div_le_div_iff₀ hDen (by positivity : 0 < (m : ℝ) + 1)).mpr
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) m, sq_nonneg (m : ℝ)]

/-- The relative error stays small after multiplying finitely many edge
factors and any fixed positive normalization.  Its integer threshold is
independent of the decoration and the factor count. -/
theorem literalProductErrorModulus_tendsto_zero (E : ℕ) (B κ : ℝ) :
    Tendsto (fun m : ℕ => κ * (((1 + literalEdgeModulus m) ^ E - 1) * B))
      atTop (𝓝 0) := by
  have hOne := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  have h := (((hOne.add literalEdgeModulus_tendsto_zero).pow E).sub_const 1).mul_const B
  simpa only [add_zero, one_pow, sub_self, zero_mul, mul_zero] using h.const_mul κ

end
end GinibreProducts.Limits
