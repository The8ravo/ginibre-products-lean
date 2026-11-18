import GinibreProducts.Model.Scales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Ring

open Filter Topology
namespace GinibreProducts
noncomputable section

lemma edgeScale_cube {N K : ℕ} (hK : 0 < K) :
    (edgeScale N K) ^ 3 =
      2 * ((K : ℝ) + 1) * (N : ℝ) ^ 2 / (K : ℝ) ^ 3 := by
  rw [edgeScale, mul_pow, alpha_cube hK, ← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
  norm_num [Real.rpow_two, div_mul_eq_mul_div]

lemma ratio_sq_le_edgeScale_cube {N K : ℕ} (hK : 0 < K) :
    ((N : ℝ) / (K : ℝ)) ^ 2 ≤ (edgeScale N K) ^ 3 := by
  rw [edgeScale_cube hK, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [show 0 ≤ ((K : ℝ) + 2) * (N : ℝ) ^ 2 * (K : ℝ) ^ 2 by positivity]

lemma sublinearFactors_tendsto_reciprocal_ratio {K : ℕ → ℕ} (hK : sublinearFactors K) :
    Tendsto (fun N : ℕ => (N : ℝ) / (K N : ℝ)) atTop atTop := by
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < (K N : ℝ) / (N : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact div_pos (Nat.cast_pos.mpr (hK.1 N hN)) (Nat.cast_pos.mpr hN)
  have hinv := (tendsto_nhdsWithin_iff.mpr ⟨hK.2, hpos⟩).inv_tendsto_nhdsGT_zero
  change Tendsto (fun N : ℕ => ((K N : ℝ) / (N : ℝ))⁻¹) atTop atTop at hinv
  simpa only [inv_div] using hinv

/-- Under the sublinear factor hypothesis, the edge scale diverges. -/
lemma edgeScale_tendsto_atTop {K : ℕ → ℕ} (hK : sublinearFactors K) :
    Tendsto (fun N : ℕ => edgeScale N (K N)) atTop atTop := by
  have hcube : Tendsto (fun N : ℕ => edgeScale N (K N) ^ 3) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
        (sublinearFactors_tendsto_reciprocal_ratio hK))
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact ratio_sq_le_edgeScale_cube (hK.1 N hN)
  refine ((tendsto_rpow_atTop (by norm_num : 0 < (3 : ℝ)⁻¹)).comp hcube).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact Real.pow_rpow_inv_natCast (edgeScale_pos hN (hK.1 N hN)).le (by decide)

lemma edgeScale_inv_tendsto_zero {K : ℕ → ℕ} (hK : sublinearFactors K) :
    Tendsto (fun N : ℕ => (edgeScale N (K N))⁻¹) atTop (𝓝 0) :=
  (edgeScale_tendsto_atTop hK).inv_tendsto_atTop

end
end GinibreProducts




