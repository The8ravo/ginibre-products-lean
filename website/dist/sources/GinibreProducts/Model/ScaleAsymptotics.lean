import GinibreProducts.Model.Scales
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Ring

open Filter Topology
namespace GinibreProducts
noncomputable section

lemma edgeScale_cube {N K : ℕ} (hK : 0 < K) :
    (edgeScale N K) ^ 3 =
      2 * ((K : ℝ) + 1) * (N : ℝ) ^ 2 / (K : ℝ) ^ 3 := by
  unfold edgeScale
  rw [mul_pow, alpha_cube hK]
  have hpow : ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (N : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
  rw [hpow]
  ring

lemma ratio_sq_le_edgeScale_cube {N K : ℕ} (hK : 0 < K) :
    ((N : ℝ) / (K : ℝ)) ^ 2 ≤ (edgeScale N K) ^ 3 := by
  have hk : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [edgeScale_cube hK]
  calc
    ((N : ℝ) / (K : ℝ)) ^ 2 = (N : ℝ) ^ 2 * K / (K : ℝ) ^ 3 := by
      field_simp [hk.ne']
    _ ≤ 2 * ((K : ℝ) + 1) * (N : ℝ) ^ 2 / (K : ℝ) ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [sq_nonneg (N : ℝ), mul_nonneg hk.le (sq_nonneg (N : ℝ))]

lemma sublinearFactors_tendsto_reciprocal_ratio {K : ℕ → ℕ} (hK : sublinearFactors K) :
    Tendsto (fun N : ℕ => (N : ℝ) / (K N : ℝ)) atTop atTop := by
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < (K N : ℝ) / (N : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact div_pos (Nat.cast_pos.mpr (hK.1 N hN)) (Nat.cast_pos.mpr hN)
  have hlim : Tendsto (fun N : ℕ => (K N : ℝ) / (N : ℝ))
      atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hK.2, hpos⟩
  have hinv := hlim.inv_tendsto_nhdsGT_zero
  change Tendsto (fun N : ℕ => ((K N : ℝ) / (N : ℝ))⁻¹) atTop atTop at hinv
  simpa only [inv_div] using hinv

/-- Under the sublinear factor hypothesis, the edge scale diverges. -/
lemma edgeScale_tendsto_atTop {K : ℕ → ℕ} (hK : sublinearFactors K) :
    Tendsto (fun N : ℕ => edgeScale N (K N)) atTop atTop := by
  have hratio := sublinearFactors_tendsto_reciprocal_ratio hK
  have hsq : Tendsto (fun N : ℕ => ((N : ℝ) / (K N : ℝ)) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hratio
  have hcube : Tendsto (fun N : ℕ => edgeScale N (K N) ^ 3) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hsq
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact ratio_sq_le_edgeScale_cube (hK.1 N hN)
  apply tendsto_atTop.2
  intro b
  filter_upwards [hcube.eventually_ge_atTop (b ^ 3), eventually_gt_atTop 0] with N hb hN
  exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0)
    (edgeScale_pos hN (hK.1 N hN)).le hb

lemma edgeScale_inv_tendsto_zero {K : ℕ → ℕ} (hK : sublinearFactors K) :
    Tendsto (fun N : ℕ => (edgeScale N (K N))⁻¹) atTop (𝓝 0) :=
  (edgeScale_tendsto_atTop hK).inv_tendsto_atTop

end
end GinibreProducts




