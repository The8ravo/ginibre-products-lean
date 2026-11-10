import GinibreProducts.Model.ScaleAsymptotics

open Filter Topology
namespace GinibreProducts
noncomputable section

lemma sublinearFactors_one : sublinearFactors (fun _ : ℕ => 1) := by
  refine ⟨fun _ _ => Nat.one_pos, ?_⟩
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  change Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) at h
  simpa only [Nat.cast_one, one_div] using h

/-- The floor perturbation vanishes uniformly over every power. -/
lemma matchedPower_normalized_error_eventually_uniform {K : ℕ → ℕ}
    (hK : sublinearFactors K) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
      |(matchedPower (K N) n : ℝ) / edgeScale N 1 -
        (n : ℝ) / edgeScale N (K N)| < η := by
  have hlim := edgeScale_inv_tendsto_zero sublinearFactors_one
  have hsmall : ∀ᶠ N : ℕ in atTop, 1 / edgeScale N 1 < η := by
    simpa only [one_div] using hlim.eventually (gt_mem_nhds hη)
  filter_upwards [hsmall, eventually_gt_atTop 0] with N herr hN
  intro n
  exact (matchedPower_normalized_error hN (hK.1 N hN)).trans herr

/-- Matching the powers places their normalized Wishart times in a fixed box,
with a threshold uniform in the input powers. -/
lemma matchedPowers_eventually_powerWindow {K : ℕ → ℕ}
    (hK : sublinearFactors K) {s : ℕ} {ε M : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ n : Fin s → ℕ,
      powerWindow N (K N) ε M n →
      powerWindow N 1 (ε / 2) (M + 1) (matchedPowers (K N) n) := by
  have hlim := edgeScale_inv_tendsto_zero sublinearFactors_one
  have hsmall : ∀ᶠ N : ℕ in atTop,
      1 / edgeScale N 1 < min (ε / 2) 1 := by
    simpa only [one_div] using
      hlim.eventually (gt_mem_nhds (lt_min (half_pos hε) zero_lt_one))
  filter_upwards [hsmall, eventually_gt_atTop 0] with N herr hN
  intro n hn j
  have hKpos := hK.1 N hN
  have hj := hn j
  have he := abs_lt.mp (matchedPower_normalized_error (n := n j) hN hKpos)
  obtain ⟨hεerr, h1err⟩ := lt_min_iff.mp herr
  refine ⟨matchedPower_pos hKpos hj.1, ?_, ?_⟩ <;>
    simp only [matchedPowers] <;> linarith [hj.2.1, hj.2.2, he.1, he.2]

end
end GinibreProducts


