import GinibreProducts.Estimates.Stirling
import GinibreProducts.Estimates.BinomialPairing

/-! The two central atoms vanish uniformly in the number of factors. -/

set_option autoImplicit false
open Filter Topology

namespace GinibreProducts
noncomputable section

private lemma cycleBinomialMass_left_center_eq {K n : ℕ} (hK : 0 < K) (hn : 0 < n) :
    cycleBinomialMass K n (n - 1) = (((K + 1) * n).choose n : ℝ) / lambda K ^ n := by
  have hk : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hchoose : (((K + 1) * n).choose n : ℝ) =
      ((K : ℝ) + 1) * ((cycleTrials K n).choose (n - 1) : ℝ) := by
    simpa only [cycleTrials, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
      congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_mul_right (m := K + 1) (Nat.ne_of_gt hn))
  have hcomp : (1 : ℝ) - 1 / ((K : ℝ) + 1) = (K : ℝ) / ((K : ℝ) + 1) := by
    field_simp
    ring
  have hsub : cycleTrials K n - (n - 1) = K * n := by
    simp only [cycleTrials, Nat.add_mul, one_mul]
    omega
  have hexp : (K + 1) * n = (n - 1) + K * n + 1 := by
    simp only [Nat.add_mul, one_mul]
    omega
  simp only [cycleBinomialMass, cycleSuccessProb_coe, hsub, hcomp, lambda,
    div_pow, one_pow, ← pow_mul, hchoose]
  rw [hexp, pow_succ, pow_add]
  field_simp

private lemma cycleBinomialMass_left_center_le {K n : ℕ} (hK : 0 < K) (hn : 0 < n) :
    cycleBinomialMass K n (n - 1) ≤ 2 / Real.sqrt (n : ℝ) := by
  have hk : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk₁ : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hπ : (1 : ℝ) ≤ Real.pi := by linarith [Real.one_le_pi_div_two]
  have hbase : (K : ℝ) + 1 ≤ 2 * Real.pi * K := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hπ) hk.le]
  let s := Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * n))
  have hspos : 0 < s := by dsimp [s]; positivity
  have hs : s ≤ 1 / Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one, ← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1)]
    apply Real.sqrt_le_sqrt
    apply (div_le_div_iff₀ (by positivity) hn').2
    simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right hbase hn'.le
  have hscaled := choose_normalized_eq_stirlingCorrection hK hn
  rw [div_mul_eq_div_div] at hscaled
  have hmass : cycleBinomialMass K n (n - 1) = binomialStirlingCorrection K n * s := by
    rw [cycleBinomialMass_left_center_eq hK hn]
    exact (div_eq_iff hspos.ne').1 hscaled
  have hc : binomialStirlingCorrection K n ≤ 2 := by
    have he := (le_abs_self (binomialStirlingCorrection K n - 1)).trans
      (binomialStirlingCorrection_error hK hn)
    have hsmall : 1 / (3 * (n : ℝ)) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith)
    linarith
  rw [hmass]
  calc
    _ ≤ 2 * (1 / Real.sqrt (n : ℝ)) :=
      mul_le_mul hc hs (Real.sqrt_nonneg _) (by norm_num)
    _ = _ := by ring

theorem cycleBinomialMass_two_central_uniform_vanish :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ K : ℕ, 0 < K →
        cycleBinomialMass K n (n - 1) < ε ∧ cycleBinomialMass K n n < ε := by
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => (2 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hlim.eventually_lt_const hε, eventually_gt_atTop 0] with n hsmall hn K hK
  rw [← cycleBinomialMass_central_eq K n hK hn]
  have h := (cycleBinomialMass_left_center_le hK hn).trans_lt hsmall
  exact ⟨h, h⟩

end
end GinibreProducts
