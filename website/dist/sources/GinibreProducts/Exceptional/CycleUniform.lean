import GinibreProducts.Exceptional.CycleClosedAsymptotic
import GinibreProducts.Exceptional.CycleCoefficients
import GinibreProducts.Estimates.BinomialUniform

/-!
# Moving-window limits for the exact exceptional cycle coefficients

The finite identities and factor-uniform binomial estimates give the
one-face constant `1/4` and the two-face profile on every positive window.
These statements concern the arithmetic coefficients.  Their identification
with the cycle part of the Gaussian Wick expansion is a separate theorem.
-/

set_option autoImplicit false

open Filter Topology

namespace GinibreProducts
noncomputable section

/-- The edge-normalized one-face exceptional cycle coefficient. -/
def oneFaceCycleTerm (K n : ℕ) : ℝ :=
  (lambda K)⁻¹ ^ n * (oneFaceCycleCoefficient K n : ℝ)

/-- The edge-normalized two-face exceptional cycle coefficient. -/
def twoFaceCycleTerm (K n₁ n₂ : ℕ) : ℝ :=
  (lambda K)⁻¹ ^ (n₁ + n₂) * (twoFaceCycleCoefficient K n₁ n₂ : ℝ)

lemma twoFaceCycleTerm_eq_closed {K n₁ n₂ : ℕ}
    (hK : 0 < K) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    twoFaceCycleTerm K n₁ n₂ = twoFaceCycleClosedTerm K n₁ n₂ := by
  unfold twoFaceCycleTerm twoFaceCycleClosedTerm
  rw [twoFaceCycleCoefficient_eq_closedForm K n₁ n₂ hK hn₁ hn₂]

/-- Every power in a positive lower window tends to infinity with one
threshold that is independent of the power. -/
lemma power_eventually_large_on_lower_window {K : ℕ → ℕ}
    (hK : sublinearFactors K) {ε : ℝ} (hε : 0 < ε) (b : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
      ε ≤ (n : ℝ) / edgeScale N (K N) → b ≤ n := by
  filter_upwards [(edgeScale_tendsto_atTop hK).eventually_ge_atTop ((b : ℝ) / ε),
    eventually_gt_atTop 0] with N hlarge hN n hlow
  have ha : 0 < edgeScale N (K N) := edgeScale_pos hN (hK.1 N hN)
  have hb : (b : ℝ) ≤ edgeScale N (K N) * ε := (div_le_iff₀ hε).mp hlarge
  have hn : ε * edgeScale N (K N) ≤ (n : ℝ) := (le_div_iff₀ ha).mp hlow
  exact_mod_cast (show (b : ℝ) ≤ n by nlinarith)

/-- The exceptional one-face cycle coefficient is exactly half the measured
binomial lower tail, with the manuscript's edge normalization. -/
private theorem oneFaceCycleCoefficient_eq_half_binomialCDF (K n : ℕ)
    (hK : 0 < K) :
    (lambda K)⁻¹ ^ n * (oneFaceCycleCoefficient K n : ℝ) =
      (1 / 2 : ℝ) * cycleBinomialCDF K n := by
  by_cases hn : 2 ≤ n
  · let a : ℝ := (K : ℝ) + 1
    let t := cycleTrials K n
    have ha : a ≠ 0 := ne_of_gt (add_pos (Nat.cast_pos.mpr hK) zero_lt_one)
    have ht : t + 1 = (K + 1) * n := by
      have hpos : 0 < (K + 1) * n := Nat.mul_pos (Nat.succ_pos K) (by omega)
      exact Nat.sub_add_cancel hpos
    have hprob : 1 - 1 / a = (K : ℝ) / a := by
      field_simp [ha]
      simp [a]
    have hlam : (lambda K)⁻¹ ^ n = (K : ℝ) ^ (K * n) / a ^ (t + 1) := by
      rw [ht]
      simp only [lambda, a, inv_div, div_pow, ← pow_mul]
    rw [cycleBinomialCDF_eq_sum,
      ← Finset.sum_range_reflect (cycleBinomialMass K n) (n - 1),
      oneFaceCycleCoefficient]
    push_cast
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    let i := n - 2 - j
    have hi : n - 1 - 1 - j = i := by dsimp [i]; omega
    have hit : i ≤ t := by dsimp [i, t, cycleTrials]; rw [Nat.add_mul]; omega
    have hexp : t - i = K * n + j + 1 := by
      dsimp [i, t, cycleTrials]
      rw [Nat.add_mul]
      omega
    have hden : a ^ i * a ^ (t - i) = a ^ t := by
      rw [← pow_add, Nat.add_sub_of_le hit]
    rw [hi]
    change ((lambda K)⁻¹ ^ n * ((K : ℝ) * a / 2)) *
        ((K : ℝ) ^ j * (t.choose i : ℝ)) = (1 / 2 : ℝ) * cycleBinomialMass K n i
    calc
      _ = (1 / 2 : ℝ) * ((t.choose i : ℝ) * (K : ℝ) ^ (t - i) / a ^ t) := by
        rw [hlam, hexp, pow_succ a, pow_succ (K : ℝ), pow_add (K : ℝ)]
        field_simp [ha]
      _ = _ := by
        unfold cycleBinomialMass
        rw [cycleSuccessProb_coe]
        change _ = (1 / 2 : ℝ) * ((t.choose i : ℝ) * (1 / a) ^ i *
          (1 - 1 / a) ^ (t - i))
        rw [hprob, div_pow, div_pow, one_pow, ← hden]
        field_simp [ha]
  · have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl | rfl <;>
      simp [oneFaceCycleCoefficient, cycleBinomialCDF_eq_sum]

/-- The one-face limit uses the proved half-CDF limit for every positive
factor count, rather than a fixed-factor central limit theorem. -/
theorem oneFaceCycleTerm_uniform_critical {K : ℕ → ℕ}
    (hK : sublinearFactors K) {ε : ℝ} (hε : 0 < ε) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      ∀ n : ℕ, 0 < n → ε ≤ (n : ℝ) / edgeScale N (K N) →
        |oneFaceCycleTerm (K N) n - (1 / 4 : ℝ)| < η := by
  intro η hη
  obtain ⟨b, hb⟩ := eventually_atTop.1
    (uniform_cycle_binomial_half (2 * η) (by positivity))
  filter_upwards [power_eventually_large_on_lower_window hK hε b,
    eventually_gt_atTop 0] with N hlarge hN n _hn hlow
  have hKN := hK.1 N hN
  have h := hb n (hlarge n hlow) (K N) hKN
  rw [oneFaceCycleTerm, oneFaceCycleCoefficient_eq_half_binomialCDF _ _ hKN,
    show (1 / 2 : ℝ) * cycleBinomialCDF (K N) n - 1 / 4 =
      (1 / 2 : ℝ) * (cycleBinomialCDF (K N) n - 1 / 2) by ring,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

/-- The one-face cycle limit on a positive two-sided moving window. -/
theorem oneFaceCycleTerm_uniform_on_window {K : ℕ → ℕ}
    (hK : sublinearFactors K) {ε M : ℝ} (hε : 0 < ε) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      ∀ n : ℕ, 0 < n →
        ε ≤ (n : ℝ) / edgeScale N (K N) →
        (n : ℝ) / edgeScale N (K N) ≤ M →
          |oneFaceCycleTerm (K N) n - (1 / 4 : ℝ)| < η := by
  intro η hη
  filter_upwards [oneFaceCycleTerm_uniform_critical hK hε η hη] with
    N hN n hn hl _hu
  exact hN n hn hl

/-- The two-face moving-window limit for the literal finite coefficient. -/
theorem twoFaceCycleTerm_uniform_critical {K : ℕ → ℕ}
    (hK : sublinearFactors K) {ε : ℝ} (hε : 0 < ε) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      ∀ n₁ n₂ : ℕ, 0 < n₁ → 0 < n₂ →
        ε ≤ (n₁ : ℝ) / edgeScale N (K N) →
        ε ≤ (n₂ : ℝ) / edgeScale N (K N) →
          |twoFaceCycleTerm (K N) n₁ n₂ -
            twoFaceCycleCriticalProfile ((n₁ : ℝ) / edgeScale N (K N))
              ((n₂ : ℝ) / edgeScale N (K N))| < η := by
  intro η hη
  filter_upwards [twoFaceCycleClosedTerm_uniform_critical hK hε η hη,
    eventually_gt_atTop 0] with N hclose hN n₁ n₂ hn₁ hn₂ hl₁ hl₂
  rw [twoFaceCycleTerm_eq_closed (hK.1 N hN) hn₁ hn₂]
  exact hclose n₁ n₂ hn₁ hn₂ hl₁ hl₂

/-- The same two-face limit using the project's coordinate power window. -/
theorem twoFaceCycleTerm_uniform_on_window {K : ℕ → ℕ}
    (hK : sublinearFactors K) {ε M : ℝ} (hε : 0 < ε) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      ∀ n : Fin 2 → ℕ, powerWindow N (K N) ε M n →
        |twoFaceCycleTerm (K N) (n 0) (n 1) -
          twoFaceCycleCriticalProfile ((n 0 : ℝ) / edgeScale N (K N))
            ((n 1 : ℝ) / edgeScale N (K N))| < η := by
  intro η hη
  filter_upwards [twoFaceCycleTerm_uniform_critical hK hε η hη] with N hN n hn
  exact hN (n 0) (n 1) (hn 0).1 (hn 1).1 (hn 0).2.1 (hn 1).2.1

/-- The two-face exceptional profile is continuous at every positive time
vector, as required when matching the integer powers. -/
lemma twoFaceCycleCriticalProfile_continuousOn :
    ContinuousOn (fun x : Fin 2 → ℝ => twoFaceCycleCriticalProfile (x 0) (x 1))
      {x | ∀ j, 0 < x j} := by
  intro x hx
  unfold twoFaceCycleCriticalProfile
  apply ContinuousWithinAt.div
  · exact (((continuous_apply 0).mul (continuous_apply 1)).sqrt).continuousAt.continuousWithinAt
  · exact (continuous_const.mul ((continuous_apply 0).add
      (continuous_apply 1))).continuousAt.continuousWithinAt
  · exact (mul_pos Real.pi_pos (add_pos (hx 0) (hx 1))).ne'

end
end GinibreProducts
