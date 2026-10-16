import GinibreProducts.Exceptional.CycleClosedAsymptotic
import GinibreProducts.Exceptional.CycleBinomial
import GinibreProducts.Exceptional.CycleBinomialCDF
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

/-- The one-face limit uses the proved half-CDF limit for every positive
factor count, rather than a fixed-factor central limit theorem. -/
theorem oneFaceCycleTerm_uniform_critical {K : ℕ → ℕ}
    (hK : sublinearFactors K) {ε : ℝ} (hε : 0 < ε) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      ∀ n : ℕ, 0 < n → ε ≤ (n : ℝ) / edgeScale N (K N) →
        |oneFaceCycleTerm (K N) n - (1 / 4 : ℝ)| < η := by
  intro η hη
  obtain ⟨b, hb⟩ := eventually_atTop.1
    (oneFaceCycleCoefficient_uniform_quarter uniform_cycle_binomial_half η hη)
  filter_upwards [power_eventually_large_on_lower_window hK hε b,
    eventually_gt_atTop 0] with N hlarge hN n _hn hlow
  exact hb n (hlarge n hlow) (K N) (hK.1 N hN)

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

/-- The literal finite two-face coefficient has the same factor-uniform
pointwise error as its proved closed form. -/
theorem twoFaceCycleTerm_window_error {N K n₁ n₂ : ℕ} {ε : ℝ}
    (hN : 0 < N) (hK : 0 < K) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hε : 0 < ε)
    (hl₁ : ε ≤ (n₁ : ℝ) / edgeScale N K)
    (hl₂ : ε ≤ (n₂ : ℝ) / edgeScale N K) :
    |twoFaceCycleTerm K n₁ n₂ -
        twoFaceCycleCriticalProfile ((n₁ : ℝ) / edgeScale N K)
          ((n₂ : ℝ) / edgeScale N K)| ≤
      (1 / (Real.pi * ε)) / edgeScale N K := by
  rw [twoFaceCycleTerm_eq_closed hK hn₁ hn₂]
  exact twoFaceCycleClosedTerm_window_error hN hK hn₁ hn₂ hε hl₁ hl₂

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
