import GinibreProducts.Exceptional.TreeAsymptotic
import GinibreProducts.Exceptional.TreeScale

/-!
# Uniform one-face tree asymptotic on moving power windows

The pointwise Stirling error for the explicit Fuss--Catalan coefficient is
uniform in the factor count.  The edge scale tends to infinity when the
number of factors is sublinear, so the error is also uniform over every
positive power window.  The identification of this coefficient with the
tree part of the Wick expansion is a separate combinatorial theorem.
-/

set_option autoImplicit false

open Filter Topology

namespace GinibreProducts
noncomputable section

/-- The universal critical tree profile. -/
def oneFaceTreeCriticalProfile (x : ℝ) : ℝ :=
  1 / (2 * Real.sqrt Real.pi * x ^ (3 / 2 : ℝ))

lemma oneFaceTreeCriticalProfile_pos {x : ℝ} (hx : 0 < x) :
    0 < oneFaceTreeCriticalProfile x := by
  unfold oneFaceTreeCriticalProfile
  positivity

lemma oneFaceTreeCriticalProfile_antitone {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) :
    oneFaceTreeCriticalProfile y ≤ oneFaceTreeCriticalProfile x := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hpow : x ^ (3 / 2 : ℝ) ≤ y ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hx.le hxy (by norm_num)
  have hdenx : 0 < 2 * Real.sqrt Real.pi * x ^ (3 / 2 : ℝ) := by positivity
  have hdeny : 0 < 2 * Real.sqrt Real.pi * y ^ (3 / 2 : ℝ) := by positivity
  unfold oneFaceTreeCriticalProfile
  apply (div_le_div_iff₀ hdeny hdenx).2
  simpa only [one_mul] using
    (mul_le_mul_of_nonneg_left hpow
      (by positivity : 0 ≤ 2 * Real.sqrt Real.pi))

lemma oneFaceTreeLeading_eq_profile {N K n : ℕ}
    (hN : 0 < N) (hK : 0 < K) (hn : 0 < n) :
    oneFaceTreeLeading N K n =
      oneFaceTreeCriticalProfile ((n : ℝ) / edgeScale N K) := by
  simpa only [oneFaceTreeLeading, oneFaceTreeCriticalProfile] using
    (tree_prefactor_eq_critical_scale hN hK hn)

/-- An explicit bound for the tree error valid for all factor counts.  The
upper edge of the power window is unnecessary for this estimate. -/
theorem oneFaceTreeTerm_window_error {N K n : ℕ} {ε : ℝ}
    (hN : 0 < N) (hK : 0 < K) (hn : 0 < n) (hε : 0 < ε)
    (hlower : ε ≤ (n : ℝ) / edgeScale N K) :
    |oneFaceTreeTerm N K n -
        oneFaceTreeCriticalProfile ((n : ℝ) / edgeScale N K)| ≤
      (oneFaceTreeCriticalProfile ε * (2 / ε)) /
        edgeScale N K := by
  let a := edgeScale N K
  let C := oneFaceTreeCriticalProfile ε
  have ha : 0 < a := edgeScale_pos hN hK
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hx : 0 < (n : ℝ) / a := div_pos hnr ha
  have hC : 0 < C := oneFaceTreeCriticalProfile_pos hε
  have hlead : oneFaceTreeLeading N K n =
      oneFaceTreeCriticalProfile ((n : ℝ) / a) := by
    exact oneFaceTreeLeading_eq_profile hN hK hn
  have hleadpos : 0 ≤ oneFaceTreeLeading N K n := by
    rw [hlead]
    exact (oneFaceTreeCriticalProfile_pos hx).le
  have hleadbound : oneFaceTreeLeading N K n ≤ C := by
    rw [hlead]
    exact oneFaceTreeCriticalProfile_antitone hε hlower
  have hknNat : n ≤ K * n + 1 := by
    have hK1 : 1 ≤ K := Nat.succ_le_iff.mpr hK
    calc
      n = 1 * n := by simp
      _ ≤ K * n := Nat.mul_le_mul_right n hK1
      _ ≤ K * n + 1 := Nat.le_succ _
  have hkn : (n : ℝ) ≤ ((K * n + 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hknNat
  have hfirst :
      1 / ((K * n + 1 : ℕ) : ℝ) ≤ 1 / (n : ℝ) :=
    one_div_le_one_div_of_le hnr hkn
  have hsecond : 1 / (3 * (n : ℝ)) ≤ 1 / (n : ℝ) :=
    one_div_le_one_div_of_le hnr (by nlinarith)
  have hfactor :
      1 / ((K * n + 1 : ℕ) : ℝ) + 1 / (3 * (n : ℝ)) ≤
        2 / (n : ℝ) := by
    calc
      _ ≤ 1 / (n : ℝ) + 1 / (n : ℝ) := add_le_add hfirst hsecond
      _ = 2 / (n : ℝ) := by ring
  have hen : 0 < ε * a := mul_pos hε ha
  have hnLower : ε * a ≤ (n : ℝ) :=
    (le_div_iff₀ ha).mp hlower
  have hrecip : 1 / (n : ℝ) ≤ 1 / (ε * a) :=
    one_div_le_one_div_of_le hen hnLower
  have htwo : 2 / (n : ℝ) ≤ 2 / (ε * a) := by
    calc
      _ = 2 * (1 / (n : ℝ)) := by ring
      _ ≤ 2 * (1 / (ε * a)) :=
        mul_le_mul_of_nonneg_left hrecip (by norm_num)
      _ = 2 / (ε * a) := by ring
  calc
    _ = |oneFaceTreeTerm N K n - oneFaceTreeLeading N K n| := by
      rw [hlead]
    _ ≤ oneFaceTreeLeading N K n *
        (1 / ((K * n + 1 : ℕ) : ℝ) + 1 / (3 * (n : ℝ))) :=
      oneFaceTreeTerm_pointwise_bound hK hn
    _ ≤ oneFaceTreeLeading N K n * (2 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hfactor hleadpos
    _ ≤ C * (2 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hleadbound (by positivity)
    _ ≤ C * (2 / (ε * a)) :=
      mul_le_mul_of_nonneg_left htwo hC.le
    _ = (C * (2 / ε)) / a := by
      field_simp [ne_of_gt hε, ne_of_gt ha]
      <;> ring

/-- Uniform convergence of the explicit one-face tree term along every
sublinear sequence of positive factor counts.  The eventual threshold is
independent of the power `n`. -/
theorem oneFaceTreeTerm_uniform_critical {K : ℕ → ℕ}
    (hK : sublinearFactors K) {ε : ℝ} (hε : 0 < ε) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      ∀ n : ℕ, 0 < n →
        ε ≤ (n : ℝ) / edgeScale N (K N) →
          |oneFaceTreeTerm N (K N) n -
            oneFaceTreeCriticalProfile
              ((n : ℝ) / edgeScale N (K N))| < η := by
  intro η hη
  let D : ℝ := oneFaceTreeCriticalProfile ε * (2 / ε)
  have hzero : Tendsto
      (fun N : ℕ => D / edgeScale N (K N)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds.mul (edgeScale_inv_tendsto_zero hK) :
      Tendsto (fun N : ℕ => D * (edgeScale N (K N))⁻¹)
        atTop (𝓝 (D * 0)))
    simpa only [mul_zero, div_eq_mul_inv] using h
  have hsmall : ∀ᶠ N : ℕ in atTop,
      D / edgeScale N (K N) < η :=
    hzero.eventually (eventually_lt_nhds hη)
  filter_upwards [hsmall, eventually_gt_atTop 0] with N hsmallN hN n hn hlow
  have hpoint := oneFaceTreeTerm_window_error hN (hK.1 N hN) hn hε hlow
  exact lt_of_le_of_lt hpoint hsmallN

/-- The same uniform estimate stated with both endpoints of a positive
power window. -/
theorem oneFaceTreeTerm_uniform_on_window {K : ℕ → ℕ}
    (hK : sublinearFactors K) {ε M : ℝ} (hε : 0 < ε) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      ∀ n : ℕ, 0 < n →
        ε ≤ (n : ℝ) / edgeScale N (K N) →
        (n : ℝ) / edgeScale N (K N) ≤ M →
          |oneFaceTreeTerm N (K N) n -
            oneFaceTreeCriticalProfile
              ((n : ℝ) / edgeScale N (K N))| < η := by
  intro η hη
  filter_upwards [oneFaceTreeTerm_uniform_critical hK hε η hη] with
    N hN n hn hlow _hupper
  exact hN n hn hlow

end
end GinibreProducts
