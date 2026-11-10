import GinibreProducts.Series.FussCoefficients
import GinibreProducts.Estimates.Stirling
import GinibreProducts.Model.ScaleAsymptotics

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

/-- The tree prefactor is exactly the critical `n / edgeScale` power. -/
theorem tree_prefactor_eq_critical_scale {N K n : ℕ}
    (hN : 0 < N) (hK : 0 < K) (hn : 0 < n) :
    (N : ℝ) * Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * n)) /
        ((K : ℝ) * n) =
      1 / (2 * Real.sqrt Real.pi *
        (((n : ℝ) / edgeScale N K) ^ (3 / 2 : ℝ))) := by
  have ha := edgeScale_pos hN hK
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  have hratio : 0 ≤ (n : ℝ) / edgeScale N K := by positivity
  have hpower : (((n : ℝ) / edgeScale N K) ^ (3 / 2 : ℝ)) ^ 2 =
      ((n : ℝ) / edgeScale N K) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hratio]
    norm_num
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), div_pow, one_pow]
  simp only [mul_pow]
  rw [Real.sq_sqrt Real.pi_nonneg, hpower, div_pow, edgeScale_cube hK]
  field_simp

/-- The normalized Fuss–Catalan coefficient of the one-face Wick tree sector. -/
def oneFaceTreeTerm (N K n : ℕ) : ℝ :=
  (N : ℝ) * (lambda K)⁻¹ ^ n * (fussCatalanCoefficient K n : ℝ)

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
  unfold oneFaceTreeCriticalProfile
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

private theorem oneFaceTreeTerm_error {N K n : ℕ}
    (hN : 0 < N) (hK : 0 < K) (hn : 0 < n) :
    |oneFaceTreeTerm N K n - oneFaceTreeCriticalProfile ((n : ℝ) / edgeScale N K)| ≤
      oneFaceTreeCriticalProfile ((n : ℝ) / edgeScale N K) * (2 / (n : ℝ)) := by
  let p := oneFaceTreeCriticalProfile ((n : ℝ) / edgeScale N K)
  let k : ℝ := (K : ℝ) * n
  let c := k / (k + 1)
  let q := binomialStirlingCorrection K n
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk : 0 < k := by dsimp [k]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc₁ : c ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hp : 0 ≤ p := (oneFaceTreeCriticalProfile_pos
    (div_pos hnr (edgeScale_pos hN hK))).le
  have hweighted : (k + 1) * (fussCatalanCoefficient K n : ℝ) =
      (((K + 1) * n).choose n : ℝ) := by
    simpa only [k, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
      congrArg (fun m : ℕ => (m : ℝ)) (fussCatalanCoefficient_weighted K n)
  have hchoose : (fussCatalanCoefficient K n : ℝ) =
      (((K + 1) * n).choose n : ℝ) / (k + 1) := by
    rw [eq_div_iff (by positivity : k + 1 ≠ 0), mul_comm]
    exact hweighted
  have hterm : oneFaceTreeTerm N K n = p * c * q := by
    let r := Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * n))
    have hpref : p = (N : ℝ) * r / k := (tree_prefactor_eq_critical_scale hN hK hn).symm
    unfold oneFaceTreeTerm
    rw [hchoose, choose_eq_stirlingMain_mul_correction hK hn,
      binomialStirlingMain_eq hK hn, inv_pow, hpref]
    change (N : ℝ) * (lambda K ^ n)⁻¹ * (lambda K ^ n * r * q / (k + 1)) =
      ((N : ℝ) * r / k) * (k / (k + 1)) * q
    field_simp [hk.ne', (lambda_pos hK).ne']
  have hcerror : |c - 1| = 1 / (k + 1) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hc₁)]
    dsimp only [c]
    field_simp
    ring
  have hk₁ : (n : ℝ) ≤ k + 1 := by
    dsimp [k]
    have hK₁ : (1 : ℝ) ≤ K := by exact_mod_cast hK
    nlinarith
  have herr : |c * q - 1| ≤ 2 / (n : ℝ) := calc
    |c * q - 1| = |c * (q - 1) + (c - 1)| := by ring_nf
    _ ≤ |c * (q - 1)| + |c - 1| := abs_add_le _ _
    _ = c * |q - 1| + 1 / (k + 1) := by rw [abs_mul, abs_of_nonneg hc, hcerror]
    _ ≤ 1 / (3 * (n : ℝ)) + 1 / (n : ℝ) :=
      add_le_add ((mul_le_mul_of_nonneg_right hc₁ (abs_nonneg _)).trans (by
        simpa only [one_mul] using binomialStirlingCorrection_error hK hn))
        (one_div_le_one_div_of_le hnr hk₁)
    _ ≤ 2 / (n : ℝ) := by field_simp; linarith
  change |oneFaceTreeTerm N K n - p| ≤ p * _
  rw [hterm, show p * c * q - p = p * (c * q - 1) by ring, abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left herr hp

/-- An explicit tree error bound on every positive power window. -/
theorem oneFaceTreeTerm_window_error {N K n : ℕ} {ε : ℝ}
    (hN : 0 < N) (hK : 0 < K) (hn : 0 < n) (hε : 0 < ε)
    (hlower : ε ≤ (n : ℝ) / edgeScale N K) :
    |oneFaceTreeTerm N K n -
        oneFaceTreeCriticalProfile ((n : ℝ) / edgeScale N K)| ≤
      (oneFaceTreeCriticalProfile ε * (2 / ε)) /
        edgeScale N K := by
  have ha := edgeScale_pos hN hK
  have hnLower := (le_div_iff₀ ha).mp hlower
  calc
    _ ≤ oneFaceTreeCriticalProfile ((n : ℝ) / edgeScale N K) * (2 / (n : ℝ)) :=
      oneFaceTreeTerm_error hN hK hn
    _ ≤ oneFaceTreeCriticalProfile ε * (2 / (ε * edgeScale N K)) :=
      mul_le_mul (oneFaceTreeCriticalProfile_antitone hε hlower)
        (div_le_div_of_nonneg_left (by norm_num) (mul_pos hε ha) hnLower)
        (by positivity) (oneFaceTreeCriticalProfile_pos hε).le
    _ = _ := by ring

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
    simpa only [mul_zero, div_eq_mul_inv] using
      (edgeScale_inv_tendsto_zero hK).const_mul D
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
