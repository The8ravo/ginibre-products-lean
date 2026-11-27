import GinibreProducts.Exceptional.CycleClosedAsymptotic
import GinibreProducts.Exceptional.CycleCoefficients
import GinibreProducts.Estimates.SingularRegularStability
import GinibreProducts.Series.CycleMixedCoefficient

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

open scoped BigOperators

private def cycleWeight (K n : ℕ) : ℝ :=
  if n = 0 then 0 else (Real.sqrt (Real.pi * n))⁻¹ * binomialStirlingCorrection K n

private theorem cycleWeight_nonneg (K n : ℕ) (hK : 0 < K) : 0 ≤ cycleWeight K n := by
  unfold cycleWeight
  split
  · exact le_rfl
  · exact mul_nonneg (by positivity) (binomialStirlingCorrection_pos hK (by omega)).le

private theorem invSqrt_le_fractionalWeight {n : ℕ} (hn : 0 < n) :
    (Real.sqrt (Real.pi * n))⁻¹ ≤ 2 * fractionalWeight (-1 / 2) n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    _ = (Real.pi * (n : ℝ)) ^ (-1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), neg_div]
    _ ≤ (n : ℝ) ^ (-1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hnR (by nlinarith [Real.two_le_pi]) (by norm_num)
    _ = fractionalWeight (-1 / 2) (n - 1) := by
      rw [fractionalWeight, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel]
    _ ≤ _ := fractionalWeight_le_two_mul (by norm_num) (by omega) (by omega)

private theorem cycleWeight_le (K n : ℕ) (hK : 0 < K) :
    cycleWeight K n ≤ 4 * fractionalWeight (-1 / 2) n := by
  by_cases hn : n = 0
  · simp only [hn, cycleWeight, if_true]
    exact mul_nonneg (by norm_num) (fractionalWeight_pos _ _).le
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have he := (le_abs_self (binomialStirlingCorrection K n - 1)).trans
    (binomialStirlingCorrection_error hK (by omega))
  have hc : binomialStirlingCorrection K n ≤ 2 := by
    have hb : 1 / (3 * (n : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    linarith
  rw [cycleWeight, if_neg hn]
  calc
    _ ≤ (2 * fractionalWeight (-1 / 2) n) * 2 :=
      mul_le_mul (invSqrt_le_fractionalWeight (by omega)) hc
        (binomialStirlingCorrection_pos hK (by omega)).le
        (mul_nonneg (by norm_num) (fractionalWeight_pos _ _).le)
    _ = _ := by ring

private theorem cycleWeight_sub_le (K n : ℕ) (hK : 0 < K) :
    |cycleWeight K n - cycleWeight 1 n| ≤ 8 * sideWeight n := by
  by_cases hn : n = 0
  · simp [hn, cycleWeight]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hsmall : 1 / (3 * (n : ℝ)) ≤ ((n : ℝ) + 1)⁻¹ := by
    rw [← one_div ((n : ℝ) + 1)]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hc : |binomialStirlingCorrection K n - binomialStirlingCorrection 1 n| ≤
      2 * ((n : ℝ) + 1)⁻¹ := by
    calc
      _ ≤ |binomialStirlingCorrection K n - 1| + |binomialStirlingCorrection 1 n - 1| := by
        simpa only [abs_sub_comm (1 : ℝ)] using
          abs_sub_le (binomialStirlingCorrection K n) 1 (binomialStirlingCorrection 1 n)
      _ ≤ _ := by
        rw [two_mul]
        exact add_le_add ((binomialStirlingCorrection_error hK (by omega)).trans hsmall)
          ((binomialStirlingCorrection_error Nat.one_pos (by omega)).trans hsmall)
  rw [cycleWeight, cycleWeight, if_neg hn, if_neg hn, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity)]
  calc
    _ ≤ (2 * fractionalWeight (-1 / 2) n) * (2 * ((n : ℝ) + 1)⁻¹) :=
      mul_le_mul (invSqrt_le_fractionalWeight (by omega)) hc (abs_nonneg _)
        (mul_nonneg (by norm_num) (fractionalWeight_pos _ _).le)
    _ ≤ _ := by
      have he : fractionalWeight (-1 / 2) n * ((n : ℝ) + 1)⁻¹ = sideWeight n := by
        rw [fractionalWeight, sideWeight, ← div_eq_mul_inv,
          ← Real.rpow_sub_one (by positivity)]
        norm_num
      rw [show (2 * fractionalWeight (-1 / 2) n) * (2 * ((n : ℝ) + 1)⁻¹) =
          4 * (fractionalWeight (-1 / 2) n * ((n : ℝ) + 1)⁻¹) by ring, he]
      linarith [sideWeight_nonneg n]

private theorem normalizedBinomial_eq_cycleWeight {K n : ℕ} (hK : 0 < K) (hn : 0 < n) :
    (lambda K)⁻¹ ^ n * (((K + 1) * n).choose n : ℝ) =
      Real.sqrt (((K : ℝ) + 1) / (2 * K)) * cycleWeight K n := by
  have h := choose_normalized_eq_stirlingCorrection hK hn
  have hs : Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * n)) =
      Real.sqrt (((K : ℝ) + 1) / (2 * K)) / Real.sqrt (Real.pi * n) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    ring
  rw [hs, div_mul_eq_div_div] at h
  rw [inv_pow, ← div_eq_inv_mul, (div_eq_iff (by positivity)).mp h, cycleWeight, if_neg hn.ne']
  ring

private theorem oneFaceCycleTerm_eq_sum (K n : ℕ) (hK : 0 < K) :
    oneFaceCycleTerm K n =
      (1 / 4 : ℝ) * ∑ j ∈ Finset.Icc 1 (n - 1), cycleWeight K j * cycleWeight K (n - j) := by
  let a := Real.sqrt (((K : ℝ) + 1) / (2 * K))
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have ha : (K : ℝ) / (2 * (K + 1)) * (a * a) = 1 / 4 := by
    rw [← sq, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  unfold oneFaceCycleTerm oneFaceCycleCoefficient
  push_cast
  rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_Icc.mp hj
  have hsplit : (lambda K)⁻¹ ^ n = (lambda K)⁻¹ ^ j * (lambda K)⁻¹ ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  rw [hsplit]
  calc
    _ = (K : ℝ) / (2 * (K + 1)) *
        (((lambda K)⁻¹ ^ j * (((K + 1) * j).choose j : ℝ)) *
          ((lambda K)⁻¹ ^ (n - j) * (((K + 1) * (n - j)).choose (n - j) : ℝ))) := by ring
    _ = _ := by
      rw [normalizedBinomial_eq_cycleWeight hK (by omega), normalizedBinomial_eq_cycleWeight hK (by omega)]
      change (K : ℝ) / (2 * (K + 1)) *
        ((a * cycleWeight K j) * (a * cycleWeight K (n - j))) = _
      rw [show (a * cycleWeight K j) * (a * cycleWeight K (n - j)) =
        (a * a) * (cycleWeight K j * cycleWeight K (n - j)) by ring, ← mul_assoc, ha]

/-- The reference convolution has mass one before its two endpoints are removed. -/
private theorem reference_cycleWeight_sum {n : ℕ} (hn : 0 < n) :
    (∑ j ∈ Finset.Icc 1 (n - 1), cycleWeight 1 j * cycleWeight 1 (n - j)) =
      1 - 2 * cycleWeight 1 n := by
  let w (j : ℕ) : ℝ := (4 : ℝ)⁻¹ ^ j * ((2 * j).choose j : ℝ)
  have hw (j : ℕ) (hj : 0 < j) : w j = cycleWeight 1 j := by
    simpa [w, lambda, show ((1 : ℝ) + 1) ^ 2 = 4 by norm_num] using
      normalizedBinomial_eq_cycleWeight Nat.one_pos hj
  have hm : (∑ j ∈ Finset.range (n + 1), ((2 * j).choose j : ℝ) *
      ((2 * (n - j)).choose (n - j) : ℝ)) = (4 : ℝ) ^ n := by
    exact_mod_cast sum_centralBinomial_mul n
  have hfull : (∑ j ∈ Finset.range (n + 1), w j * w (n - j)) = 1 := by
    calc
      _ = (4 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.range (n + 1), ((2 * j).choose j : ℝ) *
          ((2 * (n - j)).choose (n - j) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        simp only [w]
        rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (by omega)]
      _ = 1 := by rw [hm, ← mul_pow]; norm_num
  have hr : Finset.range (n + 1) = insert 0 (insert n (Finset.Icc 1 (n - 1))) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hr, Finset.sum_insert (by simp [Ne.symm hn.ne']), Finset.sum_insert (by
    simp only [Finset.mem_Icc]
    omega)] at hfull
  simp only [Nat.sub_zero, Nat.sub_self] at hfull
  have hw0 : w 0 = 1 := by simp [w]
  rw [hw0, hw n hn, one_mul, mul_one, ← add_assoc, ← two_mul] at hfull
  calc
    _ = ∑ j ∈ Finset.Icc 1 (n - 1), w j * w (n - j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hh := Finset.mem_Icc.mp hj
      rw [hw j (by omega), hw (n - j) (by omega)]
    _ = _ := by linarith

private theorem cycleWeight_convolution_error (K n : ℕ) (hK : 0 < K) :
    |(∑ j ∈ Finset.Icc 1 (n - 1), cycleWeight K j * cycleWeight K (n - j)) -
      (∑ j ∈ Finset.Icc 1 (n - 1), cycleWeight 1 j * cycleWeight 1 (n - j))| ≤
        1408 * fractionalWeight (-1 / 2) n := by
  let w := fractionalWeight (-1 / 2)
  let S := Finset.Icc 1 (n - 1)
  have hterm (i j : ℕ) : |cycleWeight K i * cycleWeight K j -
        cycleWeight 1 i * cycleWeight 1 j| ≤
          32 * (sideWeight i * w j + w i * sideWeight j) := by
    rw [show cycleWeight K i * cycleWeight K j - cycleWeight 1 i * cycleWeight 1 j =
      (cycleWeight K i - cycleWeight 1 i) * cycleWeight K j +
        cycleWeight 1 i * (cycleWeight K j - cycleWeight 1 j) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (cycleWeight_nonneg K j hK),
      abs_of_nonneg (cycleWeight_nonneg 1 i Nat.one_pos)]
    calc
      _ ≤ (8 * sideWeight i) * (4 * w j) + (4 * w i) * (8 * sideWeight j) := by
        exact add_le_add
          (mul_le_mul (cycleWeight_sub_le K i hK) (cycleWeight_le K j hK)
            (cycleWeight_nonneg K j hK) (mul_nonneg (by norm_num) (sideWeight_nonneg i)))
          (mul_le_mul (cycleWeight_le 1 i Nat.one_pos) (cycleWeight_sub_le K j hK)
            (abs_nonneg _) (mul_nonneg (by norm_num) (fractionalWeight_pos (-1 / 2) i).le))
      _ = _ := by ring
  have hsubset : S ⊆ Finset.range (n + 1) := by
    intro j hj
    have := Finset.mem_Icc.mp hj
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ S, |cycleWeight K j * cycleWeight K (n - j) -
        cycleWeight 1 j * cycleWeight 1 (n - j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ S, 32 * (sideWeight j * w (n - j) + w j * sideWeight (n - j)) :=
      Finset.sum_le_sum fun j _ => hterm j (n - j)
    _ ≤ ∑ j ∈ Finset.range (n + 1),
        32 * (sideWeight j * w (n - j) + w j * sideWeight (n - j)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro j _ _
      exact mul_nonneg (by norm_num)
        (add_nonneg (mul_nonneg (sideWeight_nonneg _) (fractionalWeight_pos _ _).le)
          (mul_nonneg (fractionalWeight_pos _ _).le (sideWeight_nonneg _)))
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have h₁ := sideWeight_fractionalWeight_convolution_le (-1 / 2) (by norm_num) n
      have h₂ := fractionalWeight_convolution_le (-1 / 2) (by norm_num) n
      change _ ≤ 1408 * w n
      exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num)).trans_eq (by ring)

/-- The Möbius cycle limit has a uniform square-root error over all positive
factor counts. The reference convolution is exact and the error uses the
same regular-side convolution estimate as the positive diagrams. -/
theorem oneFaceCycleTerm_error {K n : ℕ} (hK : 0 < K) (hn : 0 < n) :
    |oneFaceCycleTerm K n - (1 / 4 : ℝ)| ≤ 360 * fractionalWeight (-1 / 2) n := by
  have he := cycleWeight_convolution_error K n hK
  rw [reference_cycleWeight_sum hn] at he
  rw [oneFaceCycleTerm_eq_sum K n hK]
  let S := ∑ j ∈ Finset.Icc 1 (n - 1), cycleWeight K j * cycleWeight K (n - j)
  change |(1 / 4 : ℝ) * S - 1 / 4| ≤ _
  rw [show (1 / 4 : ℝ) * S - 1 / 4 =
      (1 / 4 : ℝ) * (S - (1 - 2 * cycleWeight 1 n)) - (1 / 2 : ℝ) * cycleWeight 1 n by ring]
  refine (abs_sub_le _ 0 _).trans ?_
  rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_mul, abs_of_nonneg (cycleWeight_nonneg 1 n Nat.one_pos),
    abs_of_nonneg (by norm_num : 0 ≤ (1 / 4 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  have h₁ := cycleWeight_le 1 n Nat.one_pos
  have h₂ := (fractionalWeight_pos (-1 / 2) n).le
  linarith

/-- The same factor-uniform error on the moving trace-power window. -/
theorem oneFaceCycleTerm_uniform_critical {K : ℕ → ℕ}
    (hK : sublinearFactors K) {ε : ℝ} (hε : 0 < ε) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      ∀ n : ℕ, 0 < n → ε ≤ (n : ℝ) / edgeScale N (K N) →
        |oneFaceCycleTerm (K N) n - (1 / 4 : ℝ)| < η := by
  intro η hη
  have hbase : Tendsto (fun n : ℕ => fractionalWeight (-1 / 2) n) atTop (nhds 0) := by
    simp only [fractionalWeight, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hsmall := ((tendsto_const_nhds (x := (360 : ℝ))).mul hbase).eventually
    (gt_mem_nhds (by simpa using hη : (360 : ℝ) * 0 < η))
  obtain ⟨b, hb⟩ := eventually_atTop.mp hsmall
  filter_upwards [power_eventually_large_on_lower_window hK hε b,
    eventually_gt_atTop 0] with N hlarge hN n hn hlow
  exact (oneFaceCycleTerm_error (hK.1 N hN) hn).trans_lt (hb n (hlarge n hlow))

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
