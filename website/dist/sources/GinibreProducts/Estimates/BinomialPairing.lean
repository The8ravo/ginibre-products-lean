import GinibreProducts.Estimates.BinomialCDF
import Mathlib.Tactic

/-!
Finite comparisons between the two sides of the central binomial plateau in
the one-face cycle law.  The trial count is `(K+1)n-1`, so the masses at
`n-1` and `n` are exactly equal.
-/

set_option autoImplicit false

namespace GinibreProducts

noncomputable section

private lemma cycleTrials_eq {K n : ℕ} (hn : 0 < n) :
    cycleTrials K n = K * n + (n - 1) := by
  unfold cycleTrials
  have hmul : (K + 1) * n = K * n + n := by ring
  rw [hmul]
  omega

private lemma success_failure_ratio (K : ℕ) :
    (K : ℝ) * ((cycleSuccessProb K : unitInterval) : ℝ) =
      1 - ((cycleSuccessProb K : unitInterval) : ℝ) := by
  simp only [cycleSuccessProb_coe]
  have h : (K : ℝ) + 1 ≠ 0 := by positivity
  field_simp ; ring

/-- The exact adjacent-mass recurrence, including the `j = T` boundary. -/
lemma cycleBinomialMass_succ_mul (K n j : ℕ) :
    ((j + 1 : ℕ) : ℝ) * (K : ℝ) * cycleBinomialMass K n (j + 1) =
      ((cycleTrials K n - j : ℕ) : ℝ) * cycleBinomialMass K n j := by
  let T := cycleTrials K n
  by_cases hj : j ≤ T
  · by_cases hstrict : j < T
    · have hsub : T - j = (T - (j + 1)) + 1 := by omega
      have hc := Nat.choose_succ_right_eq T j
      have hcR : (((T.choose (j + 1)) : ℕ) : ℝ) * (j + 1 : ℝ) =
          (((T.choose j) : ℕ) : ℝ) * (T - j : ℝ) := by exact_mod_cast hc
      have hr := success_failure_ratio K
      have hp : (((cycleSuccessProb K : unitInterval) : ℝ) ^ (j + 1)) =
          (((cycleSuccessProb K : unitInterval) : ℝ) ^ j) *
            ((cycleSuccessProb K : unitInterval) : ℝ) := pow_succ _ _
      have hq : (1 - ((cycleSuccessProb K : unitInterval) : ℝ)) ^ (T - j) =
          ((1 - ((cycleSuccessProb K : unitInterval) : ℝ)) ^
            (T - (j + 1))) *
            (1 - ((cycleSuccessProb K : unitInterval) : ℝ)) := by
        rw [hsub, pow_succ]
      unfold cycleBinomialMass
      change ((j + 1 : ℕ) : ℝ) * (K : ℝ) *
          (((T.choose (j + 1) : ℕ) : ℝ) *
            (((cycleSuccessProb K : unitInterval) : ℝ) ^ (j + 1)) *
            (1 - ((cycleSuccessProb K : unitInterval) : ℝ)) ^ (T - (j + 1))) =
        ((T - j : ℕ) : ℝ) *
          (((T.choose j : ℕ) : ℝ) *
            (((cycleSuccessProb K : unitInterval) : ℝ) ^ j) *
            (1 - ((cycleSuccessProb K : unitInterval) : ℝ)) ^ (T - j))
      rw [hp, hq]
      calc
        ((j + 1 : ℕ) : ℝ) * (K : ℝ) *
            ((T.choose (j + 1) : ℝ) *
              (((cycleSuccessProb K : unitInterval) : ℝ) ^ j *
                ((cycleSuccessProb K : unitInterval) : ℝ)) *
              ((1 - ((cycleSuccessProb K : unitInterval) : ℝ)) ^
                (T - (j + 1)))) =
            ((T.choose (j + 1) : ℝ) * (j + 1 : ℝ)) *
              (((cycleSuccessProb K : unitInterval) : ℝ) ^ j) *
              ((1 - ((cycleSuccessProb K : unitInterval) : ℝ)) ^
                (T - (j + 1))) *
              ((K : ℝ) * ((cycleSuccessProb K : unitInterval) : ℝ)) := by
          push_cast
          ring
        _ = ((T.choose j : ℝ) * (T - j : ℝ)) *
              (((cycleSuccessProb K : unitInterval) : ℝ) ^ j) *
              ((1 - ((cycleSuccessProb K : unitInterval) : ℝ)) ^
                (T - (j + 1))) *
              (1 - ((cycleSuccessProb K : unitInterval) : ℝ)) := by rw [hcR, hr]
        _ = ((T - j : ℕ) : ℝ) *
              ((T.choose j : ℝ) *
                (((cycleSuccessProb K : unitInterval) : ℝ) ^ j) *
                (((1 - ((cycleSuccessProb K : unitInterval) : ℝ)) ^
                  (T - (j + 1))) *
                  (1 - ((cycleSuccessProb K : unitInterval) : ℝ)))) := by
          rw [Nat.cast_sub hj]
          ring
    · have heq : j = T := by omega
      subst j
      dsimp only [T]
      simp [cycleBinomialMass]
  · have hgt : T < j := by omega
    have hgt' : T < j + 1 := by omega
    dsimp only [T] at hgt hgt' ⊢
    simp [cycleBinomialMass, Nat.choose_eq_zero_of_lt hgt,
      Nat.choose_eq_zero_of_lt hgt']

/-- The two center atoms of the cycle binomial law have exactly the same mass. -/
lemma cycleBinomialMass_central_eq (K n : ℕ) (hK : 0 < K) (hn : 0 < n) :
    cycleBinomialMass K n (n - 1) = cycleBinomialMass K n n := by
  have hindex : n - 1 + 1 = n := by omega
  have hrem : cycleTrials K n - (n - 1) = K * n := by
    rw [cycleTrials_eq hn]
    omega
  have hrec := cycleBinomialMass_succ_mul K n (n - 1)
  rw [hindex, hrem, Nat.cast_mul] at hrec
  have hcoef : (n : ℝ) * (K : ℝ) ≠ 0 := by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    positivity
  have hrec' : ((n : ℝ) * (K : ℝ)) * cycleBinomialMass K n n =
      ((n : ℝ) * (K : ℝ)) * cycleBinomialMass K n (n - 1) := by
    calc
      ((n : ℝ) * (K : ℝ)) * cycleBinomialMass K n n =
          ((K : ℝ) * (n : ℝ)) * cycleBinomialMass K n (n - 1) := hrec
      _ = ((n : ℝ) * (K : ℝ)) * cycleBinomialMass K n (n - 1) := by ring
  exact (mul_left_cancel₀ hcoef hrec').symm

private lemma paired_step {A B A' B' X Y U V c c' : ℝ}
    (hXU : 0 < X * U) (hYU : 0 ≤ Y * U)
    (hA : X * A' = Y * A) (hB : U * B' = V * B)
    (hcross : Y * U ≤ X * V) (hB0 : 0 ≤ B)
    (hprev : A ≤ B ∧ B - A ≤ c * B)
    (hcoef : Y * U * c + (X * V - Y * U) ≤ X * V * c') :
    A' ≤ B' ∧ B' - A' ≤ c' * B' := by
  have hleft : (X * U) * A' = (Y * U) * A := by linear_combination U * hA
  have hright : (X * U) * B' = (X * V) * B := by linear_combination X * hB
  constructor
  · apply le_of_mul_le_mul_left _ hXU
    rw [hleft, hright]
    exact (mul_le_mul_of_nonneg_left hprev.1 hYU).trans
      (mul_le_mul_of_nonneg_right hcross hB0)
  · apply le_of_mul_le_mul_left _ hXU
    calc
      (X * U) * (B' - A') = (Y * U) * (B - A) + (X * V - Y * U) * B := by
        rw [mul_sub, hleft, hright]
        ring
      _ ≤ (Y * U * c + (X * V - Y * U)) * B := by
        have h := mul_le_mul_of_nonneg_left hprev.2 hYU
        nlinarith only [h]
      _ ≤ (X * V * c') * B := mul_le_mul_of_nonneg_right hcoef hB0
      _ = (X * U) * (c' * B') := by linear_combination -c' * hright

/-- The cubic allowance used to sum paired skew terms. -/
def cyclePairedCubicAllowance (n r : ℕ) : ℝ :=
  4 * (r : ℝ) ^ 3 / (n : ℝ) ^ 2

lemma cyclePairedCubicAllowance_nonneg (n r : ℕ) :
    0 ≤ cyclePairedCubicAllowance n r := by
  unfold cyclePairedCubicAllowance
  positivity

private lemma paired_coefficients {k n r : ℝ} (hk : 1 ≤ k) (hn : 0 < n)
    (hr : 0 ≤ r) (ha : r + 1 ≤ n) :
    (k * (n - (r + 1))) * (k * (n + (r + 1))) ≤
      (k * n + (r + 1)) * (k * n - (r + 1)) ∧
    (k * (n - (r + 1))) * (k * (n + (r + 1))) * (4 * r ^ 3 / n ^ 2) +
      ((k * n + (r + 1)) * (k * n - (r + 1)) -
        (k * (n - (r + 1))) * (k * (n + (r + 1)))) ≤
      (k * n + (r + 1)) * (k * n - (r + 1)) * (4 * (r + 1) ^ 3 / n ^ 2) := by
  let a := r + 1
  let yu := (k * (n - a)) * (k * (n + a))
  let xv := (k * n + a) * (k * n - a)
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hk0 : 0 ≤ k := by linarith
  have hk2 : 0 ≤ k ^ 2 - 1 := by nlinarith only [hk, sq_nonneg (k - 1)]
  have hcross : yu ≤ xv := by
    dsimp [yu, xv]
    nlinarith only [mul_nonneg hk2 (sq_nonneg a)]
  have hyu : 0 ≤ yu := by
    have hna : 0 ≤ n - a := sub_nonneg.mpr ha
    dsimp [yu]
    positivity
  have hxv := hyu.trans hcross
  have hgap : xv - yu ≤ xv * (4 * a ^ 2 / n ^ 2) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (sq_pos_of_pos hn)).2
    have hsq : 0 ≤ n ^ 2 - a ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ ha0 ha 2)
    calc
      (xv - yu) * n ^ 2 ≤ xv * a ^ 2 := by
        dsimp [xv, yu]
        nlinarith only [mul_nonneg hsq (sq_nonneg a)]
      _ ≤ xv * (4 * a ^ 2) := mul_le_mul_of_nonneg_left
        (by nlinarith only [sq_nonneg a]) hxv
  have hinc : 4 * r ^ 3 / n ^ 2 + 4 * a ^ 2 / n ^ 2 ≤ 4 * a ^ 3 / n ^ 2 := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg n)
    dsimp [a]
    nlinarith only [hr, sq_nonneg r]
  refine ⟨hcross, ?_⟩
  change yu * (4 * r ^ 3 / n ^ 2) + (xv - yu) ≤ xv * (4 * a ^ 3 / n ^ 2)
  calc
    _ ≤ xv * (4 * r ^ 3 / n ^ 2) + xv * (4 * a ^ 2 / n ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_right hcross (by positivity)) hgap
    _ = xv * (4 * r ^ 3 / n ^ 2 + 4 * a ^ 2 / n ^ 2) := (mul_add _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hinc hxv

private lemma paired_recurrences {K n r : ℕ} (hK : 0 < K) (hn : 0 < n) (hr : r + 1 < n) :
    ((K : ℝ) * (n : ℝ) + (r + 1 : ℝ)) * cycleBinomialMass K n (n - 1 - (r + 1)) =
      ((K : ℝ) * ((n : ℝ) - (r + 1 : ℝ))) * cycleBinomialMass K n (n - 1 - r) ∧
    ((K : ℝ) * ((n : ℝ) + (r + 1 : ℝ))) * cycleBinomialMass K n (n + (r + 1)) =
      ((K : ℝ) * (n : ℝ) - (r + 1 : ℝ)) * cycleBinomialMass K n (n + r) := by
  have hra : r + 1 ≤ n := by omega
  have hKn : n ≤ K * n := by
    simpa using Nat.mul_le_mul_right n (show 1 ≤ K by omega)
  have hlowindex : n - 1 - (r + 1) + 1 = n - 1 - r := by omega
  have hlowold : n - 1 - r = n - (r + 1) := by omega
  have hlowrem : cycleTrials K n - (n - 1 - (r + 1)) = K * n + (r + 1) := by
    rw [cycleTrials_eq hn]
    omega
  have hhighrem : cycleTrials K n - (n + r) = K * n - (r + 1) := by
    rw [cycleTrials_eq hn]
    omega
  have hlowcast : ((n - 1 - r : ℕ) : ℝ) = (n : ℝ) - (r + 1 : ℝ) := by
    rw [hlowold, Nat.cast_sub hra]
    push_cast
    ring
  have hhighcast : ((K * n - (r + 1) : ℕ) : ℝ) =
      (K : ℝ) * (n : ℝ) - (r + 1 : ℝ) := by
    rw [Nat.cast_sub (hra.trans hKn), Nat.cast_mul]
    push_cast
    ring
  constructor
  · have hrec := cycleBinomialMass_succ_mul K n (n - 1 - (r + 1))
    rw [hlowindex, hlowrem, hlowcast] at hrec
    push_cast at hrec
    linear_combination -hrec
  · have hrec := cycleBinomialMass_succ_mul K n (n + r)
    rw [hhighrem, hhighcast] at hrec
    push_cast at hrec
    change _ * cycleBinomialMass K n (n + r + 1) = _
    linear_combination hrec

private lemma cycleBinomialMass_paired_bounds (K n r : ℕ) (hK : 0 < K)
    (hn : 0 < n) (hr : r < n) :
    cycleBinomialMass K n (n - 1 - r) ≤ cycleBinomialMass K n (n + r) ∧
    cycleBinomialMass K n (n + r) - cycleBinomialMass K n (n - 1 - r) ≤
      cyclePairedCubicAllowance n r * cycleBinomialMass K n (n + r) := by
  induction r with
  | zero => simp [cycleBinomialMass_central_eq K n hK hn, cyclePairedCubicAllowance]
  | succ r ih =>
    obtain ⟨hA, hB⟩ := paired_recurrences hK hn hr
    have hk : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have ha : (r : ℝ) + 1 ≤ n := by exact_mod_cast (show r + 1 ≤ n by omega)
    obtain ⟨hcross, hcoef⟩ := paired_coefficients hk hnR (Nat.cast_nonneg r) ha
    have hXU : 0 < (((K : ℝ) * n + ((r : ℝ) + 1)) * ((K : ℝ) * (n + (r + 1 : ℝ)))) :=
      by positivity
    have hna : 0 ≤ (n : ℝ) - (r + 1 : ℝ) := sub_nonneg.mpr ha
    have hYU : 0 ≤ ((K : ℝ) * (n - (r + 1 : ℝ))) * ((K : ℝ) * (n + (r + 1 : ℝ))) :=
      by positivity
    simpa only [cyclePairedCubicAllowance, Nat.cast_succ, Nat.cast_add, Nat.cast_one] using
      paired_step hXU hYU hA hB hcross (cycleBinomialMass_nonneg K n (n + r))
        (ih (by omega)) hcoef

lemma cycleBinomialMass_paired_le (K n r : ℕ) (hK : 0 < K) (hn : 0 < n) (hr : r < n) :
    cycleBinomialMass K n (n - 1 - r) ≤ cycleBinomialMass K n (n + r) :=
  (cycleBinomialMass_paired_bounds K n r hK hn hr).1

lemma cycleBinomialMass_paired_deficit_bound (K n r : ℕ) (hK : 0 < K)
    (hn : 0 < n) (hr : r < n) :
    cycleBinomialMass K n (n + r) - cycleBinomialMass K n (n - 1 - r) ≤
      cyclePairedCubicAllowance n r * cycleBinomialMass K n (n + r) :=
  (cycleBinomialMass_paired_bounds K n r hK hn hr).2

/-- Absolute form of the paired asymmetry estimate. -/
lemma cycleBinomialMass_paired_abs_bound (K n r : ℕ) (hK : 0 < K)
    (hn : 0 < n) (hr : r < n) :
    |cycleBinomialMass K n (n + r) - cycleBinomialMass K n (n - 1 - r)| ≤
      cyclePairedCubicAllowance n r *
        cycleBinomialMass K n (n + r) := by
  obtain ⟨hle, hdeficit⟩ := cycleBinomialMass_paired_bounds K n r hK hn hr
  rwa [abs_of_nonneg (sub_nonneg.mpr hle)]

end

end GinibreProducts
