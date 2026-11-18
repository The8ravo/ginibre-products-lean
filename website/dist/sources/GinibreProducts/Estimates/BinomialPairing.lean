import Mathlib.Probability.Distributions.Binomial
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-!
The binomial law in the one-face cycle contribution. The trial count is
`(K + 1) * n - 1`, so the two masses at `n - 1` and `n` are equal. The
finite comparisons around these masses give the uniform binomial limit.
-/

set_option autoImplicit false

namespace GinibreProducts

noncomputable section

/-- Number of Bernoulli trials in the one-face cycle identity. -/
def cycleTrials (K n : ℕ) : ℕ := (K + 1) * n - 1

/-- Success probability for the one-face cycle binomial law. -/
def cycleSuccessProb (K : ℕ) : unitInterval :=
  ⟨(1 : ℝ) / (K + 1), by
    constructor
    · positivity
    · apply (div_le_iff₀ (by positivity : (0 : ℝ) < K + 1)).2
      have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      linarith⟩

/-- The actual binomial measure used by the one-face cycle identity. -/
def cycleBinomialLaw (K n : ℕ) : MeasureTheory.Measure ℕ :=
  ProbabilityTheory.binomial (cycleTrials K n) (cycleSuccessProb K)

/-- The real mass of a singleton, as a finite algebraic expression. -/
def cycleBinomialMass (K n j : ℕ) : ℝ :=
  ((cycleTrials K n).choose j : ℝ) *
    ((cycleSuccessProb K : unitInterval) : ℝ) ^ j *
    (1 - ((cycleSuccessProb K : unitInterval) : ℝ)) ^ (cycleTrials K n - j)

/-- The central CDF, including exactly the outcomes `0, …, n - 2`.
For `n = 1` the event is empty. -/
def cycleBinomialCDF (K n : ℕ) : ℝ :=
  (cycleBinomialLaw K n).real (Set.Iio (n - 1))

@[simp] lemma cycleSuccessProb_coe (K : ℕ) :
    ((cycleSuccessProb K : unitInterval) : ℝ) = (1 : ℝ) / (K + 1) := rfl

lemma cycleBinomialMass_eq_measureReal (K n j : ℕ) :
    cycleBinomialMass K n j = (cycleBinomialLaw K n).real {j} := by
  exact (ProbabilityTheory.binomial_real_singleton
    (cycleTrials K n) j (cycleSuccessProb K)).symm

lemma cycleBinomialMass_nonneg (K n j : ℕ) :
    0 ≤ cycleBinomialMass K n j := by
  rw [cycleBinomialMass_eq_measureReal]
  exact MeasureTheory.measureReal_nonneg

/-- The measured CDF is exactly the finite sum in the manuscript.  This also
handles `n = 1`, when the sum and the event are both empty. -/
lemma cycleBinomialCDF_eq_sum (K n : ℕ) :
    cycleBinomialCDF K n =
      ∑ j ∈ Finset.range (n - 1), cycleBinomialMass K n j := by
  letI : MeasureTheory.IsProbabilityMeasure (cycleBinomialLaw K n) := by
    unfold cycleBinomialLaw
    infer_instance
  have hset : (↑(Finset.range (n - 1)) : Set ℕ) = Set.Iio (n - 1) := by
    ext j
    simp
  rw [cycleBinomialCDF, ← hset,
    ← MeasureTheory.sum_measureReal_singleton (Finset.range (n - 1))]
  exact Finset.sum_congr rfl fun j _ => (cycleBinomialMass_eq_measureReal K n j).symm

/-- All the masses sum to one, with the support endpoint made explicit. -/
lemma cycleBinomialMass_sum (K n : ℕ) :
    (∑ j ∈ Finset.range (cycleTrials K n + 1), cycleBinomialMass K n j) = 1 := by
  let p : ℝ := (cycleSuccessProb K : unitInterval)
  let T := cycleTrials K n
  simpa only [cycleBinomialMass, mul_assoc, mul_comm, mul_left_comm, add_sub_cancel, one_pow, p, T] using
    (add_pow p (1 - p) T).symm

/-- The exact uniform triangular-family target. -/
def UniformCycleBinomialHalf : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in Filter.atTop, ∀ K : ℕ, 0 < K →
      |cycleBinomialCDF K n - (1 / 2 : ℝ)| < ε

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
  let p : ℝ := (cycleSuccessProb K : unitInterval)
  change ((j + 1 : ℕ) : ℝ) * (K : ℝ) *
      ((T.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (T - (j + 1))) =
    ((T - j : ℕ) : ℝ) * ((T.choose j : ℝ) * p ^ j * (1 - p) ^ (T - j))
  by_cases hj : j < T
  · have hchoose : (T.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (T.choose j : ℝ) * ((T - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq T j
    have hpow : (1 - p) ^ (T - j) = (1 - p) ^ (T - (j + 1)) * (1 - p) := by
      rw [show T - j = T - (j + 1) + 1 by omega, pow_succ]
    rw [pow_succ, hpow]
    calc
      _ = ((T.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
          (p ^ j * (1 - p) ^ (T - (j + 1))) * ((K : ℝ) * p) := by ring
      _ = _ := by rw [hchoose, show (K : ℝ) * p = 1 - p from success_failure_ratio K]; ring
  · have hzero : T - j = 0 := by omega
    have hchoose : T.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hzero, hchoose]

/-- The two center atoms of the cycle binomial law have exactly the same mass. -/
lemma cycleBinomialMass_central_eq (K n : ℕ) (hK : 0 < K) (hn : 0 < n) :
    cycleBinomialMass K n (n - 1) = cycleBinomialMass K n n := by
  have hindex : n - 1 + 1 = n := by omega
  have hrem : cycleTrials K n - (n - 1) = K * n := by
    rw [cycleTrials_eq hn]
    omega
  have hrec := cycleBinomialMass_succ_mul K n (n - 1)
  rw [hindex, hrem, Nat.cast_mul] at hrec
  have hcoef : (n : ℝ) * (K : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hcoef
  linear_combination -hrec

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
  have hsq : 0 ≤ n ^ 2 - a ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ ha0 ha 2)
  have hgap : (xv - yu) * n ^ 2 ≤ xv * a ^ 2 := by
    dsimp [xv, yu]
    nlinarith only [mul_nonneg hsq (sq_nonneg a)]
  have hinc : a ^ 2 + 4 * r ^ 3 ≤ 4 * a ^ 3 := by
    dsimp [a]
    nlinarith only [hr, sq_nonneg r]
  refine ⟨hcross, ?_⟩
  change yu * (4 * r ^ 3 / n ^ 2) + (xv - yu) ≤ xv * (4 * a ^ 3 / n ^ 2)
  field_simp [hn.ne']
  nlinarith only [hgap, mul_le_mul_of_nonneg_left hinc hxv,
    mul_le_mul_of_nonneg_right hcross (show 0 ≤ 4 * r ^ 3 by positivity)]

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

end

end GinibreProducts
