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
  field_simp <;> ring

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

private lemma paired_mass_step
    {A B A' B' X Y U V : ℝ}
    (hXU : 0 < X * U) (hYU : 0 ≤ Y * U)
    (hA : X * A' = Y * A) (hB : U * B' = V * B)
    (hcross : Y * U ≤ X * V) (hAB : A ≤ B) (hBnonneg : 0 ≤ B) :
    A' ≤ B' := by
  have hleft : (X * U) * A' = (Y * U) * A := by
    have h := congrArg (fun z : ℝ => U * z) hA
    calc
      (X * U) * A' = U * (X * A') := by ring
      _ = U * (Y * A) := h
      _ = (Y * U) * A := by ring
  have hright : (X * V) * B = (X * U) * B' := by
    have h := congrArg (fun z : ℝ => X * z) hB
    calc
      (X * V) * B = X * (V * B) := by ring
      _ = X * (U * B') := h.symm
      _ = (X * U) * B' := by ring
  have hscaled : (X * U) * A' ≤ (X * U) * B' := by
    calc
      (X * U) * A' = (Y * U) * A := hleft
      _ ≤ (Y * U) * B := mul_le_mul_of_nonneg_left hAB hYU
      _ ≤ (X * V) * B := mul_le_mul_of_nonneg_right hcross hBnonneg
      _ = (X * U) * B' := hright
  exact le_of_mul_le_mul_left hscaled hXU

private lemma paired_deficit_step
    {A B A' B' X Y U V c c' : ℝ}
    (hXU : 0 < X * U) (hYU : 0 ≤ Y * U)
    (hA : X * A' = Y * A) (hB : U * B' = V * B)
    (hD : B - A ≤ c * B)
    (hcoef : Y * U * c + (X * V - Y * U) ≤ X * V * c')
    (hBnonneg : 0 ≤ B) :
    B' - A' ≤ c' * B' := by
  have hleft : (X * U) * A' = (Y * U) * A := by
    have h := congrArg (fun z : ℝ => U * z) hA
    calc
      (X * U) * A' = U * (X * A') := by ring
      _ = U * (Y * A) := h
      _ = (Y * U) * A := by ring
  have hright : (X * U) * B' = (X * V) * B := by
    have h := congrArg (fun z : ℝ => X * z) hB
    calc
      (X * U) * B' = X * (U * B') := by ring
      _ = X * (V * B) := h
      _ = (X * V) * B := by ring
  have hscaled : (X * U) * (B' - A') ≤ (X * U) * (c' * B') := by
    calc
      (X * U) * (B' - A') =
          (Y * U) * (B - A) + (X * V - Y * U) * B := by
        rw [mul_sub, hleft, hright]
        ring
      _ ≤ (Y * U * c + (X * V - Y * U)) * B := by
        have h := mul_le_mul_of_nonneg_left hD hYU
        nlinarith
      _ ≤ (X * V * c') * B :=
        mul_le_mul_of_nonneg_right hcoef hBnonneg
      _ = (X * U) * (c' * B') := by
        calc
          (X * V * c') * B = c' * ((X * V) * B) := by ring
          _ = c' * ((X * U) * B') := by rw [← hright]
          _ = (X * U) * (c' * B') := by ring
  exact le_of_mul_le_mul_left hscaled hXU

/-- The local skew in a paired binomial step is at most `4a²/n²` in the
central half-window, uniformly in the factor count `K`. -/
private lemma paired_cross_relative_bound
    {k n a : ℝ} (hk : 1 ≤ k) (hn : 0 < n) (ha : 0 ≤ a)
    (hhalf : 2 * a ≤ n) :
    ((k * n + a) * (k * n - a) -
        (k * (n - a)) * (k * (n + a))) ≤
      ((k * n + a) * (k * n - a)) * (4 * a ^ 2 / n ^ 2) := by
  have hn2 : 0 < n ^ 2 := sq_pos_of_pos hn
  have hhalf2 : 4 * a ^ 2 ≤ n ^ 2 := by
    have hleft : 0 ≤ n - 2 * a := by linarith
    have hright : 0 ≤ n + 2 * a := by linarith
    nlinarith [mul_nonneg hleft hright]
  have hk2 : 0 ≤ k ^ 2 - 1 := by nlinarith
  have hbase : 0 ≤ (3 * k ^ 2 + 1) * n ^ 2 - 4 * a ^ 2 := by
    have hkn := mul_nonneg hk2 (sq_nonneg n)
    nlinarith [hkn, hhalf2]
  have hprod := mul_nonneg (sq_nonneg a) hbase
  have hnumerator :
      (((k * n + a) * (k * n - a) -
          (k * (n - a)) * (k * (n + a))) * n ^ 2) ≤
        ((k * n + a) * (k * n - a)) * (4 * a ^ 2) := by
    nlinarith [hprod]
  calc
    ((k * n + a) * (k * n - a) -
        (k * (n - a)) * (k * (n + a))) ≤
      (((k * n + a) * (k * n - a)) * (4 * a ^ 2)) / n ^ 2 :=
      (le_div_iff₀ hn2).2 hnumerator
    _ = ((k * n + a) * (k * n - a)) * (4 * a ^ 2 / n ^ 2) := by ring

/-- The cubic allowance used to sum paired skew terms. -/
def cyclePairedCubicAllowance (n r : ℕ) : ℝ :=
  4 * (r : ℝ) ^ 3 / (n : ℝ) ^ 2

lemma cyclePairedCubicAllowance_nonneg (n r : ℕ) :
    0 ≤ cyclePairedCubicAllowance n r := by
  unfold cyclePairedCubicAllowance
  positivity

private lemma paired_cubic_increment {n r : ℝ} (hn : 0 < n) (hr : 0 ≤ r) :
    4 * r ^ 3 / n ^ 2 + 4 * (r + 1) ^ 2 / n ^ 2 ≤
      4 * (r + 1) ^ 3 / n ^ 2 := by
  have hnum : 4 * r ^ 3 + 4 * (r + 1) ^ 2 ≤ 4 * (r + 1) ^ 3 := by
    nlinarith [sq_nonneg r]
  calc
    4 * r ^ 3 / n ^ 2 + 4 * (r + 1) ^ 2 / n ^ 2 =
      (4 * r ^ 3 + 4 * (r + 1) ^ 2) / n ^ 2 := by ring
    _ ≤ 4 * (r + 1) ^ 3 / n ^ 2 :=
      div_le_div_of_nonneg_right hnum (sq_nonneg n)

private lemma paired_coefficient_allowance {k n r : ℝ}
    (hk : 1 ≤ k) (hn : 0 < n) (hr : 0 ≤ r)
    (hsmall : 2 * (r + 1) ≤ n) :
    (k * (n - (r + 1))) * (k * (n + (r + 1))) *
        (4 * r ^ 3 / n ^ 2) +
      ((k * n + (r + 1)) * (k * n - (r + 1)) -
        (k * (n - (r + 1))) * (k * (n + (r + 1)))) ≤
      (k * n + (r + 1)) * (k * n - (r + 1)) *
        (4 * (r + 1) ^ 3 / n ^ 2) := by
  let X := k * n + (r + 1)
  let Y := k * (n - (r + 1))
  let U := k * (n + (r + 1))
  let V := k * n - (r + 1)
  have hkpos : 0 < k := by linarith
  have ha : 0 ≤ r + 1 := by linarith
  have hna : 0 ≤ n - (r + 1) := by linarith
  have hV : 0 ≤ V := by
    dsimp [V]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (le_of_lt hn)]
  have hXV : 0 ≤ X * V := by
    dsimp [X]
    positivity
  have hcross : Y * U ≤ X * V := by
    dsimp [X, Y, U, V]
    have hk2 : 0 ≤ k ^ 2 - 1 := by nlinarith
    have ha2 : 0 ≤ (r + 1) ^ 2 := sq_nonneg _
    nlinarith [mul_nonneg hk2 ha2]
  have hlocal : X * V - Y * U ≤ X * V *
      (4 * (r + 1) ^ 2 / n ^ 2) := by
    dsimp [X, Y, U, V]
    exact paired_cross_relative_bound hk hn ha hsmall
  have hc : 0 ≤ 4 * r ^ 3 / n ^ 2 := by positivity
  have hinc := paired_cubic_increment hn hr
  change Y * U * (4 * r ^ 3 / n ^ 2) + (X * V - Y * U) ≤
    X * V * (4 * (r + 1) ^ 3 / n ^ 2)
  calc
    Y * U * (4 * r ^ 3 / n ^ 2) + (X * V - Y * U) ≤
      X * V * (4 * r ^ 3 / n ^ 2) + (X * V - Y * U) :=
        by simpa only [add_comm] using
          add_le_add_right (mul_le_mul_of_nonneg_right hcross hc) (X * V - Y * U)
    _ ≤ X * V * (4 * r ^ 3 / n ^ 2) +
        X * V * (4 * (r + 1) ^ 2 / n ^ 2) := by
      simpa only [add_comm] using
        add_le_add_left hlocal (X * V * (4 * r ^ 3 / n ^ 2))
    _ = X * V * (4 * r ^ 3 / n ^ 2 + 4 * (r + 1) ^ 2 / n ^ 2) := by ring
    _ ≤ X * V * (4 * (r + 1) ^ 3 / n ^ 2) :=
      mul_le_mul_of_nonneg_left hinc hXV

private lemma paired_cubic_large {n a : ℝ}
    (hn : 0 < n) (ha : 1 ≤ a) (hlarge : n < 2 * a) :
    1 ≤ 4 * a ^ 3 / n ^ 2 := by
  have hn2 : 0 < n ^ 2 := sq_pos_of_pos hn
  have hsquare : n ^ 2 < 4 * a ^ 2 := by
    have hleft : 0 < 2 * a - n := by linarith
    have hright : 0 < 2 * a + n := by linarith
    nlinarith [mul_pos hleft hright]
  have hcubic : a ^ 2 ≤ a ^ 3 := by
    have h := mul_nonneg (sq_nonneg a) (by linarith : 0 ≤ a - 1)
    nlinarith [h]
  apply (le_div_iff₀ hn2).2
  nlinarith

private lemma paired_coefficient_cross (K n r : ℕ) (hK : 0 < K) :
    ((K : ℝ) * ((n : ℝ) - (r + 1 : ℝ))) *
        ((K : ℝ) * ((n : ℝ) + (r + 1 : ℝ))) ≤
      ((K : ℝ) * (n : ℝ) + (r + 1 : ℝ)) *
        ((K : ℝ) * (n : ℝ) - (r + 1 : ℝ)) := by
  have hKone : (1 : ℝ) ≤ K := by
    exact_mod_cast (show 1 ≤ K by omega)
  have hs : 0 ≤ (K : ℝ) ^ 2 - 1 := by nlinarith
  have hsq : 0 ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := sq_nonneg _
  calc
    ((K : ℝ) * ((n : ℝ) - (r + 1 : ℝ))) *
        ((K : ℝ) * ((n : ℝ) + (r + 1 : ℝ))) ≤
      ((K : ℝ) * ((n : ℝ) - (r + 1 : ℝ))) *
        ((K : ℝ) * ((n : ℝ) + (r + 1 : ℝ))) +
        ((K : ℝ) ^ 2 - 1) * ((r + 1 : ℕ) : ℝ) ^ 2 :=
      le_add_of_nonneg_right (mul_nonneg hs hsq)
    _ = ((K : ℝ) * (n : ℝ) + (r + 1 : ℝ)) *
        ((K : ℝ) * (n : ℝ) - (r + 1 : ℝ)) := by
      push_cast
      ring

/-- Each mass to the left of the central plateau is no larger than the
corresponding mass to its right.  The comparison is exact and uniform in `K`. -/
lemma cycleBinomialMass_paired_le (K n r : ℕ) (hK : 0 < K)
    (hn : 0 < n) (hr : r < n) :
    cycleBinomialMass K n (n - 1 - r) ≤ cycleBinomialMass K n (n + r) := by
  induction r with
  | zero =>
      simpa using (cycleBinomialMass_central_eq K n hK hn).le
  | succ r ih =>
      have hr' : r < n := by omega
      have hra : r + 1 ≤ n := by omega
      have hKn : n ≤ K * n := by
        simpa using Nat.mul_le_mul_right n (show 1 ≤ K by omega)
      have hKna : r + 1 ≤ K * n := le_trans hra hKn
      have hlowindex : n - 1 - (r + 1) + 1 = n - 1 - r := by omega
      have hlowold : n - 1 - r = n - (r + 1) := by omega
      have hlowrem : cycleTrials K n - (n - 1 - (r + 1)) =
          K * n + (r + 1) := by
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
        rw [Nat.cast_sub hKna, Nat.cast_mul]
        push_cast
        ring
      have hKreal : (0 : ℝ) < K := Nat.cast_pos.mpr hK
      have hnreal : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hnma : 0 ≤ (n : ℝ) - (r + 1 : ℝ) := by
        have h : (r + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hra
        linarith
      have hA :
          ((K : ℝ) * (n : ℝ) + (r + 1 : ℝ)) *
              cycleBinomialMass K n (n - 1 - (r + 1)) =
            ((K : ℝ) * ((n : ℝ) - (r + 1 : ℝ))) *
              cycleBinomialMass K n (n - 1 - r) := by
        have hrec := cycleBinomialMass_succ_mul K n (n - 1 - (r + 1))
        rw [hlowindex, hlowrem] at hrec
        calc
          ((K : ℝ) * (n : ℝ) + (r + 1 : ℝ)) *
              cycleBinomialMass K n (n - 1 - (r + 1)) =
            ((K * n + (r + 1) : ℕ) : ℝ) *
              cycleBinomialMass K n (n - 1 - (r + 1)) := by
              push_cast
              ring
          _ = ((n - 1 - r : ℕ) : ℝ) * (K : ℝ) *
              cycleBinomialMass K n (n - 1 - r) := hrec.symm
          _ = ((K : ℝ) * ((n : ℝ) - (r + 1 : ℝ))) *
              cycleBinomialMass K n (n - 1 - r) := by rw [hlowcast]; ring
      have hB :
          ((K : ℝ) * ((n : ℝ) + (r + 1 : ℝ))) *
              cycleBinomialMass K n (n + (r + 1)) =
            ((K : ℝ) * (n : ℝ) - (r + 1 : ℝ)) *
              cycleBinomialMass K n (n + r) := by
        have hrec := cycleBinomialMass_succ_mul K n (n + r)
        rw [hhighrem] at hrec
        calc
          ((K : ℝ) * ((n : ℝ) + (r + 1 : ℝ))) *
              cycleBinomialMass K n (n + (r + 1)) =
            ((n + r + 1 : ℕ) : ℝ) * (K : ℝ) *
              cycleBinomialMass K n (n + r + 1) := by
              have hindex : n + (r + 1) = n + r + 1 := by omega
              rw [hindex]
              simp only [Nat.cast_add, Nat.cast_one]
              ring
          _ = ((K * n - (r + 1) : ℕ) : ℝ) *
              cycleBinomialMass K n (n + r) := hrec
          _ = ((K : ℝ) * (n : ℝ) - (r + 1 : ℝ)) *
              cycleBinomialMass K n (n + r) := by rw [hhighcast]
      have hXU : 0 <
          ((K : ℝ) * (n : ℝ) + (r + 1 : ℝ)) *
            ((K : ℝ) * ((n : ℝ) + (r + 1 : ℝ))) := by
        positivity
      have hYU : 0 ≤
          ((K : ℝ) * ((n : ℝ) - (r + 1 : ℝ))) *
            ((K : ℝ) * ((n : ℝ) + (r + 1 : ℝ))) := by
        positivity
      exact paired_mass_step hXU hYU hA hB
        (paired_coefficient_cross K n r hK) (ih hr')
        (cycleBinomialMass_nonneg K n (n + r))

/-- The paired mass deficit is controlled by a uniform cubic allowance.
This is the finite asymmetry estimate needed when the central window has
radius of order `√n`; the constant `4` is independent of `K`. -/
lemma cycleBinomialMass_paired_deficit_bound (K n r : ℕ) (hK : 0 < K)
    (hn : 0 < n) (hr : r < n) :
    cycleBinomialMass K n (n + r) -
        cycleBinomialMass K n (n - 1 - r) ≤
      cyclePairedCubicAllowance n r *
        cycleBinomialMass K n (n + r) := by
  induction r with
  | zero =>
      have hcenter := cycleBinomialMass_central_eq K n hK hn
      simp only [Nat.sub_zero, Nat.zero_add] at hcenter ⊢
      rw [hcenter]
      simp [cyclePairedCubicAllowance]
  | succ r ih =>
      have hr' : r < n := by omega
      have hApos := cycleBinomialMass_nonneg K n (n - 1 - (r + 1))
      have hBpos := cycleBinomialMass_nonneg K n (n + (r + 1))
      by_cases hsmall : 2 * (r + 1) ≤ n
      · have hra : r + 1 ≤ n := by omega
        have hKn : n ≤ K * n := by
          simpa using Nat.mul_le_mul_right n (show 1 ≤ K by omega)
        have hKna : r + 1 ≤ K * n := le_trans hra hKn
        have hlowindex : n - 1 - (r + 1) + 1 = n - 1 - r := by omega
        have hlowold : n - 1 - r = n - (r + 1) := by omega
        have hlowrem : cycleTrials K n - (n - 1 - (r + 1)) =
            K * n + (r + 1) := by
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
          rw [Nat.cast_sub hKna, Nat.cast_mul]
          push_cast
          ring
        have hKreal : (0 : ℝ) < K := Nat.cast_pos.mpr hK
        have hnreal : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hnma : 0 ≤ (n : ℝ) - (r + 1 : ℝ) := by
          have h : (r + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hra
          linarith
        have hA :
            ((K : ℝ) * (n : ℝ) + (r + 1 : ℝ)) *
                cycleBinomialMass K n (n - 1 - (r + 1)) =
              ((K : ℝ) * ((n : ℝ) - (r + 1 : ℝ))) *
                cycleBinomialMass K n (n - 1 - r) := by
          have hrec := cycleBinomialMass_succ_mul K n (n - 1 - (r + 1))
          rw [hlowindex, hlowrem] at hrec
          calc
            ((K : ℝ) * (n : ℝ) + (r + 1 : ℝ)) *
                cycleBinomialMass K n (n - 1 - (r + 1)) =
              ((K * n + (r + 1) : ℕ) : ℝ) *
                cycleBinomialMass K n (n - 1 - (r + 1)) := by
                push_cast
                ring
            _ = ((n - 1 - r : ℕ) : ℝ) * (K : ℝ) *
                cycleBinomialMass K n (n - 1 - r) := hrec.symm
            _ = ((K : ℝ) * ((n : ℝ) - (r + 1 : ℝ))) *
                cycleBinomialMass K n (n - 1 - r) := by rw [hlowcast]; ring
        have hB :
            ((K : ℝ) * ((n : ℝ) + (r + 1 : ℝ))) *
                cycleBinomialMass K n (n + (r + 1)) =
              ((K : ℝ) * (n : ℝ) - (r + 1 : ℝ)) *
                cycleBinomialMass K n (n + r) := by
          have hrec := cycleBinomialMass_succ_mul K n (n + r)
          rw [hhighrem] at hrec
          calc
            ((K : ℝ) * ((n : ℝ) + (r + 1 : ℝ))) *
                cycleBinomialMass K n (n + (r + 1)) =
              ((n + r + 1 : ℕ) : ℝ) * (K : ℝ) *
                cycleBinomialMass K n (n + r + 1) := by
                have hindex : n + (r + 1) = n + r + 1 := by omega
                rw [hindex]
                simp only [Nat.cast_add, Nat.cast_one]
                ring
            _ = ((K * n - (r + 1) : ℕ) : ℝ) *
                cycleBinomialMass K n (n + r) := hrec
            _ = ((K : ℝ) * (n : ℝ) - (r + 1 : ℝ)) *
                cycleBinomialMass K n (n + r) := by rw [hhighcast]
        have hXU : 0 <
            ((K : ℝ) * (n : ℝ) + (r + 1 : ℝ)) *
              ((K : ℝ) * ((n : ℝ) + (r + 1 : ℝ))) := by positivity
        have hYU : 0 ≤
            ((K : ℝ) * ((n : ℝ) - (r + 1 : ℝ))) *
              ((K : ℝ) * ((n : ℝ) + (r + 1 : ℝ))) := by positivity
        have hKone : (1 : ℝ) ≤ K := by
          exact_mod_cast (show 1 ≤ K by omega)
        have hsmallR : 2 * ((r : ℝ) + 1) ≤ (n : ℝ) := by
          have hcast : ((2 * (r + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast hsmall
          push_cast at hcast
          nlinarith
        have hcoef := paired_coefficient_allowance hKone hnreal
          (Nat.cast_nonneg r)
          (by convert hsmallR using 1 <;> ring)
        have hprev := ih hr'
        unfold cyclePairedCubicAllowance at hprev ⊢
        convert paired_deficit_step hXU hYU hA hB hprev
          (by convert hcoef using 1 <;> push_cast <;> ring)
          (cycleBinomialMass_nonneg K n (n + r)) using 1 <;> push_cast <;> ring
      · have hlarge : n < 2 * (r + 1) := by omega
        have hnreal : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have ha : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ r + 1 by omega)
        have hlargeR : (n : ℝ) < 2 * ((r + 1 : ℕ) : ℝ) := by
          exact_mod_cast hlarge
        have hallowance : 1 ≤ cyclePairedCubicAllowance n (r + 1) := by
          unfold cyclePairedCubicAllowance
          exact paired_cubic_large hnreal ha hlargeR
        have hbound :
            cycleBinomialMass K n (n + (r + 1)) -
                cycleBinomialMass K n (n - 1 - (r + 1)) ≤
              cycleBinomialMass K n (n + (r + 1)) := by linarith
        have hscaled := mul_le_mul_of_nonneg_right hallowance hBpos
        exact hbound.trans (by simpa using hscaled)

/-- Absolute form of the paired asymmetry estimate. -/
lemma cycleBinomialMass_paired_abs_bound (K n r : ℕ) (hK : 0 < K)
    (hn : 0 < n) (hr : r < n) :
    |cycleBinomialMass K n (n + r) -
        cycleBinomialMass K n (n - 1 - r)| ≤
      cyclePairedCubicAllowance n r *
        cycleBinomialMass K n (n + r) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (cycleBinomialMass_paired_le K n r hK hn hr))]
  exact cycleBinomialMass_paired_deficit_bound K n r hK hn hr

end

end GinibreProducts
