import GinibreProducts.Estimates.BinomialCDF
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
A finite second-moment bound for the tails of the cycle binomial law.
-/

set_option autoImplicit false

namespace GinibreProducts

noncomputable section

open Finset

private def binomialWeight (t : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (t.choose j : ℝ) * p ^ j * (1 - p) ^ (t - j)

private lemma binomialWeight_sum (t : ℕ) (p : ℝ) :
    (∑ j ∈ range (t + 1), binomialWeight t p j) = 1 := by
  calc
    (∑ j ∈ range (t + 1), binomialWeight t p j) =
        ∑ j ∈ range (t + 1), p ^ j * (1 - p) ^ (t - j) * (t.choose j : ℝ) := by
          apply Finset.sum_congr rfl
          intro j hj
          dsimp [binomialWeight]
          ring
    _ = (p + (1 - p)) ^ t := (add_pow p (1 - p) t).symm
    _ = 1 := by
          have hp : p + (1 - p) = 1 := by ring
          rw [hp, one_pow]

private lemma binomialWeight_shift (t j : ℕ) (p : ℝ) :
    ((j + 1 : ℕ) : ℝ) * binomialWeight (t + 1) p (j + 1) =
      ((t + 1 : ℕ) : ℝ) * p * binomialWeight t p j := by
  have hnat : (j + 1) * (t + 1).choose (j + 1) =
      (t + 1) * t.choose j := by
    simpa [mul_comm] using (Nat.add_one_mul_choose_eq t j).symm
  have hchoose : ((j + 1 : ℕ) : ℝ) * ((t + 1).choose (j + 1) : ℝ) =
      ((t + 1 : ℕ) : ℝ) * (t.choose j : ℝ) := by
    exact_mod_cast hnat
  unfold binomialWeight
  rw [show t + 1 - (j + 1) = t - j by omega, pow_succ]
  calc
    _ = (((j + 1 : ℕ) : ℝ) * ((t + 1).choose (j + 1) : ℝ)) *
        (p ^ j * p) * (1 - p) ^ (t - j) := by ring
    _ = ((t + 1 : ℕ) : ℝ) * p *
        ((t.choose j : ℝ) * p ^ j * (1 - p) ^ (t - j)) := by
          rw [hchoose]
          ring

private lemma binomialWeight_weighted_shift (t : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    (∑ j ∈ range (t + 2), (j : ℝ) * binomialWeight (t + 1) p j * f (j - 1)) =
      ((t + 1 : ℕ) : ℝ) * p *
        (∑ j ∈ range (t + 1), binomialWeight t p j * f j) := by
  calc
    (∑ j ∈ range (t + 2), (j : ℝ) * binomialWeight (t + 1) p j * f (j - 1)) =
        ∑ j ∈ range (t + 1),
          (((j + 1 : ℕ) : ℝ) * binomialWeight (t + 1) p (j + 1)) * f j := by
            rw [Finset.sum_range_succ']
            simp only [Nat.cast_zero, zero_mul, add_zero,
              Nat.add_one_sub_one]
    _ = ∑ j ∈ range (t + 1),
          (((t + 1 : ℕ) : ℝ) * p) * (binomialWeight t p j * f j) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [binomialWeight_shift]
            ring
    _ = ((t + 1 : ℕ) : ℝ) * p *
          (∑ j ∈ range (t + 1), binomialWeight t p j * f j) := by
            rw [Finset.mul_sum]

/-- Exact first moment of the finite algebraic binomial masses. -/
private lemma binomialWeight_mean (t : ℕ) (p : ℝ) :
    (∑ j ∈ range (t + 1), (j : ℝ) * binomialWeight t p j) = (t : ℝ) * p := by
  cases t with
  | zero => simp [binomialWeight]
  | succ t =>
      have h := binomialWeight_weighted_shift t p (fun _ => (1 : ℝ))
      simpa [binomialWeight_sum] using h

/-- Exact second factorial moment of the finite algebraic masses. -/
private lemma binomialWeight_second_factorial (t : ℕ) (p : ℝ) :
    (∑ j ∈ range (t + 1),
      (j : ℝ) * ((j - 1 : ℕ) : ℝ) * binomialWeight t p j) =
      (t : ℝ) * ((t - 1 : ℕ) : ℝ) * p ^ 2 := by
  cases t with
  | zero => simp [binomialWeight]
  | succ t =>
      have h := binomialWeight_weighted_shift t p (fun j => (j : ℝ))
      have hmean := binomialWeight_mean t p
      calc
        (∑ j ∈ range (t + 1 + 1),
            (j : ℝ) * ((j - 1 : ℕ) : ℝ) * binomialWeight (t + 1) p j) =
          (∑ j ∈ range (t + 2),
            (j : ℝ) * binomialWeight (t + 1) p j * ((j - 1 : ℕ) : ℝ)) := by
              apply Finset.sum_congr rfl
              intro j hj
              ring
        _ = ((t + 1 : ℕ) : ℝ) * p *
              (∑ j ∈ range (t + 1), binomialWeight t p j * (j : ℝ)) := h
        _ = ((t + 1 : ℕ) : ℝ) * (t : ℝ) * p ^ 2 := by
              have hsum : (∑ j ∈ range (t + 1),
                  binomialWeight t p j * (j : ℝ)) = (t : ℝ) * p := by
                simpa only [mul_comm] using hmean
              rw [hsum]
              ring

/-- Exact second raw moment, valid even for zero trials. -/
private lemma binomialWeight_square (t : ℕ) (p : ℝ) :
    (∑ j ∈ range (t + 1), (j : ℝ) ^ 2 * binomialWeight t p j) =
      (t : ℝ) * ((t - 1 : ℕ) : ℝ) * p ^ 2 + (t : ℝ) * p := by
  calc
    (∑ j ∈ range (t + 1), (j : ℝ) ^ 2 * binomialWeight t p j) =
        ∑ j ∈ range (t + 1),
          ((j : ℝ) * ((j - 1 : ℕ) : ℝ) * binomialWeight t p j +
            (j : ℝ) * binomialWeight t p j) := by
          apply Finset.sum_congr rfl
          intro j hj
          cases j with
          | zero => simp
          | succ j =>
              simp only [Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one]
              ring
    _ = (∑ j ∈ range (t + 1),
          (j : ℝ) * ((j - 1 : ℕ) : ℝ) * binomialWeight t p j) +
          (∑ j ∈ range (t + 1), (j : ℝ) * binomialWeight t p j) := by
            rw [Finset.sum_add_distrib]
    _ = (t : ℝ) * ((t - 1 : ℕ) : ℝ) * p ^ 2 + (t : ℝ) * p := by
          rw [binomialWeight_second_factorial, binomialWeight_mean]

/-- Every quadratic deviation has an exact finite-sum formula. -/
private lemma binomialWeight_centered_second (t : ℕ) (p c : ℝ) :
    (∑ j ∈ range (t + 1), ((j : ℝ) - c) ^ 2 * binomialWeight t p j) =
      (t : ℝ) * ((t - 1 : ℕ) : ℝ) * p ^ 2 + (t : ℝ) * p -
        2 * c * ((t : ℝ) * p) + c ^ 2 := by
  calc
    (∑ j ∈ range (t + 1), ((j : ℝ) - c) ^ 2 * binomialWeight t p j) =
        ∑ j ∈ range (t + 1),
          ((j : ℝ) ^ 2 * binomialWeight t p j -
            (2 * c) * ((j : ℝ) * binomialWeight t p j) +
            c ^ 2 * binomialWeight t p j) := by
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = (∑ j ∈ range (t + 1), (j : ℝ) ^ 2 * binomialWeight t p j) -
          (2 * c) * (∑ j ∈ range (t + 1), (j : ℝ) * binomialWeight t p j) +
          c ^ 2 * (∑ j ∈ range (t + 1), binomialWeight t p j) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
            rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = (t : ℝ) * ((t - 1 : ℕ) : ℝ) * p ^ 2 + (t : ℝ) * p -
          2 * c * ((t : ℝ) * p) + c ^ 2 := by
            rw [binomialWeight_square, binomialWeight_mean,
              binomialWeight_sum]
            ring

/-- The deviation from the integer threshold `n` has a uniform quadratic
moment bound, including every growing factor count `K`. -/
private lemma cycleBinomialMass_centered_at_n_le (K n : ℕ)
    (hK : 0 < K) (hn : 0 < n) :
    (∑ j ∈ range (cycleTrials K n + 1),
      ((j : ℝ) - (n : ℝ)) ^ 2 * cycleBinomialMass K n j) ≤ (n : ℝ) := by
  let p : ℝ := (cycleSuccessProb K : unitInterval)
  have hp : p = 1 / (K + 1 : ℝ) := cycleSuccessProb_coe K
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hphalf : 2 * p ≤ 1 := by
    rw [hp]
    have hden : (0 : ℝ) < K + 1 := by positivity
    have hKreal : (1 : ℝ) ≤ K := by
      exact_mod_cast (show 1 ≤ K by omega)
    have h := (div_le_iff₀ hden).2
      (show (2 : ℝ) ≤ 1 * (K + 1 : ℝ) by linarith)
    simpa [div_eq_mul_inv] using h
  have hTtwo : 2 ≤ (K + 1) * n := by
    calc
      2 = 2 * 1 := by omega
      _ ≤ (K + 1) * n := Nat.mul_le_mul (by omega) (by omega)
  have hTpos : 1 ≤ cycleTrials K n := by
    unfold cycleTrials
    omega
  have hTreal : (cycleTrials K n : ℝ) = ((K : ℝ) + 1) * (n : ℝ) - 1 := by
    unfold cycleTrials
    rw [Nat.cast_sub (by omega : 1 ≤ (K + 1) * n), Nat.cast_mul]
    push_cast
    ring
  have hpmean : (cycleTrials K n : ℝ) * p = (n : ℝ) - p := by
    rw [hTreal, hp]
    have hden : ((K : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hden]
  have hsum := binomialWeight_centered_second
    (cycleTrials K n) p (n : ℝ)
  have hcenter :
      (∑ j ∈ range (cycleTrials K n + 1),
        ((j : ℝ) - (n : ℝ)) ^ 2 * cycleBinomialMass K n j) =
        (cycleTrials K n : ℝ) * ((cycleTrials K n - 1 : ℕ) : ℝ) * p ^ 2 +
          (cycleTrials K n : ℝ) * p -
          2 * (n : ℝ) * ((cycleTrials K n : ℝ) * p) + (n : ℝ) ^ 2 := by
    simpa only [cycleBinomialMass, binomialWeight, p] using hsum
  have hTminusP : ((cycleTrials K n - 1 : ℕ) : ℝ) * p =
      (n : ℝ) - 2 * p := by
    rw [Nat.cast_sub hTpos]
    push_cast
    nlinarith [hpmean]
  have hfirst : (cycleTrials K n : ℝ) *
      ((cycleTrials K n - 1 : ℕ) : ℝ) * p ^ 2 =
      ((n : ℝ) - p) * ((n : ℝ) - 2 * p) := by
    calc
      _ = ((cycleTrials K n : ℝ) * p) *
            (((cycleTrials K n - 1 : ℕ) : ℝ) * p) := by ring
      _ = ((n : ℝ) - p) * ((n : ℝ) - 2 * p) := by
            rw [hpmean, hTminusP]
  rw [hcenter, hfirst, hpmean]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnonneg : 0 ≤ p * (1 - 2 * p) :=
    mul_nonneg hp0 (by linarith)
  have hnp : 0 ≤ (n : ℝ) * p := mul_nonneg hn0 hp0
  nlinarith [hnonneg, hnp]

/-- The two tails are bounded by their contribution to the second moment. -/
lemma cycleBinomialMass_interval_tails_le {K n R : ℕ}
    (hK : 0 < K) (hn : 0 < n) :
    (∑ j ∈ range (n - 1 - R), cycleBinomialMass K n j) +
      (∑ j ∈ Ico (n + R + 1) (cycleTrials K n + 1), cycleBinomialMass K n j) ≤
      (n : ℝ) / (((R + 1 : ℕ) : ℝ) ^ 2) := by
  let left := range (n - 1 - R)
  let right := Ico (n + R + 1) (cycleTrials K n + 1)
  have hdisj : Disjoint left right := Finset.disjoint_left.mpr (by
    intro j hjL hjR
    simp only [left, right, mem_range, mem_Ico] at hjL hjR
    omega)
  have hsupport : n ≤ cycleTrials K n + 1 := by
    have hmul := Nat.mul_le_mul_right n (Nat.succ_le_succ (Nat.zero_le K))
    simp only [Nat.succ_eq_add_one] at hmul
    unfold cycleTrials
    omega
  have hsubset : left ∪ right ⊆ range (cycleTrials K n + 1) := by
    intro j hj
    simp only [left, right, mem_union, mem_range, mem_Ico] at hj ⊢
    omega
  have hfar (j : ℕ) (hj : j ∈ left ∪ right) :
      (((R + 1 : ℕ) : ℝ) ^ 2) ≤ ((j : ℝ) - (n : ℝ)) ^ 2 := by
    simp only [left, right, mem_union, mem_range, mem_Ico] at hj
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((R + 1 : ℕ) : ℝ))]
    rcases hj with hj | ⟨hj, _⟩
    · have hj' : j + R + 1 ≤ n := by omega
      have hjr : (j : ℝ) + (R : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hj'
      rw [abs_of_nonpos (by linarith : (j : ℝ) - (n : ℝ) ≤ 0)]
      push_cast
      linarith
    · have hjr : (n : ℝ) + (R : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj
      rw [abs_of_nonneg (by linarith : 0 ≤ (j : ℝ) - (n : ℝ))]
      push_cast
      linarith
  change (∑ j ∈ left, cycleBinomialMass K n j) +
    (∑ j ∈ right, cycleBinomialMass K n j) ≤ _
  rw [← sum_union hdisj, le_div_iff₀ (by positivity), sum_mul]
  calc
    _ ≤ ∑ j ∈ left ∪ right, ((j : ℝ) - (n : ℝ)) ^ 2 * cycleBinomialMass K n j :=
      sum_le_sum fun j hj => by
        rw [mul_comm (cycleBinomialMass K n j)]
        exact mul_le_mul_of_nonneg_right (hfar j hj) (cycleBinomialMass_nonneg K n j)
    _ ≤ ∑ j ∈ range (cycleTrials K n + 1),
        ((j : ℝ) - (n : ℝ)) ^ 2 * cycleBinomialMass K n j :=
      sum_le_sum_of_subset_of_nonneg hsubset fun j _ _ =>
        mul_nonneg (sq_nonneg _) (cycleBinomialMass_nonneg K n j)
    _ ≤ (n : ℝ) := cycleBinomialMass_centered_at_n_le K n hK hn

end

end GinibreProducts
