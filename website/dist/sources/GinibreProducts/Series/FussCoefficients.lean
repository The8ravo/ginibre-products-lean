import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

section

/-!
# Formal Fuss--Catalan series

This file constructs, by well-founded recursion on the coefficient index, the
unique formal series `F = 1 + X * F^(K+1)`.  It proves the coefficient recurrence
without assuming a binomial coefficient formula.  Identifying the coefficients
with `choose ((K+1)*n) n / (K*n+1)` remains a separate obligation.
-/

noncomputable section

namespace GinibreProducts

open PowerSeries

/-- Powers agree through degree `n` whenever their inputs do. -/
theorem powerSeries_coeff_pow_congr {R : Type*} [Semiring R]
    {f g : PowerSeries R} (n k : ℕ)
    (h : ∀ i ≤ n, coeff i f = coeff i g) :
    coeff n (f ^ k) = coeff n (g ^ k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [pow_succ, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain rfl : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    rw [ih p.1 (fun i hi => h i (hi.trans (Nat.le_add_right _ _))),
      h p.2 (Nat.le_add_left _ _)]

/-- Recursively defined nonnegative Fuss--Catalan coefficients.  Only previously
constructed coefficients occur in the defining right-hand side. -/
def fussCatalanCoefficient (K : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => coeff n
      ((PowerSeries.mk fun i =>
        if _h : i < n + 1 then fussCatalanCoefficient K i else 0) ^ (K + 1))
termination_by n => n

/-- The formal series determined by the Fuss--Catalan tree equation. -/
def fussCatalanSeries (K : ℕ) : PowerSeries ℕ :=
  PowerSeries.mk (fussCatalanCoefficient K)

@[simp] theorem coeff_fussCatalanSeries (K n : ℕ) :
    coeff n (fussCatalanSeries K) = fussCatalanCoefficient K n := by
  simp [fussCatalanSeries]

@[simp] theorem fussCatalanCoefficient_zero (K : ℕ) :
    fussCatalanCoefficient K 0 = 1 := by
  rw [fussCatalanCoefficient]

/-- Coefficient form of the defining equation. -/
theorem fussCatalanCoefficient_succ (K n : ℕ) :
    fussCatalanCoefficient K (n + 1) =
      coeff n (fussCatalanSeries K ^ (K + 1)) := by
  rw [fussCatalanCoefficient]
  apply powerSeries_coeff_pow_congr
  intro i hi
  simp only [coeff_mk, coeff_fussCatalanSeries]
  simp [Nat.lt_succ_of_le hi]

@[simp] theorem constantCoeff_fussCatalanSeries (K : ℕ) :
    constantCoeff (fussCatalanSeries K) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp

/-- Existence of the formal solution for every nonnegative integer `K`. -/
theorem fussCatalanSeries_equation (K : ℕ) :
    fussCatalanSeries K = 1 + X * fussCatalanSeries K ^ (K + 1) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp
  | succ n =>
    simp only [coeff_fussCatalanSeries, map_add, coeff_one,
      Nat.succ_ne_zero, if_false, zero_add, coeff_succ_X_mul]
    exact fussCatalanCoefficient_succ K n

/-- The tree equation determines every coefficient over any semiring. -/
theorem fussCatalanSeries_equation_unique {R : Type*} [Semiring R]
    (K : ℕ) {f g : PowerSeries R}
    (hf : f = 1 + X * f ^ (K + 1))
    (hg : g = 1 + X * g ^ (K + 1)) : f = g := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have hf₀ := congrArg (coeff 0) hf
      have hg₀ := congrArg (coeff 0) hg
      simp only [map_add, coeff_zero_one, coeff_zero_X_mul, add_zero] at hf₀ hg₀
      exact hf₀.trans hg₀.symm
    | succ n =>
      have hfₙ := congrArg (coeff (n + 1)) hf
      have hgₙ := congrArg (coeff (n + 1)) hg
      simp only [map_add, coeff_one, Nat.succ_ne_zero, if_false, zero_add,
        coeff_succ_X_mul] at hfₙ hgₙ
      rw [hfₙ, hgₙ]
      apply powerSeries_coeff_pow_congr
      intro i hi
      exact ih i (Nat.lt_succ_of_le hi)

/-- Existence and uniqueness, with no hypothesis about coefficient formulas. -/
theorem existsUnique_fussCatalanSeries (K : ℕ) :
    ∃! f : PowerSeries ℕ, f = 1 + X * f ^ (K + 1) := by
  exact ⟨fussCatalanSeries K, fussCatalanSeries_equation K,
    fun f hf => fussCatalanSeries_equation_unique K hf (fussCatalanSeries_equation K)⟩

/-- The construction agrees with mathlib's ordinary Catalan series at `K=1`. -/
theorem fussCatalanSeries_one : fussCatalanSeries 1 = PowerSeries.catalanSeries := by
  apply fussCatalanSeries_equation_unique 1 (fussCatalanSeries_equation 1)
  simpa [mul_comm, add_comm] using PowerSeries.catalanSeries_sq_mul_X_add_one.symm

@[simp] theorem fussCatalanCoefficient_one (n : ℕ) :
    fussCatalanCoefficient 1 n = catalan n := by
  simpa only [coeff_fussCatalanSeries, PowerSeries.catalanSeries_coeff] using
    congrArg (coeff n) fussCatalanSeries_one

/-- Scalar extension of the constructed series to any coefficient semiring. -/
def fussCatalanSeriesOver (R : Type*) [Semiring R] (K : ℕ) : PowerSeries R :=
  PowerSeries.map (Nat.castRingHom R) (fussCatalanSeries K)

@[simp] theorem coeff_fussCatalanSeriesOver (R : Type*) [Semiring R] (K n : ℕ) :
    coeff n (fussCatalanSeriesOver R K) = (fussCatalanCoefficient K n : R) := by
  simp [fussCatalanSeriesOver]

theorem fussCatalanSeriesOver_equation (R : Type*) [Semiring R] (K : ℕ) :
    fussCatalanSeriesOver R K = 1 + X * fussCatalanSeriesOver R K ^ (K + 1) := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom R)) (fussCatalanSeries_equation K)
  simpa [fussCatalanSeriesOver] using h

end GinibreProducts

end

section

/-!
# Closed Fuss--Catalan coefficients

The coefficients of powers of the already constructed formal series are
computed by a two-index induction.  The fixed-point equation supplies the
coefficient recurrence, and Pascal's identity supplies the matching binomial
recurrence.  No coefficient formula is assumed in defining the series.
-/

set_option autoImplicit false

namespace GinibreProducts
noncomputable section
open PowerSeries

/-- The fixed-point equation yields a recurrence which lowers the coefficient
index, or lowers the exponent at the same coefficient index. -/
lemma coeff_fussCatalanSeries_pow_recurrence (K m ν : ℕ) :
    coeff (m + 1) (fussCatalanSeries K ^ (ν + 1)) =
      coeff (m + 1) (fussCatalanSeries K ^ ν) +
        coeff m (fussCatalanSeries K ^ (ν + (K + 1))) := by
  have hseries : fussCatalanSeries K ^ (ν + 1) =
      fussCatalanSeries K ^ ν + X * fussCatalanSeries K ^ (ν + (K + 1)) := by
    conv_lhs => rw [pow_succ]; arg 2; rw [fussCatalanSeries_equation K]
    rw [pow_add]
    ring
  rw [hseries, map_add, coeff_succ_X_mul]

/-- Denominator-free closed formula for every power of the natural-coefficient
Fuss--Catalan series.  It also holds for exponent zero and for `K=0`. -/
theorem coeff_fussCatalanSeries_pow_weighted (K m ν : ℕ) :
    ((K + 1) * m + ν) * coeff m (fussCatalanSeries K ^ ν) =
      ν * Nat.choose ((K + 1) * m + ν) m := by
  induction m generalizing ν with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ m ihm =>
    induction ν with
    | zero => simp [coeff_one]
    | succ ν ihν =>
      let A := (K + 1) * (m + 1) + ν
      have hA : 0 < A := by dsimp [A]; positivity
      have hindex : (K + 1) * m + (ν + (K + 1)) = A := by dsimp [A]; ring
      have hlo : A * coeff m (fussCatalanSeries K ^ (ν + (K + 1))) =
          (ν + (K + 1)) * Nat.choose A m := by
        simpa only [hindex] using ihm (ν + (K + 1))
      have hsame : A * coeff (m + 1) (fussCatalanSeries K ^ ν) =
          ν * Nat.choose A (m + 1) := ihν
      have hbin : (A + 1) * Nat.choose A m =
          (m + 1) * (Nat.choose A m + Nat.choose A (m + 1)) := by
        simpa [Nat.choose_succ_succ', mul_comm] using Nat.add_one_mul_choose_eq A m
      change (A + 1) * coeff (m + 1) (fussCatalanSeries K ^ (ν + 1)) =
        (ν + 1) * Nat.choose (A + 1) (m + 1)
      apply Nat.eq_of_mul_eq_mul_left hA
      rw [coeff_fussCatalanSeries_pow_recurrence, Nat.choose_succ_succ']
      dsimp only [A] at hsame hlo hbin ⊢
      linear_combination ((K + 1) * (m + 1) + ν + 1) * (hsame + hlo) + (K + 1) * hbin

/-- The usual denominator-free Fuss--Catalan identity for the series itself. -/
theorem fussCatalanCoefficient_weighted (K m : ℕ) :
    (K * m + 1) * fussCatalanCoefficient K m = Nat.choose ((K + 1) * m) m := by
  have h := coeff_fussCatalanSeries_pow_weighted K m 1
  simp only [pow_one, coeff_fussCatalanSeries, one_mul] at h
  have hchoose := Nat.choose_mul_succ_eq ((K + 1) * m) m
  rw [show (K + 1) * m + 1 - m = K * m + 1 by rw [Nat.add_mul]; omega] at hchoose
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (K + 1) * m + 1)
  linear_combination (K * m + 1) * h - hchoose

/-- The conventional Fuss--Catalan binomial formula, with exact natural division. -/
theorem fussCatalanCoefficient_closed (K m : ℕ) :
    fussCatalanCoefficient K m = Nat.choose ((K + 1) * m) m / (K * m + 1) :=
  Nat.eq_div_of_mul_eq_right (by positivity : K * m + 1 ≠ 0)
    (fussCatalanCoefficient_weighted K m)

/-- Scalar extension preserves coefficients of every power. -/
lemma coeff_fussCatalanSeriesOver_pow (R : Type*) [Semiring R] (K m ν : ℕ) :
    coeff m (fussCatalanSeriesOver R K ^ ν) =
      ((coeff m (fussCatalanSeries K ^ ν) : ℕ) : R) := by
  unfold fussCatalanSeriesOver
  rw [← map_pow, coeff_map]
  rfl

/-- The power coefficient identity over any semiring, including `ℚ` and `ℝ`. -/
theorem coeff_fussCatalanSeriesOver_pow_weighted (R : Type*) [Semiring R] (K m ν : ℕ) :
    (((K + 1) * m + ν : ℕ) : R) * coeff m (fussCatalanSeriesOver R K ^ ν) =
      (ν : R) * (Nat.choose ((K + 1) * m + ν) m : R) := by
  rw [coeff_fussCatalanSeriesOver_pow]
  simpa only [Nat.cast_mul] using
    congrArg (fun n : ℕ => (n : R)) (coeff_fussCatalanSeries_pow_weighted K m ν)

/-- Closed formula for positive powers over a characteristic-zero field. -/
theorem coeff_fussCatalanSeriesOver_pow_closed (R : Type*) [Field R] [CharZero R]
    (K m ν : ℕ) (hν : 0 < ν) :
    coeff m (fussCatalanSeriesOver R K ^ ν) =
      (ν : R) * (Nat.choose ((K + 1) * m + ν) m : R) /
        (((K + 1) * m + ν : ℕ) : R) := by
  have hd : (((K + 1) * m + ν : ℕ) : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  exact (eq_div_iff hd).2 (by
    simpa only [mul_comm] using coeff_fussCatalanSeriesOver_pow_weighted R K m ν)

end
end GinibreProducts

end
