import Mathlib.RingTheory.PowerSeries.Catalan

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
    apply Finset.sum_congr rfl
    intro p hp
    have hp' : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    have h₁ : p.1 ≤ n := hp' ▸ Nat.le_add_right p.1 p.2
    have h₂ : p.2 ≤ n := hp' ▸ Nat.le_add_left p.2 p.1
    rw [ih p.1 (fun i hi => h i (le_trans hi h₁)), h p.2 h₂]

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

/-- The recurrence is the `(K+1)`-fold Cauchy convolution. -/
theorem fussCatalanCoefficient_succ_convolution (K n : ℕ) :
    fussCatalanCoefficient K (n + 1) =
      ∑ l ∈ Finset.finsuppAntidiag (Finset.range (K + 1)) n,
        ∏ i ∈ Finset.range (K + 1), fussCatalanCoefficient K (l i) := by
  rw [fussCatalanCoefficient_succ, coeff_pow]
  simp only [coeff_fussCatalanSeries]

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

/-- Existence and uniqueness holds after scalar extension, in particular over
`ℚ`, `ℝ`, and `ℂ`. -/
theorem existsUnique_fussCatalanSeriesOver (R : Type*) [Semiring R] (K : ℕ) :
    ∃! f : PowerSeries R, f = 1 + X * f ^ (K + 1) := by
  exact ⟨fussCatalanSeriesOver R K, fussCatalanSeriesOver_equation R K,
    fun f hf => fussCatalanSeries_equation_unique K hf (fussCatalanSeriesOver_equation R K)⟩
end GinibreProducts


