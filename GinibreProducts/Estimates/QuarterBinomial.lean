import GinibreProducts.Estimates.Convolution

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elementary rational coefficients for the quarter-power series.  The
comparison with the lattice singularity uses only a fourth-power polynomial
inequality, so its constant is absolute and independent of every graph size. -/

set_option autoImplicit false

namespace GinibreProducts

noncomputable section

/-- Coefficients of `(1-z)^(-1/4)`, defined without Gamma functions. -/
def quarterBinomialCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => quarterBinomialCoeff n *
      (4 * (n : ℝ) + 1) / (4 * ((n : ℝ) + 1))

@[simp] theorem quarterBinomialCoeff_zero : quarterBinomialCoeff 0 = 1 := rfl

theorem quarterBinomialCoeff_succ (n : ℕ) :
    quarterBinomialCoeff (n + 1) = quarterBinomialCoeff n *
      (4 * (n : ℝ) + 1) / (4 * ((n : ℝ) + 1)) := rfl

theorem quarterBinomialCoeff_pos (n : ℕ) : 0 < quarterBinomialCoeff n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [quarterBinomialCoeff_succ]
    positivity

theorem quarterBinomialCoeff_one : quarterBinomialCoeff 1 = 1 / 4 := by
  norm_num [quarterBinomialCoeff_succ]

/-- The exact fourth-power comparison that drives the uniform estimate. -/
private theorem quarter_polynomial_bound (x : ℝ) (hx : 0 ≤ x) :
    256 * x ^ 3 * (x + 1) ≤ (4 * x + 1) ^ 4 := by
  nlinarith [sq_nonneg x]

/-- An elementary lower bound on the quarter-binomial coefficients.
The shift to `n ≥ 1` gives an exact rational base case. -/
theorem quarterBinomialCoeff_fourth_lower (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ 256 * quarterBinomialCoeff n ^ 4 * (n : ℝ) ^ 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction m with
  | zero => norm_num [quarterBinomialCoeff_one]
  | succ m ih =>
    let x : ℝ := (m + 1 : ℕ)
    have hx : 0 ≤ x := by positivity
    have hxp : 0 < x + 1 := by positivity
    have hp := quarter_polynomial_bound x hx
    have ha : 0 ≤ quarterBinomialCoeff (m + 1) ^ 4 := by positivity
    have hmain :
        256 * quarterBinomialCoeff (m + 1) ^ 4 * x ^ 3 ≤
          quarterBinomialCoeff (m + 1) ^ 4 * (4 * x + 1) ^ 4 / (x + 1) := by
      apply (le_div_iff₀ hxp).2
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hp)]
    have hstep :
        quarterBinomialCoeff (m + 1) ^ 4 * (4 * x + 1) ^ 4 / (x + 1) =
          256 * quarterBinomialCoeff (m + 2) ^ 4 * (x + 1) ^ 3 := by
      rw [show m + 2 = (m + 1) + 1 by omega,
        quarterBinomialCoeff_succ (m + 1)]
      change quarterBinomialCoeff (m + 1) ^ 4 * (4 * x + 1) ^ 4 / (x + 1) =
        256 * (quarterBinomialCoeff (m + 1) * (4 * x + 1) /
          (4 * (x + 1))) ^ 4 * (x + 1) ^ 3
      field_simp [hxp.ne'] <;> ring
    have hcast : ((m + 2 : ℕ) : ℝ) = x + 1 := by
      dsimp [x]
      push_cast
      ring
    rw [hcast]
    exact (ih (by omega)).trans (hmain.trans_eq hstep)

/-- The manuscript's singular side kernel is bounded by four times the
quarter-binomial coefficient.  No Gamma or fixed-index asymptotic enters. -/
theorem singularSideWeight_le_four_quarterBinomialCoeff (n : ℕ) :
    singularSideWeight n ≤ 4 * quarterBinomialCoeff n := by
  by_cases hn : n = 0
  · subst n
    norm_num [singularSideWeight]
  · have hnp : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hreal : 0 < (n : ℝ) := by exact_mod_cast hnp
    have hfour := quarterBinomialCoeff_fourth_lower n hnp
    have ha : 0 ≤ quarterBinomialCoeff n := (quarterBinomialCoeff_pos n).le
    have hw : 0 ≤ singularSideWeight n := (singularSideWeight_pos n).le
    have hpow : singularSideWeight n ^ 4 = ((n : ℝ) + 1) ^ (-3 : ℝ) := by
      unfold singularSideWeight
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hshift : ((n : ℝ) + 1) ^ (-3 : ℝ) ≤ (n : ℝ) ^ (-3 : ℝ) := by
      exact Real.rpow_le_rpow_of_nonpos hreal (by linarith) (by norm_num)
    have hdiv : (n : ℝ) ^ (-3 : ℝ) ≤ (4 * quarterBinomialCoeff n) ^ 4 := by
      rw [Real.rpow_neg (by positivity)]
      have hn3 : 0 < (n : ℝ) ^ 3 := pow_pos hreal _
      rw [inv_eq_one_div]
      simp only [Real.rpow_ofNat]
      apply (div_le_iff₀ hn3).2
      push_cast
      nlinarith [hfour]
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
      (hpow ▸ hshift.trans hdiv)

/-- The exact coefficient of `(1-z)^(-s/4)`.  The binomial ring definition
is the ascending rational product divided by `n!`. -/
def generalizedQuarterCoeff (s n : ℕ) : ℝ :=
  Ring.multichoose ((s : ℝ) / 4) n

@[simp] theorem generalizedQuarterCoeff_zero (s : ℕ) :
    generalizedQuarterCoeff s 0 = 1 := by
  simp [generalizedQuarterCoeff, Ring.multichoose_zero_right]

@[simp] theorem generalizedQuarterCoeff_zero_exponent (n : ℕ) :
    generalizedQuarterCoeff 0 n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    simp [generalizedQuarterCoeff, Ring.multichoose_zero_succ]

/-- A formal series representing the same coefficients.  This gives the
finite Vandermonde identity without any analytic convergence argument. -/
def generalizedQuarterSeries (s : ℕ) : PowerSeries ℝ :=
  PowerSeries.rescale (-1 : ℝ)
    (PowerSeries.binomialSeries ℝ (-((s : ℝ) / 4)))

theorem generalizedQuarterSeries_add (s t : ℕ) :
    generalizedQuarterSeries (s + t) =
      generalizedQuarterSeries s * generalizedQuarterSeries t := by
  have harg : -(((s + t : ℕ) : ℝ) / 4) =
      -((s : ℝ) / 4) + -((t : ℝ) / 4) := by
    push_cast
    ring
  simp only [generalizedQuarterSeries]
  rw [harg, PowerSeries.binomialSeries_add]
  exact map_mul (PowerSeries.rescale (-1 : ℝ)) _ _

/-- The sign in the binomial series is canceled by replacing `z` with `-z`. -/
theorem generalizedQuarterSeries_coeff (s n : ℕ) :
    PowerSeries.coeff n (generalizedQuarterSeries s) =
      generalizedQuarterCoeff s n := by
  simp only [generalizedQuarterSeries, PowerSeries.coeff_rescale,
    PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one,
    generalizedQuarterCoeff]
  rw [Ring.choose_neg']
  simp only [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]
  rw [← mul_assoc, ← mul_pow]
  norm_num

/-- Chu–Vandermonde, in the range form used by the finite face convolution. -/
theorem generalizedQuarterCoeff_add (s t n : ℕ) :
    generalizedQuarterCoeff (s + t) n =
      ∑ i ∈ Finset.range (n + 1),
        generalizedQuarterCoeff s i * generalizedQuarterCoeff t (n - i) := by
  rw [← generalizedQuarterSeries_coeff, generalizedQuarterSeries_add,
    PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [generalizedQuarterSeries_coeff]

/-- The elementary generalized binomial recurrence, with no Gamma function. -/
theorem generalizedQuarterCoeff_recurrence (s n : ℕ) :
    ((n : ℝ) + 1) * generalizedQuarterCoeff s (n + 1) =
      ((n : ℝ) + (s : ℝ) / 4) * generalizedQuarterCoeff s n := by
  let c : ℝ := (s : ℝ) / 4
  have h0 := Ring.choose_smul_choose (r := c + (n : ℝ))
    (n := n + 1) (k := 1) (by omega : 1 ≤ n + 1)
  have h : ((n : ℝ) + 1) * Ring.choose (c + (n : ℝ)) (n + 1) =
      (c + (n : ℝ)) * Ring.choose (c + (n : ℝ) - 1) n := by
    simpa [Nat.choose_one_right, Ring.choose_one_right, nsmul_eq_mul,
      Nat.cast_add] using h0
  have harg : c + ((n + 1 : ℕ) : ℝ) - 1 = c + (n : ℝ) := by
    push_cast
    ring
  simp only [generalizedQuarterCoeff, Ring.multichoose_eq]
  change ((n : ℝ) + 1) * Ring.choose (c + ((n + 1 : ℕ) : ℝ) - 1) (n + 1) =
    ((n : ℝ) + c) * Ring.choose (c + (n : ℝ) - 1) n
  rw [harg, add_comm (n : ℝ) c]
  exact h

theorem generalizedQuarterCoeff_nonneg (s n : ℕ) :
    0 ≤ generalizedQuarterCoeff s n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := generalizedQuarterCoeff_recurrence s n
    have hfac : 0 < (n : ℝ) + 1 := by positivity
    have hcoef : 0 ≤ (n : ℝ) + (s : ℝ) / 4 := by positivity
    have hprod : 0 ≤ ((n : ℝ) + 1) * generalizedQuarterCoeff s (n + 1) := by
      rw [h]
      exact mul_nonneg hcoef ih
    exact (nonneg_of_mul_nonneg_right hprod hfac)

/-- The recursive coefficient defined above is precisely the formal
quarter-binomial coefficient. -/
theorem quarterBinomialCoeff_eq_generalized (n : ℕ) :
    quarterBinomialCoeff n = generalizedQuarterCoeff 1 n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [quarterBinomialCoeff_succ, ih]
    have h := generalizedQuarterCoeff_recurrence 1 n
    have hpos : 0 < 4 * ((n : ℝ) + 1) := by positivity
    apply (div_eq_iff hpos.ne').2
    simp only [Nat.cast_one, one_div] at h ⊢
    ring_nf at h ⊢
    nlinarith

/-- Every singular factor is dominated by four times an exact coefficient. -/
theorem singularSideWeight_le_four_generalized (n : ℕ) :
    singularSideWeight n ≤ 4 * generalizedQuarterCoeff 1 n := by
  rw [← quarterBinomialCoeff_eq_generalized]
  exact singularSideWeight_le_four_quarterBinomialCoeff n

/-- A Bernoulli-type inequality valid for every real `p ≥ 0`.
The denominator in the linear term is the upper endpoint. -/
private theorem one_add_linear_le_rpow (y p : ℝ)
    (hy : 0 ≤ y) (hp : 0 ≤ p) :
    1 + p * y / (1 + y) ≤ (1 + y) ^ p := by
  have hy1 : 0 < 1 + y := by linarith
  have hy2 : 0 < y + 2 := by linarith
  have hfrac : y / (1 + y) ≤ 2 * y / (y + 2) := by
    apply (div_le_div_iff₀ hy1 hy2).2
    nlinarith [sq_nonneg y]
  have hlog : y / (1 + y) ≤ Real.log (1 + y) :=
    hfrac.trans (Real.le_log_one_add_of_nonneg hy)
  have hexp := Real.add_one_le_exp (p * y / (1 + y))
  have hm : p * y / (1 + y) ≤ Real.log (1 + y) * p := by
    calc
      p * y / (1 + y) = p * (y / (1 + y)) := by ring
      _ ≤ p * Real.log (1 + y) := mul_le_mul_of_nonneg_left hlog hp
      _ = Real.log (1 + y) * p := mul_comm _ _
  calc
    1 + p * y / (1 + y) ≤ Real.exp (p * y / (1 + y)) := by
      simpa only [add_comm] using hexp
    _ ≤ Real.exp (Real.log (1 + y) * p) := Real.exp_le_exp.mpr hm
    _ = (1 + y) ^ p := (Real.rpow_def_of_pos hy1 p).symm

private theorem one_add_linear_le_ratio_rpow (x p : ℝ)
    (hx : 0 < x) (hp : 0 ≤ p) :
    1 + p / (x + 1) ≤ ((x + 1) / x) ^ p := by
  have hy : 0 ≤ x⁻¹ := by positivity
  have h := one_add_linear_le_rpow x⁻¹ p hy hp
  have hx0 : x ≠ 0 := hx.ne'
  have hden : x + 1 ≠ 0 := by positivity
  have hbase : 1 + x⁻¹ = (x + 1) / x := by
    field_simp [hx0]
  rw [hbase] at h
  have hlin : p * x⁻¹ / ((x + 1) / x) = p / (x + 1) := by
    field_simp [hx0, hden]
  rw [hlin] at h
  exact h

/-- For exponent at least one, a single elementary comparison controls the
entire growing-index coefficient sequence.  The factorial-strengthening below
uses this lemma only for the four residue classes `4 ≤ s ≤ 7`. -/
theorem generalizedQuarterCoeff_le_power_of_four_le (s n : ℕ)
    (hs : 4 ≤ s) (hn : 1 ≤ n) :
    generalizedQuarterCoeff s n ≤
      ((s : ℝ) / 4) * (n : ℝ) ^ (((s : ℝ) / 4) - 1) := by
  let c : ℝ := (s : ℝ) / 4
  let p : ℝ := c - 1
  have hc : 1 ≤ c := by
    have hsr : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    dsimp [c]
    linarith
  have hp : 0 ≤ p := by dsimp [p]; linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  induction m with
  | zero =>
    have hrec := generalizedQuarterCoeff_recurrence s 0
    simp only [generalizedQuarterCoeff_zero, Nat.cast_zero, zero_add, zero_mul,
      Nat.cast_one, one_mul, Real.one_rpow] at hrec ⊢
    simpa [c] using hrec.le
  | succ m ih =>
    let x : ℝ := (m + 1 : ℕ)
    have hx : 0 < x := by positivity
    have hxp : 0 < x + 1 := by positivity
    have hrec := generalizedQuarterCoeff_recurrence s (m + 1)
    have hfactor : 0 ≤ (x + c) / (x + 1) := by positivity
    have hratio : (x + c) / (x + 1) ≤ ((x + 1) / x) ^ p := by
      have hbase := one_add_linear_le_ratio_rpow x p hx hp
      have hident : (x + c) / (x + 1) = 1 + p / (x + 1) := by
        dsimp [p]
        field_simp [hxp.ne']
        ring
      rw [hident]
      exact hbase
    have hcoef' : generalizedQuarterCoeff s (m + 2) =
        (generalizedQuarterCoeff s (m + 1) * (x + c)) / (x + 1) := by
      apply (eq_div_iff hxp.ne').2
      change (x + 1) * generalizedQuarterCoeff s (m + 2) =
        (x + c) * generalizedQuarterCoeff s (m + 1) at hrec
      nlinarith [hrec]
    have hcoef : generalizedQuarterCoeff s (m + 2) =
        generalizedQuarterCoeff s (m + 1) * ((x + c) / (x + 1)) := by
      simpa only [mul_div_assoc] using hcoef'
    have hcast : ((m + 2 : ℕ) : ℝ) = x + 1 := by
      dsimp [x]
      push_cast
      ring
    have ih' : generalizedQuarterCoeff s (m + 1) ≤ c * x ^ p := by
      simpa [x, c, p] using ih (by omega)
    rw [hcast]
    calc
      generalizedQuarterCoeff s (m + 2) =
          generalizedQuarterCoeff s (m + 1) * ((x + c) / (x + 1)) := hcoef
      _ ≤ (c * x ^ p) * ((x + c) / (x + 1)) :=
        mul_le_mul_of_nonneg_right ih' hfactor
      _ ≤ (c * x ^ p) * (((x + 1) / x) ^ p) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = c * (x + 1) ^ p := by
        rw [Real.div_rpow (by positivity) (by positivity)]
        have hpow : x ^ p ≠ 0 := (Real.rpow_pos_of_pos hx p).ne'
        field_simp [hpow] <;> ring

theorem generalizedQuarterCoeff_le_two_power_of_four_le (s n : ℕ)
    (hs : 4 ≤ s) (hseven : s ≤ 7) :
    generalizedQuarterCoeff s n ≤
      2 * ((n : ℝ) + 1) ^ (((s : ℝ) / 4) - 1) := by
  by_cases hn : n = 0
  · subst n
    simp [generalizedQuarterCoeff_zero]
  · have hp : 0 ≤ ((s : ℝ) / 4) - 1 := by
      have : (4 : ℝ) ≤ s := by exact_mod_cast hs
      linarith
    have hc : (s : ℝ) / 4 ≤ 2 := by
      have : (s : ℝ) ≤ 7 := by exact_mod_cast hseven
      linarith
    have hpow : (n : ℝ) ^ (((s : ℝ) / 4) - 1) ≤
        ((n : ℝ) + 1) ^ (((s : ℝ) / 4) - 1) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith) hp
    calc
      generalizedQuarterCoeff s n ≤
          ((s : ℝ) / 4) * (n : ℝ) ^ (((s : ℝ) / 4) - 1) :=
        generalizedQuarterCoeff_le_power_of_four_le s n hs
          (Nat.one_le_iff_ne_zero.mpr hn)
      _ ≤ 2 * ((n : ℝ) + 1) ^ (((s : ℝ) / 4) - 1) :=
        (mul_le_mul_of_nonneg_right hc
          (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans
          (mul_le_mul_of_nonneg_left hpow (by norm_num))

@[simp] theorem generalizedQuarterCoeff_four (n : ℕ) :
    generalizedQuarterCoeff 4 n = 1 := by
  norm_num [generalizedQuarterCoeff, Ring.multichoose_one]

/-- Integer exponents recover ordinary multiset coefficients. -/
theorem generalizedQuarterCoeff_four_mul (q n : ℕ) (hq : 1 ≤ q) :
    generalizedQuarterCoeff (4 * q) n =
      ((Nat.choose (n + q - 1) (q - 1) : ℕ) : ℝ) := by
  have hc : (((4 * q : ℕ) : ℝ) / 4) = (q : ℝ) := by
    push_cast
    ring
  have hcast : ((q + n - 1 : ℕ) : ℝ) = (q : ℝ) + (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q + n)]
    push_cast
    ring
  unfold generalizedQuarterCoeff
  rw [hc, Ring.multichoose_eq, ← hcast, Ring.choose_natCast]
  have hsum : q + n - 1 = n + (q - 1) := by omega
  have hsum' : n + q - 1 = n + (q - 1) := by omega
  rw [hsum, hsum', Nat.choose_symm_add]

theorem generalizedQuarterCoeff_four_mul_mono (q i n : ℕ)
    (hq : 1 ≤ q) (hin : i ≤ n) :
    generalizedQuarterCoeff (4 * q) i ≤ generalizedQuarterCoeff (4 * q) n := by
  rw [generalizedQuarterCoeff_four_mul q i hq,
    generalizedQuarterCoeff_four_mul q n hq]
  exact_mod_cast Nat.choose_le_choose (q - 1) (by omega : i + q - 1 ≤ n + q - 1)

/-- The partial sum of a fractional coefficient sequence is another exact
generalized binomial coefficient. -/
theorem generalizedQuarterCoeff_partial_sum (r n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), generalizedQuarterCoeff r i) =
      generalizedQuarterCoeff (r + 4) n := by
  have h := generalizedQuarterCoeff_add r 4 n
  simpa only [generalizedQuarterCoeff_four, mul_one] using h.symm

/-- The integer part of the exponent carries a factorial denominator.  This
bound remains effective when `q` grows with `n`, which is needed for the
high-defect graph tail. -/
theorem generalizedQuarterCoeff_factorial_bound
    (q r n : ℕ) (hq : 1 ≤ q) (hr : r < 4) :
    generalizedQuarterCoeff (4 * q + r) n ≤
      2 * (((n + q : ℕ) : ℝ) ^ (q - 1) / ((q - 1).factorial : ℝ)) *
        (((n + q : ℕ) : ℝ) ^ ((r : ℝ) / 4)) := by
  have hsum :
      (∑ i ∈ Finset.range (n + 1), generalizedQuarterCoeff r (n - i)) =
        generalizedQuarterCoeff (r + 4) n := by
    have hreflect :
        (∑ i ∈ Finset.range (n + 1), generalizedQuarterCoeff r (n - i)) =
          ∑ i ∈ Finset.range (n + 1), generalizedQuarterCoeff r i := by
      simpa using Finset.sum_range_reflect (generalizedQuarterCoeff r) (n + 1)
    exact hreflect.trans (generalizedQuarterCoeff_partial_sum r n)
  have hconv : generalizedQuarterCoeff (4 * q + r) n ≤
      generalizedQuarterCoeff (4 * q) n * generalizedQuarterCoeff (r + 4) n := by
    rw [generalizedQuarterCoeff_add]
    calc
      (∑ i ∈ Finset.range (n + 1),
          generalizedQuarterCoeff (4 * q) i * generalizedQuarterCoeff r (n - i)) ≤
          ∑ i ∈ Finset.range (n + 1),
            generalizedQuarterCoeff (4 * q) n * generalizedQuarterCoeff r (n - i) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_right
          (generalizedQuarterCoeff_four_mul_mono q i n hq
            (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
          (generalizedQuarterCoeff_nonneg r (n - i))
      _ = generalizedQuarterCoeff (4 * q) n *
            (∑ i ∈ Finset.range (n + 1), generalizedQuarterCoeff r (n - i)) := by
        rw [Finset.mul_sum]
      _ = generalizedQuarterCoeff (4 * q) n * generalizedQuarterCoeff (r + 4) n := by
        rw [hsum]
  have hblock : generalizedQuarterCoeff (4 * q) n ≤
      (((n + q : ℕ) : ℝ) ^ (q - 1)) / ((q - 1).factorial : ℝ) := by
    rw [generalizedQuarterCoeff_four_mul q n hq]
    have hchoose : ((Nat.choose (n + q - 1) (q - 1) : ℕ) : ℝ) ≤
        (((n + q - 1 : ℕ) : ℝ) ^ (q - 1)) / ((q - 1).factorial : ℝ) :=
      Nat.choose_le_pow_div (q - 1) (n + q - 1)
    have hbase : ((n + q - 1 : ℕ) : ℝ) ≤ ((n + q : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le (n + q) 1
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (n + q - 1)) hbase (q - 1)
    exact hchoose.trans (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _))
  have hresidue : generalizedQuarterCoeff (r + 4) n ≤
      2 * (((n + q : ℕ) : ℝ) ^ ((r : ℝ) / 4)) := by
    have hsmall := generalizedQuarterCoeff_le_two_power_of_four_le
      (r + 4) n (by omega) (by omega)
    have hexp : (((r + 4 : ℕ) : ℝ) / 4) - 1 = (r : ℝ) / 4 := by
      push_cast
      ring
    rw [hexp] at hsmall
    have hbase : ((n : ℝ) + 1) ≤ ((n + q : ℕ) : ℝ) := by
      have : n + 1 ≤ n + q := Nat.add_le_add_left hq n
      exact_mod_cast this
    have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ (n : ℝ) + 1)
      hbase (by positivity : 0 ≤ (r : ℝ) / 4)
    exact hsmall.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
  calc
    generalizedQuarterCoeff (4 * q + r) n ≤
        generalizedQuarterCoeff (4 * q) n * generalizedQuarterCoeff (r + 4) n := hconv
    _ ≤ (((n + q : ℕ) : ℝ) ^ (q - 1) / ((q - 1).factorial : ℝ)) *
          (2 * (((n + q : ℕ) : ℝ) ^ ((r : ℝ) / 4))) := by
        exact mul_le_mul hblock hresidue
          (generalizedQuarterCoeff_nonneg _ _) (by positivity)
    _ = 2 * (((n + q : ℕ) : ℝ) ^ (q - 1) / ((q - 1).factorial : ℝ)) *
          (((n + q : ℕ) : ℝ) ^ ((r : ℝ) / 4)) := by ring

end

end GinibreProducts
