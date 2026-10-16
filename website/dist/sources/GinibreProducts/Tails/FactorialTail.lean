import GinibreProducts.Model.ScaleComparison
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Factorial majorant in the high-defect tail

This is the final numerical majorant in the manuscript's direct count of real
Wick matchings.  Its use for actual graph coefficients additionally needs the
matching-distance identity and the matching-polynomial count.  The estimates
here are finite, so no interchange of an infinite sum is implicit.
-/

set_option autoImplicit false

open scoped BigOperators

namespace GinibreProducts.Tails
noncomputable section

/-- The sum of the nonnegative linear-factor weights in
`matchingPolynomial p ^ (K + 1)`. -/
def factorialBase (K p : ℕ) : ℝ :=
  ((K : ℝ) + 1) * (p : ℝ) * ((p : ℝ) - 1)

/-- The manuscript's majorant for defect `h`, with `N⁻¹ ^ h` spelling out
the nonnegative integer exponent. -/
def factorialMajorant (N K p h : ℕ) : ℝ :=
  rho K ^ p * ((N : ℝ)⁻¹) ^ h * factorialBase K p ^ (p + h) /
    ((p + h).factorial : ℝ)

theorem factorialBase_nonneg (K p : ℕ) (hp : 1 ≤ p) :
    0 ≤ factorialBase K p := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp₀ : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hp₁ : (0 : ℝ) ≤ (p : ℝ) - 1 := sub_nonneg.mpr hp'
  unfold factorialBase
  exact mul_nonneg (mul_nonneg (by positivity) hp₀) hp₁

theorem factorialBase_pos (K p : ℕ) (hp : 2 ≤ p) :
    0 < factorialBase K p := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp₀ : (0 : ℝ) < p := by linarith
  have hp₁ : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  unfold factorialBase
  exact mul_pos (mul_pos (by positivity) hp₀) hp₁

/-- A deliberately coarse uniform lower bound is enough for the tail. -/
theorem factorial_ge_div_three_pow (m : ℕ) (hm : 0 < m) :
    ((m : ℝ) / 3) ^ m ≤ (m.factorial : ℝ) := by
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos _
  have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have hbase : (m : ℝ) / 3 ≤ (m : ℝ) / Real.exp 1 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg m) he he3
  have hpow : ((m : ℝ) / 3) ^ m ≤ ((m : ℝ) / Real.exp 1) ^ m :=
    pow_le_pow_left₀ (by positivity) hbase m
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hprod : (1 : ℝ) ≤ 2 * Real.pi * m := by
    calc
      1 ≤ 2 * Real.pi := hpi
      _ = (2 * Real.pi) * 1 := by ring
      _ ≤ (2 * Real.pi) * m :=
        mul_le_mul_of_nonneg_left hmR (by positivity)
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * m) :=
    Real.one_le_sqrt.mpr hprod
  calc
    _ ≤ ((m : ℝ) / Real.exp 1) ^ m := hpow
    _ ≤ Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hsqrt (pow_nonneg (by positivity) m)
    _ ≤ (m.factorial : ℝ) := Stirling.le_factorial_stirling m

/-- The normalizing factor is bounded below by its leading `K+1` factor. -/
theorem successor_le_lambda {K : ℕ} (hK : 0 < K) :
    ((K : ℝ) + 1) ≤ lambda K := by
  have hk : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hratio := (one_le_factorSuccessorRatio_le_two hK).1
  have hpow : (1 : ℝ) ≤ (((K : ℝ) + 1) / (K : ℝ)) ^ K := by
    simpa only [one_pow] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hratio K
  have heq : lambda K =
      ((K : ℝ) + 1) * (((K : ℝ) + 1) / (K : ℝ)) ^ K := by
    unfold lambda
    rw [pow_succ, div_pow]
    ring
  calc
    (K : ℝ) + 1 = ((K : ℝ) + 1) * 1 := by ring
    _ ≤ ((K : ℝ) + 1) * (((K : ℝ) + 1) / (K : ℝ)) ^ K :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = lambda K := heq.symm

theorem rho_le_inv_successor {K : ℕ} (hK : 0 < K) :
    rho K ≤ (((K : ℝ) + 1))⁻¹ := by
  change (lambda K)⁻¹ ≤ (((K : ℝ) + 1))⁻¹
  simpa only [one_div] using
    one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (K : ℝ) + 1)
      (successor_le_lambda hK)

/-- An integer-power form of the scale comparison.  If the total power is
at most `C` times the edge scale, this bounds exactly the combination needed
for the factorial high-defect majorant. -/
theorem factorRatio_sq_mul_power_cube_le {N K p : ℕ} {C : ℝ}
    (hN : 0 < N) (hK : 0 < K) (hC : 0 ≤ C)
    (hp : (p : ℝ) ≤ C * edgeScale N K) :
    ((((K : ℝ) + 1) / (N : ℝ)) ^ 2) * (p : ℝ) ^ 3 ≤
      16 * C ^ 3 := by
  have hpcube : (p : ℝ) ^ 3 ≤ (C * edgeScale N K) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg p) hp 3
  have hratio := (one_le_factorSuccessorRatio_le_two hK).2
  have hk : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hratioPos : 0 ≤ ((K : ℝ) + 1) / (K : ℝ) := by positivity
  have hright : (((K : ℝ) + 1) / (K : ℝ)) ^ 3 ≤ 8 := by
    simpa only [show (8 : ℝ) = 2 ^ 3 by norm_num] using
      pow_le_pow_left₀ hratioPos hratio 3
  have hactual : ((((K : ℝ) + 1) / (N : ℝ)) ^ 2) *
      edgeScale N K ^ 3 ≤ 16 := by
    rw [factorRatio_sq_mul_edgeScale_cube hN hK]
    linarith
  calc
    _ ≤ ((((K : ℝ) + 1) / (N : ℝ)) ^ 2) *
        (C * edgeScale N K) ^ 3 :=
      mul_le_mul_of_nonneg_left hpcube (sq_nonneg _)
    _ = C ^ 3 *
        (((((K : ℝ) + 1) / (N : ℝ)) ^ 2) * edgeScale N K ^ 3) := by ring
    _ ≤ C ^ 3 * 16 :=
      mul_le_mul_of_nonneg_left hactual (pow_nonneg hC _)
    _ = 16 * C ^ 3 := by ring

/-- Once `p` dominates the scale-comparison constant, the factor in the
high-defect ratio is at most one. -/
theorem factorRatio_mul_power_le_one {N K p : ℕ} {C : ℝ}
    (hN : 0 < N) (hK : 0 < K) (hp : 1 ≤ p)
    (hupper : (p : ℝ) ≤ C * edgeScale N K)
    (hlarge : 16 * C ^ 3 ≤ (p : ℝ)) :
    (((K : ℝ) + 1) / (N : ℝ)) * (p : ℝ) ≤ 1 := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hp)
  have hr : 0 ≤ ((K : ℝ) + 1) / (N : ℝ) := by positivity
  have hC : 0 ≤ C := by
    by_contra hC
    have hs := edgeScale_pos hN hK
    have hneg : C * edgeScale N K < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hC) hs
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  have hcubed := factorRatio_sq_mul_power_cube_le hN hK hC hupper
  have hsqmul :
      ((((K : ℝ) + 1) / (N : ℝ)) * (p : ℝ)) ^ 2 * (p : ℝ) ≤
        1 * (p : ℝ) := by
    calc
      _ = ((((K : ℝ) + 1) / (N : ℝ)) ^ 2) * (p : ℝ) ^ 3 := by ring
      _ ≤ 16 * C ^ 3 := hcubed
      _ ≤ (p : ℝ) := hlarge
      _ = 1 * (p : ℝ) := by ring
  have hsq :
      ((((K : ℝ) + 1) / (N : ℝ)) * (p : ℝ)) ^ 2 ≤ 1 :=
    (mul_le_mul_iff_of_pos_right hpR).1 hsqmul
  nlinarith [mul_nonneg hr hpR.le]

theorem factorialMajorant_nonneg (N K p h : ℕ)
    (hK : 0 < K) (hp : 1 ≤ p) :
    0 ≤ factorialMajorant N K p h := by
  unfold factorialMajorant
  have hrho := rho_pos hK
  have hbase := factorialBase_nonneg K p hp
  positivity

theorem factorialMajorant_pos {N K p h : ℕ}
    (hN : 0 < N) (hK : 0 < K) (hp : 2 ≤ p) :
    0 < factorialMajorant N K p h := by
  unfold factorialMajorant
  have hrho := rho_pos hK
  have hbase := factorialBase_pos K p hp
  positivity

/-- The case of a single factor has a zero majorant in every defect. -/
@[simp] theorem factorialMajorant_one (N K h : ℕ) :
    factorialMajorant N K 1 h = 0 := by
  simp [factorialMajorant, factorialBase]

/-- Exact recurrence.  It also holds in the degenerate cases, where a ratio
would be undefined. -/
theorem factorialMajorant_succ (N K p h : ℕ) :
    factorialMajorant N K p (h + 1) =
      factorialMajorant N K p h *
        (factorialBase K p / ((N : ℝ) * ((p + h + 1 : ℕ) : ℝ))) := by
  have hs : p + (h + 1) = (p + h) + 1 := by omega
  unfold factorialMajorant
  rw [hs, Nat.factorial_succ]
  push_cast
  rw [pow_succ, pow_succ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The displayed ratio in the paper is valid once `p ≥ 2`, so the
denominator and the majorant are nonzero. -/
theorem factorialMajorant_ratio {N K p h : ℕ}
    (hN : 0 < N) (hK : 0 < K) (hp : 2 ≤ p) :
    factorialMajorant N K p (h + 1) /
        factorialMajorant N K p h =
      factorialBase K p / ((N : ℝ) * ((p + h + 1 : ℕ) : ℝ)) := by
  rw [factorialMajorant_succ]
  exact mul_div_cancel_left₀ _ (factorialMajorant_pos hN hK hp).ne'

/-- The denominator in the successive ratio increases with the defect.
Consequently, it is enough to check the ratio at the first tail term. -/
theorem factorialMajorant_ratio_bound_of_first {N K p H : ℕ}
    (hN : 0 < N) (hp : 1 ≤ p) {q : ℝ} (hq : 0 ≤ q)
    (hfirst : factorialBase K p /
      ((N : ℝ) * ((p + H + 1 : ℕ) : ℝ)) ≤ q) :
    ∀ h, H ≤ h → factorialBase K p /
      ((N : ℝ) * ((p + h + 1 : ℕ) : ℝ)) ≤ q := by
  intro h hh
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hidx₀ : (0 : ℝ) < (p + H + 1 : ℕ) := by positivity
  have hidx : (0 : ℝ) < (p + h + 1 : ℕ) := by positivity
  have hindex : ((p + H + 1 : ℕ) : ℝ) ≤ ((p + h + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show p + H + 1 ≤ p + h + 1 by omega)
  have hden : (N : ℝ) * ((p + H + 1 : ℕ) : ℝ) ≤
      (N : ℝ) * ((p + h + 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hindex hn.le
  apply (div_le_iff₀ (mul_pos hn hidx)).2
  calc
    factorialBase K p ≤ q * ((N : ℝ) * ((p + H + 1 : ℕ) : ℝ)) :=
      (div_le_iff₀ (mul_pos hn hidx₀)).1 hfirst
    _ ≤ q * ((N : ℝ) * ((p + h + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hden hq

/-- In the paper's range `h > 6p`, the unnormalized matching factor in the
ratio is at most `p / 7`. -/
theorem factorialMajorant_ratio_le_seventh {N K p h : ℕ}
    (hN : 0 < N) (hp : 1 ≤ p) (hh : 6 * p + 1 ≤ h) :
    factorialBase K p /
        ((N : ℝ) * ((p + h + 1 : ℕ) : ℝ)) ≤
      (((K : ℝ) + 1) / (N : ℝ)) * (p : ℝ) / 7 := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hh' : (6 : ℝ) * p + 1 ≤ h := by exact_mod_cast hh
  have hidx : (0 : ℝ) < (p + h + 1 : ℕ) := by positivity
  have hcut : (p : ℝ) - 1 ≤ ((p + h + 1 : ℕ) : ℝ) / 7 := by
    push_cast
    linarith
  apply (div_le_iff₀ (mul_pos hn hidx)).2
  calc
    factorialBase K p = (((K : ℝ) + 1) * (p : ℝ)) * ((p : ℝ) - 1) := by
      unfold factorialBase
      ring
    _ ≤ (((K : ℝ) + 1) * (p : ℝ)) *
        (((p + h + 1 : ℕ) : ℝ) / 7) :=
      mul_le_mul_of_nonneg_left hcut (by positivity)
    _ = ((((K : ℝ) + 1) / (N : ℝ)) * (p : ℝ) / 7) *
        ((N : ℝ) * ((p + h + 1 : ℕ) : ℝ)) := by
      field_simp [hn.ne']

/-- For any finite tail after `H`, a bound on all successive ratios gives a
geometric majorant.  This form remains useful without taking an infinite sum. -/
theorem factorialMajorant_offset_le {N K p H : ℕ} {q : ℝ}
    (hK : 0 < K) (hp : 1 ≤ p) (hq : 0 ≤ q)
    (hratio : ∀ h, H ≤ h →
      factorialBase K p /
        ((N : ℝ) * ((p + h + 1 : ℕ) : ℝ)) ≤ q)
    (t : ℕ) :
    factorialMajorant N K p (H + t) ≤
      factorialMajorant N K p H * q ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Nat.add_succ, factorialMajorant_succ, pow_succ]
      have hm := factorialMajorant_nonneg N K p (H + t) hK hp
      have hb := hratio (H + t) (by omega)
      calc
        _ ≤ factorialMajorant N K p (H + t) * q :=
          mul_le_mul_of_nonneg_left hb hm
        _ ≤ (factorialMajorant N K p H * q ^ t) * q :=
          mul_le_mul_of_nonneg_right ih hq
        _ = factorialMajorant N K p H * (q ^ t * q) := by ring

/-- Elementary finite geometric identity, including `q = 0`. -/
theorem geometric_partial_sum_identity (q : ℝ) (t : ℕ) :
    (1 - q) * (∑ i ∈ Finset.range t, q ^ i) = 1 - q ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring

theorem geometric_partial_sum_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (t : ℕ) :
    (∑ i ∈ Finset.range t, q ^ i) ≤ (1 - q)⁻¹ := by
  have hq : 0 < 1 - q := by linarith
  rw [inv_eq_one_div]
  apply (le_div_iff₀ hq).2
  rw [mul_comm, geometric_partial_sum_identity]
  have hpow : 0 ≤ q ^ t := pow_nonneg hq0 _
  linarith

/-- A quantitative finite high-defect tail, suitable for the polynomial
matching count (whose support is finite for fixed `N,K,p`). -/
theorem factorialMajorant_finite_tail_le {N K p H : ℕ} {q : ℝ}
    (hK : 0 < K) (hp : 1 ≤ p) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hratio : ∀ h, H ≤ h →
      factorialBase K p /
        ((N : ℝ) * ((p + h + 1 : ℕ) : ℝ)) ≤ q)
    (t : ℕ) :
    (∑ i ∈ Finset.range t, factorialMajorant N K p (H + i)) ≤
      factorialMajorant N K p H / (1 - q) := by
  have hnonneg := factorialMajorant_nonneg N K p H hK hp
  calc
    _ ≤ ∑ i ∈ Finset.range t, factorialMajorant N K p H * q ^ i := by
      apply Finset.sum_le_sum
      intro i _
      exact factorialMajorant_offset_le hK hp hq0 hratio i
    _ = factorialMajorant N K p H * (∑ i ∈ Finset.range t, q ^ i) := by
      rw [Finset.mul_sum]
    _ ≤ factorialMajorant N K p H * (1 - q)⁻¹ :=
      mul_le_mul_of_nonneg_left (geometric_partial_sum_le hq0 hq1 t) hnonneg
    _ = _ := by rw [div_eq_mul_inv]

/-- A two-to-one bound for the paper's large-defect range.  The hypothesis
on `(K+1)p/N` is what the edge-scale comparison makes eventual and uniform on
each fixed power window. -/
theorem factorialMajorant_large_tail_le_twice {N K p : ℕ}
    (hN : 0 < N) (hK : 0 < K) (hp : 1 ≤ p)
    (hsmall : (((K : ℝ) + 1) / (N : ℝ)) * (p : ℝ) ≤ 7 / 2)
    (t : ℕ) :
    (∑ i ∈ Finset.range t,
      factorialMajorant N K p ((6 * p + 1) + i)) ≤
        2 * factorialMajorant N K p (6 * p + 1) := by
  have hratio : ∀ h, 6 * p + 1 ≤ h →
      factorialBase K p /
        ((N : ℝ) * ((p + h + 1 : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) := by
    intro h hh
    calc
      _ ≤ (((K : ℝ) + 1) / (N : ℝ)) * (p : ℝ) / 7 :=
        factorialMajorant_ratio_le_seventh hN hp hh
      _ ≤ (1 / 2 : ℝ) := by linarith
  have h := factorialMajorant_finite_tail_le hK hp
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hratio t
  calc
    _ ≤ factorialMajorant N K p (6 * p + 1) / (1 - (1 / 2 : ℝ)) := h
    _ = 2 * factorialMajorant N K p (6 * p + 1) := by
      norm_num [div_eq_mul_inv]
      ring

/-- The finite geometric estimate with the scale hypothesis stated directly
in terms of the total power. -/
theorem factorialMajorant_large_tail_window {N K p : ℕ} {C : ℝ}
    (hN : 0 < N) (hK : 0 < K) (hp : 1 ≤ p)
    (hupper : (p : ℝ) ≤ C * edgeScale N K)
    (hlarge : 16 * C ^ 3 ≤ (p : ℝ)) (t : ℕ) :
    (∑ i ∈ Finset.range t,
      factorialMajorant N K p ((6 * p + 1) + i)) ≤
        2 * factorialMajorant N K p (6 * p + 1) := by
  apply factorialMajorant_large_tail_le_twice hN hK hp
  have hr := factorRatio_mul_power_le_one hN hK hp hupper hlarge
  linarith

end
end GinibreProducts.Tails

