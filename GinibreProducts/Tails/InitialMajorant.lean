import GinibreProducts.Tails.FactorialTail
import Mathlib.Tactic.GCongr

/-!
# Initial term of the factorial high-defect tail

The first defect in the large range is `6p+1`.  Squaring the dimension ratio
eliminates fractional powers from the edge-scale estimate.  The resulting
constant depends only on an upper bound for `p / edgeScale N K`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace GinibreProducts.Tails
noncomputable section

/-- The cancellation of the `K+1` and factorial powers in the coarse
Stirling bound. -/
private theorem majorant_power_algebra (x y z : ℝ) (p h : ℕ)
    (hx : x ≠ 0) (_hy : y ≠ 0) (hz : z ≠ 0) :
    (x⁻¹) ^ p * (y⁻¹) ^ h * (x * z ^ 2) ^ (p + h) /
        ((z / 3) ^ (p + h)) =
      (x / y) ^ h * (3 * z) ^ (p + h) := by
  have hdiv : (x * z ^ 2) / (z / 3) = x * (3 * z) := by
    field_simp [hz] <;> ring
  have hcancel : (x⁻¹) ^ p * x ^ p = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hx, one_pow]
  have hxy : x ^ h * (y⁻¹) ^ h = (x / y) ^ h := by
    rw [div_eq_mul_inv, mul_pow]
  calc
    _ = (x⁻¹) ^ p * (y⁻¹) ^ h *
        ((x * z ^ 2) ^ (p + h) / (z / 3) ^ (p + h)) := by ring
    _ = (x⁻¹) ^ p * (y⁻¹) ^ h *
        ((x * z ^ 2) / (z / 3)) ^ (p + h) := by rw [← div_pow]
    _ = (x⁻¹) ^ p * (y⁻¹) ^ h * (x * (3 * z)) ^ (p + h) := by rw [hdiv]
    _ = ((x⁻¹) ^ p * x ^ p) * (x ^ h * (y⁻¹) ^ h) *
        (3 * z) ^ (p + h) := by
      rw [mul_pow, pow_add]
      ring
    _ = _ := by rw [hcancel, hxy, one_mul]

/-- A coarse factorial bound uniform in both the factor count and the
defect.  It is intentionally stated with ordinary natural powers. -/
theorem factorialMajorant_le_ratio_power {N K p h : ℕ}
    (hN : 0 < N) (hK : 0 < K) (hp : 1 ≤ p) :
    factorialMajorant N K p h ≤
      ((((K : ℝ) + 1) / (N : ℝ)) ^ h) *
        (3 * (p : ℝ)) ^ (p + h) := by
  let x : ℝ := (K : ℝ) + 1
  let y : ℝ := N
  let z : ℝ := p
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by exact Nat.cast_pos.mpr hN
  have hz : 0 < z := by
    dsimp [z]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hp)
  have hrho : rho K ≤ x⁻¹ := by
    dsimp [x]
    exact rho_le_inv_successor hK
  have hbase : factorialBase K p ≤ x * z ^ 2 := by
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hdelta : ((p : ℝ) - 1) ≤ p := by linarith
    calc
      factorialBase K p = (x * z) * ((p : ℝ) - 1) := by
        rfl
      _ ≤ (x * z) * z := mul_le_mul_of_nonneg_left hdelta (by positivity)
      _ = x * z ^ 2 := by ring
  have hfac : (z / 3) ^ (p + h) ≤ ((p + h).factorial : ℝ) := by
    have hp_m : z / 3 ≤ ((p + h : ℕ) : ℝ) / 3 := by
      dsimp [z]
      apply div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right p h)
      norm_num
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ z / 3) hp_m (p + h)
    exact hpow.trans (factorial_ge_div_three_pow (p + h) (by omega))
  have hfacpos : 0 < (z / 3) ^ (p + h) := pow_pos (by positivity) _
  have hnum :
      rho K ^ p * ((N : ℝ)⁻¹) ^ h * factorialBase K p ^ (p + h) ≤
        (x⁻¹) ^ p * (y⁻¹) ^ h * (x * z ^ 2) ^ (p + h) := by
    dsimp [y]
    have hrho0 : 0 ≤ rho K := (rho_pos hK).le
    have hbase0 : 0 ≤ factorialBase K p := factorialBase_nonneg K p hp
    gcongr <;> first | exact hrho | exact hbase | positivity
  have hupper : 0 ≤ (x⁻¹) ^ p * (y⁻¹) ^ h *
      (x * z ^ 2) ^ (p + h) := by positivity
  calc
    factorialMajorant N K p h =
        (rho K ^ p * ((N : ℝ)⁻¹) ^ h *
          factorialBase K p ^ (p + h)) /
          ((p + h).factorial : ℝ) := rfl
    _ ≤ ((x⁻¹) ^ p * (y⁻¹) ^ h * (x * z ^ 2) ^ (p + h)) /
        ((p + h).factorial : ℝ) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ ((x⁻¹) ^ p * (y⁻¹) ^ h * (x * z ^ 2) ^ (p + h)) /
        ((z / 3) ^ (p + h)) :=
      div_le_div_of_nonneg_left hupper hfacpos hfac
    _ = _ := by
      exact majorant_power_algebra x y z p h hx.ne' hy.ne' hz.ne'

/-- The numerical power identity at the first large defect. -/
private theorem initial_power_identity (r z : ℝ) (p : ℕ) :
    r ^ (6 * p + 1) * (3 * z) ^ (7 * p + 1) * (z ^ 2) ^ p =
      3 ^ (7 * p + 1) * (r ^ 2 * z ^ 3) ^ (3 * p) * (r * z) := by
  have hr6 : r ^ (6 * p + 1) = (r ^ 2) ^ (3 * p) * r := by
    rw [show 6 * p + 1 = 2 * (3 * p) + 1 by omega, pow_succ, pow_mul]
  have hz9 : z ^ (7 * p + 1) * (z ^ 2) ^ p =
      (z ^ 3) ^ (3 * p) * z := by
    calc
      z ^ (7 * p + 1) * (z ^ 2) ^ p = z ^ (9 * p + 1) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      _ = (z ^ 3) ^ (3 * p) * z := by
        rw [show 9 * p + 1 = 3 * (3 * p) + 1 by omega, pow_succ, pow_mul]
  calc
    r ^ (6 * p + 1) * (3 * z) ^ (7 * p + 1) * (z ^ 2) ^ p =
        3 ^ (7 * p + 1) * r ^ (6 * p + 1) *
          (z ^ (7 * p + 1) * (z ^ 2) ^ p) := by
            rw [mul_pow]
            ring
    _ = 3 ^ (7 * p + 1) * ((r ^ 2) ^ (3 * p) * r) *
          ((z ^ 3) ^ (3 * p) * z) := by rw [hr6, hz9]
    _ = 3 ^ (7 * p + 1) * (r ^ 2 * z ^ 3) ^ (3 * p) * (r * z) := by
      rw [mul_pow]
      ring

/-- The first term at `h = 6p+1` has the manuscript's `p⁻²ᵖ`
decay.  The ratio hypotheses are integer-power consequences of the edge-scale
identity, so `D` may be chosen independent of `N,K,p`. -/
theorem factorialMajorant_initial_le {N K p : ℕ} {D : ℝ}
    (hN : 0 < N) (hK : 0 < K) (hp : 1 ≤ p) (hD : 0 ≤ D)
    (hscaled : ((((K : ℝ) + 1) / (N : ℝ)) ^ 2) * (p : ℝ) ^ 3 ≤ D)
    (hsmall : (((K : ℝ) + 1) / (N : ℝ)) * (p : ℝ) ≤ 1) :
    factorialMajorant N K p (6 * p + 1) ≤
      ((3 ^ 8 * D ^ 3) / (p : ℝ) ^ 2) ^ p := by
  let r : ℝ := ((K : ℝ) + 1) / (N : ℝ)
  let z : ℝ := p
  have hz : 0 < z := by
    dsimp [z]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hp)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hpow3 : (3 : ℝ) ^ (7 * p + 1) ≤ (3 ^ 8) ^ p := by
    calc
      (3 : ℝ) ^ (7 * p + 1) ≤ (3 : ℝ) ^ (8 * p) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      _ = ((3 : ℝ) ^ 8) ^ p := by rw [pow_mul]
  have hpowD : (r ^ 2 * z ^ 3) ^ (3 * p) ≤ D ^ (3 * p) :=
    pow_le_pow_left₀ (by positivity) (by simpa [r, z] using hscaled) _
  have hnonneg : 0 ≤ r ^ 2 * z ^ 3 := by positivity
  have hproduct :
      r ^ (6 * p + 1) * (3 * z) ^ (7 * p + 1) * (z ^ 2) ^ p ≤
        (3 ^ 8 * D ^ 3) ^ p := by
    rw [initial_power_identity]
    calc
      3 ^ (7 * p + 1) * (r ^ 2 * z ^ 3) ^ (3 * p) * (r * z)
          ≤ (3 ^ 8) ^ p * (r ^ 2 * z ^ 3) ^ (3 * p) * (r * z) := by
            gcongr <;> first | exact hpow3 | positivity
      _ ≤ (3 ^ 8) ^ p * D ^ (3 * p) * (r * z) := by
        gcongr <;> first | exact hpowD | positivity
      _ ≤ (3 ^ 8) ^ p * D ^ (3 * p) * 1 := by
        gcongr <;> first | exact hsmall | positivity
      _ = (3 ^ 8 * D ^ 3) ^ p := by
        rw [mul_pow, pow_mul]
        ring
  have hden : 0 < ((p : ℝ) ^ 2) ^ p := pow_pos (pow_pos hz _) _
  calc
    factorialMajorant N K p (6 * p + 1)
        ≤ r ^ (6 * p + 1) * (3 * z) ^ (7 * p + 1) := by
          simpa [r, z, show p + (6 * p + 1) = 7 * p + 1 by omega] using
            factorialMajorant_le_ratio_power hN hK hp (h := 6 * p + 1)
    _ ≤ (3 ^ 8 * D ^ 3) ^ p / ((p : ℝ) ^ 2) ^ p :=
      (le_div_iff₀ hden).2 (by simpa [z, r] using hproduct)
    _ = ((3 ^ 8 * D ^ 3) / (p : ℝ) ^ 2) ^ p := by rw [div_pow]

/-- Explicit constant for a compact power window. -/
theorem factorialMajorant_initial_window {N K p : ℕ} {C : ℝ}
    (hN : 0 < N) (hK : 0 < K) (hp : 1 ≤ p)
    (hupper : (p : ℝ) ≤ C * edgeScale N K)
    (hlarge : 16 * C ^ 3 ≤ (p : ℝ)) :
    factorialMajorant N K p (6 * p + 1) ≤
      ((3 ^ 8 * (16 * C ^ 3) ^ 3) / (p : ℝ) ^ 2) ^ p := by
  have hC : 0 ≤ C := by
    by_contra hn
    have hs := edgeScale_pos hN hK
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hc : C < 0 := lt_of_not_ge hn
    nlinarith [mul_neg_of_neg_of_pos hc hs]
  apply factorialMajorant_initial_le hN hK hp (by positivity)
  · exact factorRatio_sq_mul_power_cube_le hN hK hC hupper
  · exact factorRatio_mul_power_le_one hN hK hp hupper hlarge

end
end GinibreProducts.Tails
