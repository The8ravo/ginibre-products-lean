import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The final arithmetic step in the growing-size face convolution estimate.
Four singular side factors contribute one unit of the binomial exponent.  The
integer `faceQuarterCeil sides` is the least positive factorial index needed
for that exponent.  The constant `12` is absolute and independent of the
number of sides or the face total.

The coefficient estimate supplying the left-hand side is proved separately;
this file only converts its factorial expression into the form required by
the graph tail argument.
-/

set_option autoImplicit false

namespace GinibreProducts
noncomputable section

/-- Ceiling of `sides / 4`, expressed with natural division. -/
def faceQuarterCeil (sides : ℕ) : ℕ := (sides + 3) / 4

lemma faceQuarterCeil_pos {sides : ℕ} (hs : 0 < sides) :
    0 < faceQuarterCeil sides := by
  unfold faceQuarterCeil
  omega

lemma faceQuarterCeil_le_self {sides : ℕ} (hs : 0 < sides) :
    faceQuarterCeil sides ≤ sides := by
  unfold faceQuarterCeil
  omega

lemma faceQuarterCeil_lower (sides : ℕ) :
    sides ≤ 4 * faceQuarterCeil sides := by
  unfold faceQuarterCeil
  omega

lemma faceQuarterCeil_upper (sides : ℕ) :
    4 * faceQuarterCeil sides ≤ sides + 3 := by
  unfold faceQuarterCeil
  omega

/-- Absorb the extra factor `b` from replacing `(b-1)!` by `b!` when the
number of singular sides has a nonzero remainder modulo four. -/
theorem face_block_constant_absorb {sides b : ℕ} (hs : 0 < sides)
    (hb : 0 < b) (hbs : b ≤ sides) :
    (2 : ℝ) * (b : ℝ) * (4 : ℝ) ^ sides ≤ (64 : ℝ) ^ sides := by
  have hbpow : (b : ℝ) ≤ (2 : ℝ) ^ sides := by
    have h : b ≤ 2 ^ sides :=
      hbs.trans (Nat.le_of_lt sides.lt_two_pow_self)
    exact_mod_cast h
  have htwo : (2 : ℝ) ≤ (2 : ℝ) ^ sides := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hs)
  have hsmall : (2 : ℝ) * (b : ℝ) ≤ (4 : ℝ) ^ sides := by
    calc
      (2 : ℝ) * (b : ℝ) ≤ (2 : ℝ) ^ sides * (2 : ℝ) ^ sides :=
        mul_le_mul htwo hbpow (by positivity) (by positivity)
      _ = (4 : ℝ) ^ sides := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  calc
    (2 : ℝ) * (b : ℝ) * (4 : ℝ) ^ sides
        ≤ (4 : ℝ) ^ sides * (4 : ℝ) ^ sides :=
          mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = (16 : ℝ) ^ sides := by
      rw [show (16 : ℝ) = 4 * 4 by norm_num, mul_pow]
    _ ≤ (64 : ℝ) ^ sides :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) sides

/-- The factorial absorbs the entire quarter-power scale at an absolute
exponential cost.  The exponential-series bound `q^q/q! ≤ exp q` suffices;
no asymptotic Stirling assertion is used here. -/
private theorem face_quarter_factorial_bound (sides : ℕ) (hs : 0 < sides) :
    (((sides : ℝ) / 4) + 1) ^ ((sides : ℝ) / 4) ≤
      (12 : ℝ) ^ sides * (((faceQuarterCeil sides - 1).factorial : ℕ) : ℝ) := by
  let q : ℕ := faceQuarterCeil sides
  let Q : ℝ := q
  let c : ℝ := (sides : ℝ) / 4
  let a : ℝ := c + 1
  have hqpos : 0 < q := faceQuarterCeil_pos hs
  have hqs : q ≤ sides := faceQuarterCeil_le_self hs
  have hq0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hq1 : 1 ≤ Q := by
    dsimp [Q]
    have hqNat : 1 ≤ q := hqpos
    exact_mod_cast hqNat
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have ha : 0 < a := by dsimp [a]; linarith
  have hcq : c ≤ Q := by
    have h := faceQuarterCeil_lower sides
    have hR : (sides : ℝ) ≤ 4 * Q := by
      dsimp [Q]
      exact_mod_cast h
    dsimp [c]
    linarith
  have hqa : Q ≤ a := by
    have h := faceQuarterCeil_upper sides
    have hR : 4 * Q ≤ (sides : ℝ) + 3 := by
      dsimp [Q]
      exact_mod_cast h
    dsimp [a, c]
    linarith
  have ha2q : a ≤ 2 * Q := by linarith
  have hpow : a ^ c ≤ (2 * Q) ^ q := by
    calc
      a ^ c ≤ (2 * Q) ^ c := Real.rpow_le_rpow ha.le ha2q hc0
      _ ≤ (2 * Q) ^ (q : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 2 * Q) hcq
      _ = (2 * Q) ^ q := by rw [Real.rpow_natCast]
  have hqsucc : q - 1 + 1 = q := by omega
  have hfacNat : q.factorial = q * (q - 1).factorial := by
    simpa only [hqsucc] using Nat.factorial_succ (q - 1)
  have hfac : (q.factorial : ℝ) = Q * ((q - 1).factorial : ℝ) := by
    dsimp [Q]
    exact_mod_cast hfacNat
  have hfacpos : (0 : ℝ) < (q.factorial : ℝ) := by positivity
  have hterm : Q ^ q / (q.factorial : ℝ) ≤ Real.exp Q :=
    Real.pow_div_factorial_le_exp Q hq0 q
  have hterm' : Q ^ q ≤ Real.exp Q * Q * ((q - 1).factorial : ℝ) := by
    have h := (div_le_iff₀ hfacpos).mp hterm
    rw [hfac] at h
    simpa only [mul_assoc] using h
  have htwo : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ sides :=
    pow_le_pow_right₀ (by norm_num) hqs
  have hthree : (3 : ℝ) ^ q ≤ (3 : ℝ) ^ sides :=
    pow_le_pow_right₀ (by norm_num) hqs
  have hexp : Real.exp Q ≤ (3 : ℝ) ^ sides := by
    have hEq : Real.exp Q = (Real.exp 1) ^ q := by
      dsimp [Q]
      exact (Real.exp_one_pow q).symm
    rw [hEq]
    exact (pow_le_pow_left₀ (Real.exp_nonneg 1)
      Real.exp_one_lt_three.le q).trans hthree
  have hqpow : Q ≤ (2 : ℝ) ^ sides := by
    have hn : q ≤ 2 ^ sides :=
      hqs.trans (Nat.le_of_lt sides.lt_two_pow_self)
    dsimp [Q]
    exact_mod_cast hn
  have hconst : (2 : ℝ) ^ q * Real.exp Q * Q ≤ (12 : ℝ) ^ sides := by
    have hmul : (2 : ℝ) ^ q * Real.exp Q ≤
        (2 : ℝ) ^ sides * (3 : ℝ) ^ sides :=
      mul_le_mul htwo hexp (Real.exp_nonneg Q) (by positivity)
    calc
      (2 : ℝ) ^ q * Real.exp Q * Q
          ≤ ((2 : ℝ) ^ sides * (3 : ℝ) ^ sides) * (2 : ℝ) ^ sides :=
            mul_le_mul hmul hqpow hq0 (by positivity)
      _ = (12 : ℝ) ^ sides := by
        rw [show (12 : ℝ) = 2 * 3 * 2 by norm_num, mul_pow, mul_pow]
  have hbound : a ^ c ≤ (12 : ℝ) ^ sides * ((q - 1).factorial : ℝ) := by
    calc
      a ^ c ≤ (2 * Q) ^ q := hpow
      _ = (2 : ℝ) ^ q * Q ^ q := by rw [mul_pow]
      _ ≤ (2 : ℝ) ^ q * (Real.exp Q * Q * ((q - 1).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hterm' (by positivity)
      _ = ((2 : ℝ) ^ q * Real.exp Q * Q) * ((q - 1).factorial : ℝ) := by ring
      _ ≤ (12 : ℝ) ^ sides * ((q - 1).factorial : ℝ) :=
        mul_le_mul_of_nonneg_right hconst (by positivity)
  simpa only [a, c, q] using hbound

/-- Arithmetic conclusion of the growing-size face convolution estimate.
Its base `12` is independent of both `sides` and `n`.  The displayed
`sqrt(c+1)` and `exp(1)^c` factors match the manuscript's target and are
available for the later product over faces. -/
theorem face_convolution_arithmetic_bound (sides n : ℕ) (hs : 0 < sides) :
    let c : ℝ := (sides : ℝ) / 4
    let q : ℕ := faceQuarterCeil sides
    (n : ℝ) * (((n : ℝ) + q) ^ (c - 1)) /
        (((q - 1).factorial : ℕ) : ℝ) ≤
      (12 : ℝ) ^ sides * Real.sqrt (c + 1) *
        (Real.exp 1 * (1 + (n : ℝ) / (c + 1))) ^ c := by
  dsimp only
  let q : ℕ := faceQuarterCeil sides
  let Q : ℝ := q
  let c : ℝ := (sides : ℝ) / 4
  let a : ℝ := c + 1
  let x : ℝ := n
  let b : ℝ := x + Q
  let T : ℝ := 1 + x / a
  have hqpos : 0 < q := faceQuarterCeil_pos hs
  have hq1 : 1 ≤ Q := by
    dsimp [Q]
    have hqNat : 1 ≤ q := hqpos
    exact_mod_cast hqNat
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have ha : 0 < a := by dsimp [a]; linarith
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hb : 0 < b := by dsimp [b]; linarith
  have hT : 0 < T := by dsimp [T]; positivity
  have hqa : Q ≤ a := by
    have h := faceQuarterCeil_upper sides
    have hR : 4 * Q ≤ (sides : ℝ) + 3 := by
      dsimp [Q, q]
      exact_mod_cast h
    dsimp [a, c]
    linarith
  have hb_le : b ≤ a * T := by
    have hid : a * T = x + a := by
      dsimp [T]
      field_simp [ha.ne']
      ring
    rw [hid]
    dsimp [b]
    linarith
  have hfacpos : (0 : ℝ) < ((q - 1).factorial : ℝ) := by positivity
  have hfactorial : a ^ c ≤
      (12 : ℝ) ^ sides * ((q - 1).factorial : ℝ) := by
    simpa only [a, c, q] using face_quarter_factorial_bound sides hs
  have hmarked : x * b ^ (c - 1) ≤ b ^ c := by
    calc
      x * b ^ (c - 1) ≤ b * b ^ (c - 1) :=
        mul_le_mul_of_nonneg_right (by dsimp [b]; linarith [hq1])
          (Real.rpow_nonneg hb.le _)
      _ = b ^ c := by
        rw [Real.rpow_sub_one hb.ne' c]
        field_simp [hb.ne']
        <;> ring
  have hface : b ^ c ≤ a ^ c * T ^ c := by
    calc
      b ^ c ≤ (a * T) ^ c := Real.rpow_le_rpow hb.le hb_le hc0
      _ = a ^ c * T ^ c := Real.mul_rpow ha.le hT.le
  have hbase : x * b ^ (c - 1) / ((q - 1).factorial : ℝ) ≤
      (12 : ℝ) ^ sides * T ^ c := by
    apply (div_le_iff₀ hfacpos).2
    calc
      x * b ^ (c - 1) ≤ b ^ c := hmarked
      _ ≤ a ^ c * T ^ c := hface
      _ ≤ ((12 : ℝ) ^ sides * ((q - 1).factorial : ℝ)) * T ^ c :=
        mul_le_mul_of_nonneg_right hfactorial (Real.rpow_nonneg hT.le c)
      _ = ((12 : ℝ) ^ sides * T ^ c) * ((q - 1).factorial : ℝ) := by ring
  have hsqrt : 1 ≤ Real.sqrt a := by
    have ha1 : (1 : ℝ) ≤ a := by dsimp [a]; linarith
    simpa using (Real.sqrt_le_sqrt ha1 : Real.sqrt 1 ≤ Real.sqrt a)
  have hexp : 1 ≤ (Real.exp 1) ^ c :=
    Real.one_le_rpow (Real.one_le_exp (by norm_num)) hc0
  have hgain : 1 ≤ Real.sqrt a * (Real.exp 1) ^ c := by
    simpa only [one_mul] using
      (mul_le_mul hsqrt hexp (by norm_num : (0 : ℝ) ≤ 1)
        (Real.sqrt_nonneg a))
  have htarget : (12 : ℝ) ^ sides * T ^ c ≤
      (12 : ℝ) ^ sides * Real.sqrt a * (Real.exp 1 * T) ^ c := by
    rw [Real.mul_rpow (Real.exp_nonneg 1) hT.le]
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hgain (Real.rpow_nonneg hT.le c))
      (by positivity : 0 ≤ (12 : ℝ) ^ sides)
    simpa only [one_mul, mul_assoc] using h
  simpa only [a, b, c, q, Q, T, x] using hbase.trans htarget

end
end GinibreProducts
