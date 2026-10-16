import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Arithmetic in the moderate-defect range

The exponent `k` in the graph bound may range from zero to `3h`.  The
elementary inequality below controls the factor `(h / (k+1))^k` uniformly
over that whole range.  It is a direct consequence of `log x ≤ x`, and is
valid without restricting `k` relative to `h`.
-/

set_option autoImplicit false

namespace GinibreProducts.Tails
noncomputable section

/-- Uniformly in `k`, the potentially large ratio factor in the moderate
defect estimate costs at most an exponential in the defect. -/
theorem ratio_pow_le_exp (h k : ℕ) (hh : 0 < h) :
    (((h : ℝ) / ((k : ℝ) + 1)) ^ k) ≤ Real.exp (h : ℝ) := by
  have hhR : 0 < (h : ℝ) := Nat.cast_pos.mpr hh
  have hkR : 0 < (k : ℝ) + 1 := by positivity
  have hr : 0 < (h : ℝ) / ((k : ℝ) + 1) := div_pos hhR hkR
  have hlog := Real.log_le_self (le_of_lt hr)
  have hkNonneg : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hfrac :
      (k : ℝ) * ((h : ℝ) / ((k : ℝ) + 1)) ≤ (h : ℝ) := by
    have hk_le : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have hratio : (k : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
      (div_le_one hkR).2 hk_le
    calc
      (k : ℝ) * ((h : ℝ) / ((k : ℝ) + 1)) =
          (h : ℝ) * ((k : ℝ) / ((k : ℝ) + 1)) := by ring
      _ ≤ (h : ℝ) * 1 := mul_le_mul_of_nonneg_left hratio hhR.le
      _ = (h : ℝ) := mul_one _
  have hlogmul :
      Real.log ((h : ℝ) / ((k : ℝ) + 1)) * (k : ℝ) ≤ (h : ℝ) := by
    calc
      Real.log ((h : ℝ) / ((k : ℝ) + 1)) * (k : ℝ) ≤
          ((h : ℝ) / ((k : ℝ) + 1)) * (k : ℝ) :=
        mul_le_mul_of_nonneg_right hlog hkNonneg
      _ = (k : ℝ) * ((h : ℝ) / ((k : ℝ) + 1)) := by ring
      _ ≤ (h : ℝ) := hfrac
  have hexp := Real.exp_le_exp.mpr hlogmul
  simpa only [Real.exp_mul, Real.exp_log hr, Real.rpow_natCast] using hexp

/-- Equivalent integral-power form, useful when clearing the denominator
of the ratio in a graph-count estimate. -/
theorem defect_power_le_exp (h k : ℕ) (hh : 0 < h) :
    (h : ℝ) ^ k ≤ Real.exp (h : ℝ) * ((k : ℝ) + 1) ^ k := by
  have hd : 0 < ((k : ℝ) + 1) ^ k := pow_pos (by positivity) _
  have hb := ratio_pow_le_exp h k hh
  rw [div_pow] at hb
  exact (div_le_iff₀ hd).mp hb

/-- The half-power form appears directly after the exponent cancellation in
the manuscript. -/
theorem ratio_half_power_le_exp (h k : ℕ) (hh : 0 < h) :
    (((h : ℝ) / ((k : ℝ) + 1)) ^ ((k : ℝ) / 2)) ≤
      Real.exp ((h : ℝ) / 2) := by
  have hhR : 0 < (h : ℝ) := Nat.cast_pos.mpr hh
  have hkR : 0 < (k : ℝ) + 1 := by positivity
  have hr : 0 < (h : ℝ) / ((k : ℝ) + 1) := div_pos hhR hkR
  have hlog := Real.log_le_self (le_of_lt hr)
  have hkNonneg : 0 ≤ (k : ℝ) / 2 := by positivity
  have hfrac :
      ((h : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) / 2) ≤ (h : ℝ) / 2 := by
    have hk_le : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have hratio : (k : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
      (div_le_one hkR).2 hk_le
    have hmul := mul_le_mul_of_nonneg_left hratio hhR.le
    calc
      ((h : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) / 2) =
          ((h : ℝ) * ((k : ℝ) / ((k : ℝ) + 1))) / 2 := by ring
      _ ≤ ((h : ℝ) * 1) / 2 := by nlinarith [hmul]
      _ = (h : ℝ) / 2 := by ring
  have hlogmul :
      Real.log ((h : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) / 2) ≤
        (h : ℝ) / 2 := by
    exact (mul_le_mul_of_nonneg_right hlog hkNonneg).trans hfrac
  rw [Real.rpow_def_of_pos hr]
  exact Real.exp_le_exp.mpr hlogmul

/-- The whole cancellation of powers of the defect parameter is independent
of the number of paired edges. -/
theorem moderate_exponent_cancellation (h k : ℝ) :
    -((3 * h - k) / 2) + h - k / 2 = -h / 2 := by ring

/-- Exact factorization exposing the only potentially growing ratio.  The
variables are real here so the identity can be reused with several graph
counting conventions. -/
theorem moderate_kernel_factorization (c h t l k s : ℝ)
    (hc : 0 < c) (hh : 0 < h) (hl : 0 < l) :
    (c * h) ^ (-((3 * t - k) / 2)) * h ^ t *
        l ^ (-k / 2 + s / 2) =
      c ^ (-((3 * t - k) / 2)) * h ^ (-t / 2) *
        (h / l) ^ (k / 2) * l ^ (s / 2) := by
  simp only [Real.rpow_def_of_pos (mul_pos hc hh),
    Real.rpow_def_of_pos hh,
    Real.rpow_def_of_pos hl,
    Real.rpow_def_of_pos hc,
    Real.rpow_def_of_pos (div_pos hh hl),
    Real.log_mul (ne_of_gt hc) (ne_of_gt hh),
    Real.log_div (ne_of_gt hh) (ne_of_gt hl),
    ← Real.exp_add]
  congr 1
  ring

/-- The manuscript's moderate-defect kernel after replacing the edge scale
by `c * h`.  The estimate is uniform in all `0 ≤ k ≤ 3h`.  Its right-hand
side isolates the two sources of constants: the scale comparison and the
elementary logarithmic estimate. -/
theorem moderate_kernel_le (c a : ℝ) (h k s : ℕ)
    (hc : 0 < c) (hc1 : c ≤ 1) (hh : 0 < h)
    (hk : k ≤ 3 * h) (ha : c * (h : ℝ) ≤ a) :
    a ^ (-((3 * (h : ℝ) - (k : ℝ)) / 2)) *
        (h : ℝ) ^ (h : ℝ) *
          ((k : ℝ) + 1) ^ (-(k : ℝ) / 2 + (s : ℝ) / 2) ≤
      c ^ (-(3 * (h : ℝ)) / 2) *
        (h : ℝ) ^ (-(h : ℝ) / 2) *
          Real.exp ((h : ℝ) / 2) *
            (3 * (h : ℝ) + 1) ^ ((s : ℝ) / 2) := by
  let H : ℝ := h
  let Q : ℝ := k
  let S : ℝ := s
  let L : ℝ := Q + 1
  change a ^ (-((3 * H - Q) / 2)) * H ^ H * L ^ (-Q / 2 + S / 2) ≤
    c ^ (-(3 * H) / 2) * H ^ (-H / 2) *
      Real.exp (H / 2) * (3 * H + 1) ^ (S / 2)
  have hH : 0 < H := Nat.cast_pos.mpr hh
  have hQ : 0 ≤ Q := Nat.cast_nonneg _
  have hS : 0 ≤ S := Nat.cast_nonneg _
  have hL : 0 < L := by dsimp [L]; positivity
  have hkR : Q ≤ 3 * H := by
    dsimp [Q, H]
    exact_mod_cast hk
  have hscale : c * H ≤ a := ha
  have hA : a ^ (-((3 * H - Q) / 2)) ≤
      (c * H) ^ (-((3 * H - Q) / 2)) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hc hH) hscale (by linarith)
  have hcPow : c ^ (-((3 * H - Q) / 2)) ≤ c ^ (-(3 * H) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hc hc1 (by linarith)
  have hRatio : (H / L) ^ (Q / 2) ≤ Real.exp (H / 2) := by
    change (((h : ℝ) / ((k : ℝ) + 1)) ^ ((k : ℝ) / 2)) ≤
      Real.exp ((h : ℝ) / 2)
    exact ratio_half_power_le_exp h k hh
  have hLupper : L ≤ 3 * H + 1 := by linarith
  have hLPow : L ^ (S / 2) ≤ (3 * H + 1) ^ (S / 2) :=
    Real.rpow_le_rpow hL.le hLupper (by positivity)
  have hBpos : 0 ≤ H ^ (-H / 2) := (Real.rpow_pos_of_pos hH _).le
  have hCpos : 0 ≤ (H / L) ^ (Q / 2) :=
    (Real.rpow_pos_of_pos (div_pos hH hL) _).le
  have hDpos : 0 ≤ L ^ (S / 2) := (Real.rpow_pos_of_pos hL _).le
  have hAprimePos : 0 ≤ c ^ (-(3 * H) / 2) :=
    (Real.rpow_pos_of_pos hc _).le
  have hCprimePos : 0 ≤ Real.exp (H / 2) := (Real.exp_pos _).le
  have hAC :
      c ^ (-((3 * H - Q) / 2)) * (H / L) ^ (Q / 2) ≤
        c ^ (-(3 * H) / 2) * Real.exp (H / 2) := by
    calc
      c ^ (-((3 * H - Q) / 2)) * (H / L) ^ (Q / 2) ≤
          c ^ (-(3 * H) / 2) * (H / L) ^ (Q / 2) :=
        mul_le_mul_of_nonneg_right hcPow hCpos
      _ ≤ c ^ (-(3 * H) / 2) * Real.exp (H / 2) :=
        mul_le_mul_of_nonneg_left hRatio hAprimePos
  have hrest :
      H ^ H * L ^ (-Q / 2 + S / 2) ≥ 0 := by positivity
  calc
    a ^ (-((3 * H - Q) / 2)) * H ^ H * L ^ (-Q / 2 + S / 2) ≤
        (c * H) ^ (-((3 * H - Q) / 2)) * H ^ H *
          L ^ (-Q / 2 + S / 2) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hA (by positivity)) (by positivity)
    _ = c ^ (-((3 * H - Q) / 2)) * H ^ (-H / 2) *
          (H / L) ^ (Q / 2) * L ^ (S / 2) :=
      moderate_kernel_factorization c H H L Q S hc hH hL
    _ = H ^ (-H / 2) *
          (c ^ (-((3 * H - Q) / 2)) * (H / L) ^ (Q / 2)) *
            L ^ (S / 2) := by ring
    _ ≤ H ^ (-H / 2) *
          (c ^ (-(3 * H) / 2) * Real.exp (H / 2)) *
            (3 * H + 1) ^ (S / 2) := by
      have hstep := mul_le_mul_of_nonneg_left hAC hBpos
      have hstep' := mul_le_mul_of_nonneg_right hstep hDpos
      have hstep'' := mul_le_mul_of_nonneg_left hLPow
        (mul_nonneg hBpos (mul_nonneg hAprimePos hCprimePos))
      exact hstep'.trans hstep''
    _ = c ^ (-(3 * H) / 2) * H ^ (-H / 2) *
          Real.exp (H / 2) * (3 * H + 1) ^ (S / 2) := by ring

/-- Replacing `h` by `h+1` in the negative defect power costs at most
`2^(h/2)`. -/
theorem defect_base_shift (h : ℕ) (hh : 0 < h) :
    (h : ℝ) ^ (-(h : ℝ) / 2) ≤
      (2 : ℝ) ^ ((h : ℝ) / 2) *
        ((h : ℝ) + 1) ^ (-(h : ℝ) / 2) := by
  let H : ℝ := h
  change H ^ (-H / 2) ≤ (2 : ℝ) ^ (H / 2) * (H + 1) ^ (-H / 2)
  have hH : 0 < H := Nat.cast_pos.mpr hh
  have hHone : 1 ≤ H := by
    have hn : 1 ≤ h := hh
    change (1 : ℝ) ≤ (h : ℝ)
    exact_mod_cast hn
  have hHp : 0 < H + 1 := by positivity
  have hbound : H + 1 ≤ 2 * H := by linarith
  have hq : 0 ≤ H / 2 := by positivity
  have hpow : (H + 1) ^ (H / 2) ≤
      (2 : ℝ) ^ (H / 2) * H ^ (H / 2) := by
    calc
      (H + 1) ^ (H / 2) ≤ (2 * H) ^ (H / 2) :=
        Real.rpow_le_rpow hHp.le hbound hq
      _ = (2 : ℝ) ^ (H / 2) * H ^ (H / 2) :=
        Real.mul_rpow (by norm_num) hH.le
  have hdiv : (1 : ℝ) / H ^ (H / 2) ≤
      (2 : ℝ) ^ (H / 2) / (H + 1) ^ (H / 2) := by
    apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hH _)
      (Real.rpow_pos_of_pos hHp _)).2
    simpa only [one_mul] using hpow
  have hneg : -H / 2 = -(H / 2) := by ring
  simpa only [hneg, Real.rpow_neg hH.le, Real.rpow_neg hHp.le,
    one_div, one_mul, div_eq_mul_inv] using hdiv

/-- The polynomial factor from the possible edge counts is controlled by
the same shifted defect scale. -/
theorem three_edge_power_shift (h s : ℕ) :
    (3 * (h : ℝ) + 1) ^ ((s : ℝ) / 2) ≤
      (3 : ℝ) ^ ((s : ℝ) / 2) *
        ((h : ℝ) + 1) ^ ((s : ℝ) / 2) := by
  have hb : 3 * (h : ℝ) + 1 ≤ 3 * ((h : ℝ) + 1) := by linarith
  calc
    (3 * (h : ℝ) + 1) ^ ((s : ℝ) / 2) ≤
        (3 * ((h : ℝ) + 1)) ^ ((s : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) hb (by positivity)
    _ = (3 : ℝ) ^ ((s : ℝ) / 2) *
          ((h : ℝ) + 1) ^ ((s : ℝ) / 2) :=
      Real.mul_rpow (by norm_num) (by positivity)

/-- The kernel with the shifted defect base.  All dependence on the edge
count has disappeared from the upper bound. -/
theorem moderate_kernel_le_shifted (c a : ℝ) (h k s : ℕ)
    (hc : 0 < c) (hc1 : c ≤ 1) (hh : 0 < h)
    (hk : k ≤ 3 * h) (ha : c * (h : ℝ) ≤ a) :
    a ^ (-((3 * (h : ℝ) - (k : ℝ)) / 2)) *
        (h : ℝ) ^ (h : ℝ) *
          ((k : ℝ) + 1) ^ (-(k : ℝ) / 2 + (s : ℝ) / 2) ≤
      c ^ (-(3 * (h : ℝ)) / 2) *
        (2 : ℝ) ^ ((h : ℝ) / 2) *
          Real.exp ((h : ℝ) / 2) *
            (3 : ℝ) ^ ((s : ℝ) / 2) *
              ((h : ℝ) + 1) ^ (-(h : ℝ) / 2 + (s : ℝ) / 2) := by
  let H : ℝ := h
  let S : ℝ := s
  let B : ℝ := H + 1
  change a ^ (-((3 * H - (k : ℝ)) / 2)) * H ^ H *
      ((k : ℝ) + 1) ^ (-(k : ℝ) / 2 + S / 2) ≤
    c ^ (-(3 * H) / 2) * (2 : ℝ) ^ (H / 2) *
      Real.exp (H / 2) * (3 : ℝ) ^ (S / 2) *
        B ^ (-H / 2 + S / 2)
  have hB : 0 < B := by dsimp [B, H]; positivity
  have hshift : H ^ (-H / 2) ≤
      (2 : ℝ) ^ (H / 2) * B ^ (-H / 2) :=
    defect_base_shift h hh
  have hedge : (3 * H + 1) ^ (S / 2) ≤
      (3 : ℝ) ^ (S / 2) * B ^ (S / 2) :=
    three_edge_power_shift h s
  have hstep1 :
      c ^ (-(3 * H) / 2) * H ^ (-H / 2) *
          Real.exp (H / 2) * (3 * H + 1) ^ (S / 2) ≤
        c ^ (-(3 * H) / 2) *
            ((2 : ℝ) ^ (H / 2) * B ^ (-H / 2)) *
              Real.exp (H / 2) * (3 * H + 1) ^ (S / 2) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hshift (by positivity))
        (Real.exp_pos _).le)
      (by positivity)
  have hstep2 :
      c ^ (-(3 * H) / 2) *
          ((2 : ℝ) ^ (H / 2) * B ^ (-H / 2)) *
            Real.exp (H / 2) * (3 * H + 1) ^ (S / 2) ≤
        c ^ (-(3 * H) / 2) *
          ((2 : ℝ) ^ (H / 2) * B ^ (-H / 2)) *
            Real.exp (H / 2) *
              ((3 : ℝ) ^ (S / 2) * B ^ (S / 2)) := by
    exact mul_le_mul_of_nonneg_left hedge (by positivity)
  calc
    a ^ (-((3 * H - (k : ℝ)) / 2)) * H ^ H *
        ((k : ℝ) + 1) ^ (-(k : ℝ) / 2 + S / 2) ≤
          c ^ (-(3 * H) / 2) * H ^ (-H / 2) *
            Real.exp (H / 2) * (3 * H + 1) ^ (S / 2) :=
      moderate_kernel_le c a h k s hc hc1 hh hk ha
    _ ≤ c ^ (-(3 * H) / 2) *
          ((2 : ℝ) ^ (H / 2) * B ^ (-H / 2)) *
            Real.exp (H / 2) * (3 * H + 1) ^ (S / 2) := hstep1
    _ ≤ c ^ (-(3 * H) / 2) *
          ((2 : ℝ) ^ (H / 2) * B ^ (-H / 2)) *
            Real.exp (H / 2) *
              ((3 : ℝ) ^ (S / 2) * B ^ (S / 2)) := hstep2
    _ = c ^ (-(3 * H) / 2) * (2 : ℝ) ^ (H / 2) *
          Real.exp (H / 2) * (3 : ℝ) ^ (S / 2) *
            B ^ (-H / 2 + S / 2) := by
      rw [Real.rpow_add hB]
      ring

/-- An explicit constant for the arithmetic portion of the moderate-defect
graph bound.  The standing application has `0 < c ≤ 1`; the definition itself
is useful for every positive `c`. -/
def moderateKernelConstant (c : ℝ) (s : ℕ) : ℝ :=
  c ^ (-(3 : ℝ) / 2) * 2 * Real.exp 1 * (3 : ℝ) ^ s

theorem moderate_coefficient_le_constant_pow (c : ℝ) (h s : ℕ)
    (hc : 0 < c) (hh : 0 < h) :
    c ^ (-(3 * (h : ℝ)) / 2) *
        (2 : ℝ) ^ ((h : ℝ) / 2) *
          Real.exp ((h : ℝ) / 2) *
            (3 : ℝ) ^ ((s : ℝ) / 2) ≤
      (moderateKernelConstant c s) ^ h := by
  let H : ℝ := h
  let S : ℝ := s
  change c ^ (-(3 * H) / 2) * (2 : ℝ) ^ (H / 2) *
      Real.exp (H / 2) * (3 : ℝ) ^ (S / 2) ≤
        (moderateKernelConstant c s) ^ h
  have hH : 0 < H := Nat.cast_pos.mpr hh
  have hHone : 1 ≤ H := by
    have hn : 1 ≤ h := hh
    change (1 : ℝ) ≤ (h : ℝ)
    exact_mod_cast hn
  have hS : 0 ≤ S := Nat.cast_nonneg _
  have hA : c ^ (-(3 * H) / 2) =
      (c ^ (-(3 : ℝ) / 2)) ^ h := by
    calc
      c ^ (-(3 * H) / 2) = c ^ ((-(3 : ℝ) / 2) * H) := by congr 1; ring
      _ = (c ^ (-(3 : ℝ) / 2)) ^ h :=
        Real.rpow_mul_natCast hc.le _ _
  have hB : (2 : ℝ) ^ (H / 2) ≤ (2 : ℝ) ^ h := by
    calc
      (2 : ℝ) ^ (H / 2) ≤ (2 : ℝ) ^ H :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ h := Real.rpow_natCast _ _
  have hC : Real.exp (H / 2) ≤ (Real.exp 1) ^ h := by
    calc
      Real.exp (H / 2) ≤ Real.exp H :=
        Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 1) ^ h := by simp [H]
  have hD : (3 : ℝ) ^ (S / 2) ≤ ((3 : ℝ) ^ s) ^ h := by
    have hSh : S / 2 ≤ S * H := by
      have hmul : 0 ≤ S * (H - 1) :=
        mul_nonneg hS (by linarith)
      nlinarith
    calc
      (3 : ℝ) ^ (S / 2) ≤ (3 : ℝ) ^ (S * H) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hSh
      _ = ((3 : ℝ) ^ s) ^ h := by
        rw [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
        rw [Real.rpow_natCast]
  have hApos : 0 ≤ c ^ (-(3 * H) / 2) :=
    (Real.rpow_pos_of_pos hc _).le
  have hBpos : 0 ≤ (2 : ℝ) ^ h := by positivity
  have hCpos : 0 ≤ (Real.exp 1) ^ h := by positivity
  have hDpos : 0 ≤ (3 : ℝ) ^ (S / 2) := by positivity
  calc
    c ^ (-(3 * H) / 2) * (2 : ℝ) ^ (H / 2) *
        Real.exp (H / 2) * (3 : ℝ) ^ (S / 2) ≤
      c ^ (-(3 * H) / 2) * (2 : ℝ) ^ h *
        Real.exp (H / 2) * (3 : ℝ) ^ (S / 2) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hB hApos) (Real.exp_pos _).le)
        hDpos
    _ ≤ c ^ (-(3 * H) / 2) * (2 : ℝ) ^ h *
        (Real.exp 1) ^ h * (3 : ℝ) ^ (S / 2) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hC (mul_nonneg hApos hBpos)) hDpos
    _ ≤ c ^ (-(3 * H) / 2) * (2 : ℝ) ^ h *
        (Real.exp 1) ^ h * ((3 : ℝ) ^ s) ^ h := by
      exact mul_le_mul_of_nonneg_left hD
        (mul_nonneg (mul_nonneg hApos hBpos) hCpos)
    _ = (moderateKernelConstant c s) ^ h := by
      rw [hA]
      unfold moderateKernelConstant
      rw [mul_pow, mul_pow, mul_pow]

/-- Explicit manuscript-style bound for the moderate-defect arithmetic
kernel.  The constant depends only on the lower scale-comparison constant
`c` and the fixed number of traces `s`, and is uniform in `h` and `k`. -/
theorem moderate_kernel_le_constant_pow (c a : ℝ) (h k s : ℕ)
    (hc : 0 < c) (hc1 : c ≤ 1) (hh : 0 < h)
    (hk : k ≤ 3 * h) (ha : c * (h : ℝ) ≤ a) :
    a ^ (-((3 * (h : ℝ) - (k : ℝ)) / 2)) *
        (h : ℝ) ^ (h : ℝ) *
          ((k : ℝ) + 1) ^ (-(k : ℝ) / 2 + (s : ℝ) / 2) ≤
      (moderateKernelConstant c s) ^ h *
        ((h : ℝ) + 1) ^ (-(h : ℝ) / 2 + (s : ℝ) / 2) := by
  have hcoeff := moderate_coefficient_le_constant_pow c h s hc hh
  have hpow : 0 ≤
      ((h : ℝ) + 1) ^ (-(h : ℝ) / 2 + (s : ℝ) / 2) := by
    positivity
  exact (moderate_kernel_le_shifted c a h k s hc hc1 hh hk ha).trans
    (mul_le_mul_of_nonneg_right hcoeff hpow)

/-- The complete elementary estimate in the moderate-defect part of the
uniform graph bound, including its polynomial graph-count prefactor. -/
theorem moderate_arithmetic_bound (c a : ℝ) (h k s : ℕ)
    (hc : 0 < c) (hc1 : c ≤ 1) (hh : 0 < h)
    (hk : k ≤ 3 * h) (ha : c * (h : ℝ) ≤ a) :
    (h : ℝ) ^ (s + 2) *
      (a ^ (-((3 * (h : ℝ) - (k : ℝ)) / 2)) *
        (h : ℝ) ^ (h : ℝ) *
          ((k : ℝ) + 1) ^ (-(k : ℝ) / 2 + (s : ℝ) / 2)) ≤
      (moderateKernelConstant c s) ^ h *
        ((h : ℝ) + 1) ^
          (-(h : ℝ) / 2 + 3 * (s : ℝ) / 2 + 2) := by
  let H : ℝ := h
  let S : ℝ := s
  let B : ℝ := H + 1
  have hB : 0 < B := by dsimp [B, H]; positivity
  have hpref : H ^ (s + 2) ≤ B ^ (s + 2) := by
    exact pow_le_pow_left₀ (by positivity) (by dsimp [B]; linarith) _
  have hkernel := moderate_kernel_le_constant_pow c a h k s hc hc1 hh hk ha
  have hconstantPos : 0 < moderateKernelConstant c s := by
    unfold moderateKernelConstant
    positivity
  have hprodNonneg : 0 ≤
      (moderateKernelConstant c s) ^ h * B ^ (-H / 2 + S / 2) :=
    mul_nonneg (pow_nonneg hconstantPos.le _) (Real.rpow_pos_of_pos hB _).le
  have hcast : B ^ (s + 2) = B ^ (S + 2) := by
    rw [← Real.rpow_natCast]
    simp only [Nat.cast_add, Nat.cast_ofNat, S]
  have hcombine :
      B ^ (s + 2) * B ^ (-H / 2 + S / 2) =
        B ^ ((-H / 2 + S / 2) + (S + 2)) := by
    rw [hcast]
    rw [← Real.rpow_add hB]
    congr 1
    ring
  change
    H ^ (s + 2) *
      (a ^ (-((3 * H - (k : ℝ)) / 2)) * H ^ H *
        ((k : ℝ) + 1) ^ (-(k : ℝ) / 2 + S / 2)) ≤
      (moderateKernelConstant c s) ^ h *
        B ^ (-H / 2 + 3 * S / 2 + 2)
  calc
    H ^ (s + 2) *
        (a ^ (-((3 * H - (k : ℝ)) / 2)) * H ^ H *
          ((k : ℝ) + 1) ^ (-(k : ℝ) / 2 + S / 2)) ≤
      H ^ (s + 2) *
        ((moderateKernelConstant c s) ^ h * B ^ (-H / 2 + S / 2)) :=
      mul_le_mul_of_nonneg_left hkernel (by positivity)
    _ ≤ B ^ (s + 2) *
          ((moderateKernelConstant c s) ^ h * B ^ (-H / 2 + S / 2)) :=
      mul_le_mul_of_nonneg_right hpref hprodNonneg
    _ = (moderateKernelConstant c s) ^ h *
          B ^ ((-H / 2 + S / 2) + (S + 2)) := by
      calc
        B ^ (s + 2) *
            ((moderateKernelConstant c s) ^ h * B ^ (-H / 2 + S / 2)) =
          (moderateKernelConstant c s) ^ h *
            (B ^ (s + 2) * B ^ (-H / 2 + S / 2)) := by ring
        _ = (moderateKernelConstant c s) ^ h *
              B ^ ((-H / 2 + S / 2) + (S + 2)) := by rw [hcombine]
    _ = (moderateKernelConstant c s) ^ h *
          B ^ (-H / 2 + 3 * S / 2 + 2) := by
      have hexp : (-H / 2 + S / 2) + (S + 2) =
          -H / 2 + 3 * S / 2 + 2 := by ring
      rw [hexp]

/-- Version for an arbitrary positive scale-comparison constant. -/
theorem moderate_arithmetic_bound_of_pos (c a : ℝ) (h k s : ℕ)
    (hc : 0 < c) (hh : 0 < h)
    (hk : k ≤ 3 * h) (ha : c * (h : ℝ) ≤ a) :
    (h : ℝ) ^ (s + 2) *
      (a ^ (-((3 * (h : ℝ) - (k : ℝ)) / 2)) *
        (h : ℝ) ^ (h : ℝ) *
          ((k : ℝ) + 1) ^ (-(k : ℝ) / 2 + (s : ℝ) / 2)) ≤
      (moderateKernelConstant (min c 1) s) ^ h *
        ((h : ℝ) + 1) ^
          (-(h : ℝ) / 2 + 3 * (s : ℝ) / 2 + 2) := by
  have hmin : 0 < min c 1 := lt_min hc zero_lt_one
  have hminone : min c 1 ≤ 1 := min_le_right _ _
  have hminc : min c 1 ≤ c := min_le_left _ _
  have hscale : (min c 1) * (h : ℝ) ≤ a :=
    (mul_le_mul_of_nonneg_right hminc (Nat.cast_nonneg _)).trans ha
  exact moderate_arithmetic_bound (min c 1) a h k s
    hmin hminone hh hk hscale

end
end GinibreProducts.Tails
