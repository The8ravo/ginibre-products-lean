import GinibreProducts.Estimates.SingularBinomial
import GinibreProducts.Estimates.QuarterSmall
import GinibreProducts.Estimates.FaceArithmetic
import GinibreProducts.Estimates.KernelReordering
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The manuscript's face convolution bound, uniformly in both the number of
singular sides and the number of regular sides. The numerical constant is
explicit and independent of face length and graph complexity.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts
noncomputable section

/-- The growth factor on the right side of the manuscript estimate. -/
def faceGrowthTarget (singular n : ℕ) : ℝ :=
  let c : ℝ := (singular : ℝ) / 4
  Real.sqrt (c + 1) *
    (Real.exp 1 * (1 + (n : ℝ) / (c + 1))) ^ c

lemma faceGrowthTarget_nonneg (singular n : ℕ) :
    0 ≤ faceGrowthTarget singular n := by
  unfold faceGrowthTarget
  positivity

@[simp] lemma faceGrowthTarget_zero (n : ℕ) : faceGrowthTarget 0 n = 1 := by
  norm_num [faceGrowthTarget]

private lemma faceQuarterCeil_small {singular : ℕ}
    (hs : 0 < singular) (hsmall : singular < 4) :
    faceQuarterCeil singular = 1 := by
  unfold faceQuarterCeil
  omega

/-- For one, two, or three singular sides, the stable exponent remains at
least `-3/4`, and every regular side costs at most `22`. -/
private theorem mixedFaceConvolution_small_bound
    (singular regular n : ℕ) (hs : 0 < singular) (hsmall : singular < 4) :
    (n : ℝ) * mixedFaceConvolution singular regular n ≤
      (1024 : ℝ) ^ (singular + regular) * faceGrowthTarget singular n := by
  let c : ℝ := (singular : ℝ) / 4
  have hsR : (1 : ℝ) ≤ (singular : ℝ) := by
    have h : 1 ≤ singular := hs
    exact_mod_cast h
  have he : -(3 : ℝ) / 4 ≤ c - 1 := by
    dsimp [c]
    linarith
  have hfour : (4 : ℝ) ≤ (4 : ℝ) ^ singular := by
    have hsNat : 1 ≤ singular := hs
    simpa only [pow_one] using
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hsNat)
  have hconstant : (4 : ℝ) ^ singular * 4 ≤ (16 : ℝ) ^ singular := by
    calc
      (4 : ℝ) ^ singular * 4 ≤
          (4 : ℝ) ^ singular * (4 : ℝ) ^ singular :=
        mul_le_mul_of_nonneg_left hfour (by positivity)
      _ = (16 : ℝ) ^ singular := by
        rw [show (16 : ℝ) = 4 * 4 by norm_num, mul_pow]
  have hsing (m : ℕ) : singularFaceConvolution singular m ≤
      (16 : ℝ) ^ singular * fractionalWeight (c - 1) m := by
    have hq := generalizedQuarterCoeff_small_bound singular m hs hsmall
    change generalizedQuarterCoeff singular m ≤
      4 * (((m : ℝ) + 1) ^ (c - 1)) at hq
    calc
      singularFaceConvolution singular m ≤
          (4 : ℝ) ^ singular * generalizedQuarterCoeff singular m :=
        singularFaceConvolution_le_generalizedQuarterCoeff singular m
      _ ≤ (4 : ℝ) ^ singular *
          (4 * (((m : ℝ) + 1) ^ (c - 1))) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
      _ = ((4 : ℝ) ^ singular * 4) *
          (((m : ℝ) + 1) ^ (c - 1)) := by ring
      _ ≤ (16 : ℝ) ^ singular *
          (((m : ℝ) + 1) ^ (c - 1)) :=
        mul_le_mul_of_nonneg_right hconstant
          (Real.rpow_nonneg (by positivity) _)
      _ = (16 : ℝ) ^ singular * fractionalWeight (c - 1) m := rfl
  have htransfer := mixedFaceConvolution_le_of_singular_bound
    singular regular (c - 1) ((16 : ℝ) ^ singular) he (by positivity) hsing n
  have hq : faceQuarterCeil singular = 1 := faceQuarterCeil_small hs hsmall
  have harith := face_convolution_arithmetic_bound singular n hs
  dsimp only at harith
  rw [hq] at harith
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one] at harith
  simp only [mul_assoc] at harith
  change (n : ℝ) * (((n : ℝ) + 1) ^ (c - 1)) ≤
      (12 : ℝ) ^ singular * faceGrowthTarget singular n at harith
  have hcoeff : (22 : ℝ) ^ regular *
      ((16 : ℝ) ^ singular * (12 : ℝ) ^ singular) ≤
        (1024 : ℝ) ^ (singular + regular) := by
    calc
      (22 : ℝ) ^ regular * ((16 : ℝ) ^ singular * (12 : ℝ) ^ singular)
          = (22 : ℝ) ^ regular * (192 : ℝ) ^ singular := by
            rw [← mul_pow]
            norm_num
      _ ≤ (1024 : ℝ) ^ regular * (1024 : ℝ) ^ singular :=
        mul_le_mul
          (pow_le_pow_left₀ (by norm_num) (by norm_num) regular)
          (pow_le_pow_left₀ (by norm_num) (by norm_num) singular)
          (by positivity) (by positivity)
      _ = (1024 : ℝ) ^ (singular + regular) := by
        rw [pow_add]
        ring
  calc
    (n : ℝ) * mixedFaceConvolution singular regular n
        ≤ (n : ℝ) *
          ((22 : ℝ) ^ regular * (16 : ℝ) ^ singular *
            fractionalWeight (c - 1) n) :=
          mul_le_mul_of_nonneg_left htransfer (Nat.cast_nonneg n)
    _ = ((22 : ℝ) ^ regular * (16 : ℝ) ^ singular) *
          ((n : ℝ) * (((n : ℝ) + 1) ^ (c - 1))) := by
            unfold fractionalWeight
            ring
    _ ≤ ((22 : ℝ) ^ regular * (16 : ℝ) ^ singular) *
          ((12 : ℝ) ^ singular * faceGrowthTarget singular n) :=
          mul_le_mul_of_nonneg_left harith (by positivity)
    _ = ((22 : ℝ) ^ regular *
          ((16 : ℝ) ^ singular * (12 : ℝ) ^ singular)) *
          faceGrowthTarget singular n := by ring
    _ ≤ (1024 : ℝ) ^ (singular + regular) *
          faceGrowthTarget singular n :=
          mul_le_mul_of_nonneg_right hcoeff
            (faceGrowthTarget_nonneg singular n)

private lemma faceQuarterCeil_block (b remainder : ℕ) (hr : remainder < 4) :
    faceQuarterCeil (4 * b + remainder) =
      if remainder = 0 then b else b + 1 := by
  unfold faceQuarterCeil
  split_ifs with hz <;> omega

/-- The marked factorial envelope from complete blocks of four singular
sides.  The possible final block contributes at most one extra factor `b`,
which is absorbed by the fixed exponential constant. -/
private theorem face_block_arithmetic_bound
    (b remainder n : ℕ) (hb : 0 < b) (hr : remainder < 4) :
    let singular := 4 * b + remainder
    let c : ℝ := (singular : ℝ) / 4
    (2 * (4 : ℝ) ^ singular / ((b - 1).factorial : ℝ)) *
        (n : ℝ) * shiftedFractionalWeight b (c - 1) n ≤
      (768 : ℝ) ^ singular * faceGrowthTarget singular n := by
  dsimp only
  let singular : ℕ := 4 * b + remainder
  let c : ℝ := (singular : ℝ) / 4
  let q : ℕ := faceQuarterCeil singular
  let F : ℝ := faceGrowthTarget singular n
  let x : ℝ := n
  let y : ℝ := (n : ℝ) + (b : ℝ)
  let fac : ℝ := ((b - 1).factorial : ℝ)
  have hs : 0 < singular := by dsimp [singular]; omega
  have hbs : b ≤ singular := by dsimp [singular]; omega
  have hfac : 0 < fac := by dsimp [fac]; positivity
  have hF : 0 ≤ F := faceGrowthTarget_nonneg singular n
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by
    have h : 1 ≤ b := hb
    exact_mod_cast h
  have hq : q = b ∨ q = b + 1 := by
    dsimp [q, singular]
    rw [faceQuarterCeil_block b remainder hr]
    split_ifs <;> simp
  have harith := face_convolution_arithmetic_bound singular n hs
  dsimp only at harith
  simp only [mul_assoc] at harith
  change x * (((n : ℝ) + (q : ℝ)) ^ (c - 1)) /
      ((q - 1).factorial : ℝ) ≤ (12 : ℝ) ^ singular * F at harith
  have hquot : x * y ^ (c - 1) / fac ≤
      (b : ℝ) * ((12 : ℝ) ^ singular * F) := by
    rcases hq with hq | hq
    · rw [hq] at harith
      change x * y ^ (c - 1) / fac ≤ (12 : ℝ) ^ singular * F at harith
      calc
        x * y ^ (c - 1) / fac ≤ (12 : ℝ) ^ singular * F := harith
        _ ≤ (b : ℝ) * ((12 : ℝ) ^ singular * F) := by
          have hpos : 0 ≤ (12 : ℝ) ^ singular * F := by positivity
          simpa only [one_mul] using
            (mul_le_mul_of_nonneg_right hbR hpos)
    · have hcformula : c = (b : ℝ) + (remainder : ℝ) / 4 := by
        dsimp [c, singular]
        push_cast
        ring
      have he : 0 ≤ c - 1 := by
        rw [hcformula]
        have hr0 : (0 : ℝ) ≤ (remainder : ℝ) := Nat.cast_nonneg _
        linarith
      have hbase : y ≤ (n : ℝ) + ((b + 1 : ℕ) : ℝ) := by
        dsimp [y]
        push_cast
        linarith
      have hpow : y ^ (c - 1) ≤
          ((n : ℝ) + ((b + 1 : ℕ) : ℝ)) ^ (c - 1) :=
        Real.rpow_le_rpow (by dsimp [y]; positivity) hbase he
      have hnum : x * y ^ (c - 1) ≤
          x * (((n : ℝ) + ((b + 1 : ℕ) : ℝ)) ^ (c - 1)) :=
        mul_le_mul_of_nonneg_left hpow (by dsimp [x]; positivity)
      have hbpred : b - 1 + 1 = b := by omega
      have hfacNat : b.factorial = b * (b - 1).factorial := by
        simpa only [hbpred] using Nat.factorial_succ (b - 1)
      have hfacEq : (b.factorial : ℝ) = (b : ℝ) * fac := by
        dsimp [fac]
        exact_mod_cast hfacNat
      have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
      have hident :
          x * (((n : ℝ) + ((b + 1 : ℕ) : ℝ)) ^ (c - 1)) / fac =
          (b : ℝ) *
            (x * (((n : ℝ) + ((b + 1 : ℕ) : ℝ)) ^ (c - 1)) /
              (b.factorial : ℝ)) := by
        rw [hfacEq]
        field_simp [hbpos.ne', hfac.ne']
        <;> ring
      rw [hq] at harith
      have hqpred : b + 1 - 1 = b := by omega
      rw [hqpred] at harith
      have harith' : x * (((n : ℝ) + ((b + 1 : ℕ) : ℝ)) ^ (c - 1)) /
          (b.factorial : ℝ) ≤ (12 : ℝ) ^ singular * F := harith
      calc
        x * y ^ (c - 1) / fac ≤
            x * (((n : ℝ) + ((b + 1 : ℕ) : ℝ)) ^ (c - 1)) / fac :=
          div_le_div_of_nonneg_right hnum hfac.le
        _ = (b : ℝ) *
            (x * (((n : ℝ) + ((b + 1 : ℕ) : ℝ)) ^ (c - 1)) /
              (b.factorial : ℝ)) := hident
        _ ≤ (b : ℝ) * ((12 : ℝ) ^ singular * F) :=
          mul_le_mul_of_nonneg_left harith' hbpos.le
  have hconstant := face_block_constant_absorb hs hb hbs
  calc
    (2 * (4 : ℝ) ^ singular / fac) * x * shiftedFractionalWeight b (c - 1) n
        = (2 * (4 : ℝ) ^ singular) * (x * y ^ (c - 1) / fac) := by
          unfold shiftedFractionalWeight
          dsimp [y]
          ring
    _ ≤ (2 * (4 : ℝ) ^ singular) *
          ((b : ℝ) * ((12 : ℝ) ^ singular * F)) :=
        mul_le_mul_of_nonneg_left hquot (by positivity)
    _ = ((2 : ℝ) * (b : ℝ) * (4 : ℝ) ^ singular) *
          ((12 : ℝ) ^ singular * F) := by ring
    _ ≤ (64 : ℝ) ^ singular * ((12 : ℝ) ^ singular * F) :=
        mul_le_mul_of_nonneg_right hconstant (by positivity)
    _ = (768 : ℝ) ^ singular * F := by
      rw [show (768 : ℝ) = 64 * 12 by norm_num, mul_pow]
      ring

/-- Growing-size bound for at least one complete four-side block. -/
private theorem mixedFaceConvolution_large_bound
    (b remainder regular n : ℕ) (hb : 0 < b) (hr : remainder < 4) :
    let singular := 4 * b + remainder
    (n : ℝ) * mixedFaceConvolution singular regular n ≤
      (1024 : ℝ) ^ (singular + regular) * faceGrowthTarget singular n := by
  dsimp only
  let singular : ℕ := 4 * b + remainder
  let c : ℝ := (singular : ℝ) / 4
  let e : ℝ := (b : ℝ) - 1 + (remainder : ℝ) / 4
  let A : ℝ := 2 * (4 : ℝ) ^ singular / ((b - 1).factorial : ℝ)
  have hbone : 1 ≤ b := hb
  have heEq : e = c - 1 := by
    dsimp [e, c, singular]
    push_cast
    ring
  have he : 0 ≤ e := by
    dsimp [e]
    have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbone
    have hrR : (0 : ℝ) ≤ (remainder : ℝ) := Nat.cast_nonneg _
    linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsing (m : ℕ) : singularFaceConvolution singular m ≤
      A * shiftedFractionalWeight b e m := by
    have h := singularFaceConvolution_shifted_factorial_bound
      b remainder m hbone hr
    change singularFaceConvolution singular m ≤
      A * shiftedFractionalWeight b e m at h
    exact h
  have htransfer := mixedFaceConvolution_le_of_shifted_singular_bound
    singular regular b e A he hA hsing n
  have harith := face_block_arithmetic_bound b remainder n hb hr
  change A * (n : ℝ) * shiftedFractionalWeight b (c - 1) n ≤
      (768 : ℝ) ^ singular * faceGrowthTarget singular n at harith
  rw [heEq] at htransfer
  have hcoeff : (3 : ℝ) ^ regular * (768 : ℝ) ^ singular ≤
      (1024 : ℝ) ^ (singular + regular) := by
    calc
      (3 : ℝ) ^ regular * (768 : ℝ) ^ singular
          ≤ (1024 : ℝ) ^ regular * (1024 : ℝ) ^ singular :=
            mul_le_mul
              (pow_le_pow_left₀ (by norm_num) (by norm_num) regular)
              (pow_le_pow_left₀ (by norm_num) (by norm_num) singular)
              (by positivity) (by positivity)
      _ = (1024 : ℝ) ^ (singular + regular) := by
        rw [pow_add]
        ring
  calc
    (n : ℝ) * mixedFaceConvolution singular regular n
        ≤ (n : ℝ) *
          ((3 : ℝ) ^ regular * A * shiftedFractionalWeight b (c - 1) n) :=
            mul_le_mul_of_nonneg_left htransfer (Nat.cast_nonneg n)
    _ = (3 : ℝ) ^ regular *
          (A * (n : ℝ) * shiftedFractionalWeight b (c - 1) n) := by ring
    _ ≤ (3 : ℝ) ^ regular *
          ((768 : ℝ) ^ singular * faceGrowthTarget singular n) :=
            mul_le_mul_of_nonneg_left harith (by positivity)
    _ = ((3 : ℝ) ^ regular * (768 : ℝ) ^ singular) *
          faceGrowthTarget singular n := by ring
    _ ≤ (1024 : ℝ) ^ (singular + regular) * faceGrowthTarget singular n :=
      mul_le_mul_of_nonneg_right hcoeff
        (faceGrowthTarget_nonneg singular n)

/-- Uniform face convolution estimate, with one marked point on the face.
The constant is absolute for arbitrarily many singular and regular sides. -/
theorem nat_mul_mixedFaceConvolution_le
    (singular regular n : ℕ) :
    (n : ℝ) * mixedFaceConvolution singular regular n ≤
      (1024 : ℝ) ^ (singular + regular) * faceGrowthTarget singular n := by
  by_cases hs0 : singular = 0
  · subst singular
    rw [mixedFaceConvolution_zero_singular]
    have h := nat_mul_regularFaceConvolution_le regular n
    have h24 : sideConvolutionConstant ^ regular ≤ (24 : ℝ) ^ regular :=
      pow_le_pow_left₀ sideConvolutionConstant_pos.le
        sideConvolutionConstant_le_twenty_four regular
    have h1024 : (24 : ℝ) ^ regular ≤ (1024 : ℝ) ^ regular :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) regular
    simpa only [zero_add, faceGrowthTarget_zero, mul_one] using
      h.trans (h24.trans h1024)
  · have hs : 0 < singular := Nat.pos_of_ne_zero hs0
    by_cases hsmall : singular < 4
    · exact mixedFaceConvolution_small_bound singular regular n hs hsmall
    · let b : ℕ := singular / 4
      let remainder : ℕ := singular % 4
      have hb : 0 < b := by dsimp [b]; omega
      have hr : remainder < 4 := by dsimp [remainder]; omega
      have hsum : singular = 4 * b + remainder := by
        dsimp [b, remainder]
        omega
      have h := mixedFaceConvolution_large_bound b remainder regular n hb hr
      dsimp only at h
      rw [← hsum] at h
      exact h

/-- The same bound for the literal ordered side-assignment sum in the paper. -/
theorem side_convolution_estimate
    (singular regular n : ℕ) :
    (n : ℝ) *
      (∑ x ∈ Finset.Nat.antidiagonalTuple
          (List.replicate singular singularSideWeight ++
            List.replicate regular sideWeight).length n,
        ∏ i : Fin (List.replicate singular singularSideWeight ++
            List.replicate regular sideWeight).length,
          ((List.replicate singular singularSideWeight ++
            List.replicate regular sideWeight).get i) (x i)) ≤
      (1024 : ℝ) ^ (singular + regular) * faceGrowthTarget singular n := by
  rw [singularFirst_tuple_sum_eq_mixed]
  exact nat_mul_mixedFaceConvolution_le singular regular n

end
end GinibreProducts
