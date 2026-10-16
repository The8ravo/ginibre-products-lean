import GinibreProducts.Estimates.QuarterBinomial
import GinibreProducts.Estimates.SingularConvolution

/-! Exact generalized-binomial majorants for singular face convolutions.
The first bound is valid for every number of singular factors.  The second
retains the factorial denominator needed when that number grows. -/

set_option autoImplicit false

open scoped BigOperators

namespace GinibreProducts

noncomputable section

theorem singularFaceConvolution_le_generalizedQuarterCoeff (s n : ℕ) :
    singularFaceConvolution s n ≤
      (4 : ℝ) ^ s * generalizedQuarterCoeff s n := by
  induction s generalizing n with
  | zero =>
    simp [singularFaceConvolution_zero]
  | succ s ih =>
    rw [singularFaceConvolution_succ]
    calc
      (∑ i ∈ Finset.range (n + 1),
          singularSideWeight i * singularFaceConvolution s (n - i)) ≤
          ∑ i ∈ Finset.range (n + 1),
            (4 * generalizedQuarterCoeff 1 i) *
              (4 ^ s * generalizedQuarterCoeff s (n - i)) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul
          (singularSideWeight_le_four_generalized i) (ih (n - i))
          (singularFaceConvolution_nonneg s (n - i))
          (mul_nonneg (by norm_num) (generalizedQuarterCoeff_nonneg 1 i))
      _ = 4 ^ (s + 1) *
            (∑ i ∈ Finset.range (n + 1),
              generalizedQuarterCoeff 1 i * generalizedQuarterCoeff s (n - i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_succ]
        ring
      _ = 4 ^ (s + 1) * generalizedQuarterCoeff (s + 1) n := by
        rw [← generalizedQuarterCoeff_add 1 s n]
        simp only [Nat.add_comm]

/-- Growing-factor estimate with an explicit factorial denominator.
The residue `r` is the number of unmatched quarter exponents, and is less
than four. -/
theorem singularFaceConvolution_factorial_bound
    (q r n : ℕ) (hq : 1 ≤ q) (hr : r < 4) :
    singularFaceConvolution (4 * q + r) n ≤
      2 * (4 : ℝ) ^ (4 * q + r) *
        (((n + q : ℕ) : ℝ) ^ (q - 1) / ((q - 1).factorial : ℝ)) *
          (((n + q : ℕ) : ℝ) ^ ((r : ℝ) / 4)) := by
  have hgen := generalizedQuarterCoeff_factorial_bound q r n hq hr
  have hfirst := singularFaceConvolution_le_generalizedQuarterCoeff
    (4 * q + r) n
  have hmul := mul_le_mul_of_nonneg_left hgen
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (4 * q + r))
  calc
    singularFaceConvolution (4 * q + r) n ≤
        (4 : ℝ) ^ (4 * q + r) * generalizedQuarterCoeff (4 * q + r) n := hfirst
    _ ≤ (4 : ℝ) ^ (4 * q + r) *
          (2 * (((n + q : ℕ) : ℝ) ^ (q - 1) / ((q - 1).factorial : ℝ)) *
            (((n + q : ℕ) : ℝ) ^ ((r : ℝ) / 4))) := hmul
    _ = 2 * (4 : ℝ) ^ (4 * q + r) *
          (((n + q : ℕ) : ℝ) ^ (q - 1) / ((q - 1).factorial : ℝ)) *
            (((n + q : ℕ) : ℝ) ^ ((r : ℝ) / 4)) := by ring

/-- The same estimate in the shifted envelope used by the regular-side
stability theorem.  Every parameter in this inequality is explicit. -/
theorem singularFaceConvolution_shifted_factorial_bound
    (q r n : ℕ) (hq : 1 ≤ q) (hr : r < 4) :
    singularFaceConvolution (4 * q + r) n ≤
      (2 * (4 : ℝ) ^ (4 * q + r) / ((q - 1).factorial : ℝ)) *
        shiftedFractionalWeight q ((q : ℝ) - 1 + (r : ℝ) / 4) n := by
  let B : ℝ := ((n + q : ℕ) : ℝ)
  have hB : 0 < B := by
    dsimp [B]
    exact_mod_cast (by omega : 0 < n + q)
  have hexp : B ^ (q - 1) * B ^ ((r : ℝ) / 4) =
      B ^ ((q : ℝ) - 1 + (r : ℝ) / 4) := by
    calc
      B ^ (q - 1) * B ^ ((r : ℝ) / 4) =
          B ^ (((q - 1 : ℕ) : ℝ)) * B ^ ((r : ℝ) / 4) := by
            rw [Real.rpow_natCast]
      _ = B ^ (((q - 1 : ℕ) : ℝ) + (r : ℝ) / 4) :=
        (Real.rpow_add hB _ _).symm
      _ = B ^ ((q : ℝ) - 1 + (r : ℝ) / 4) := by
        congr 1
        rw [Nat.cast_sub hq]
        norm_num
  have hraw := singularFaceConvolution_factorial_bound q r n hq hr
  change singularFaceConvolution (4 * q + r) n ≤
    2 * (4 : ℝ) ^ (4 * q + r) * (B ^ (q - 1) / ((q - 1).factorial : ℝ)) *
      B ^ ((r : ℝ) / 4) at hraw
  calc
    singularFaceConvolution (4 * q + r) n ≤
        2 * (4 : ℝ) ^ (4 * q + r) * (B ^ (q - 1) / ((q - 1).factorial : ℝ)) *
          B ^ ((r : ℝ) / 4) := hraw
    _ = (2 * (4 : ℝ) ^ (4 * q + r) / ((q - 1).factorial : ℝ)) *
          (B ^ (q - 1) * B ^ ((r : ℝ) / 4)) := by ring
    _ = (2 * (4 : ℝ) ^ (4 * q + r) / ((q - 1).factorial : ℝ)) *
          shiftedFractionalWeight q ((q : ℝ) - 1 + (r : ℝ) / 4) n := by
      rw [hexp]
      simp only [shiftedFractionalWeight, B, Nat.cast_add]

/-- The marked-face version gains one power of the total face length. -/
theorem nat_mul_singularFaceConvolution_shifted_factorial_bound
    (q r n : ℕ) (hq : 1 ≤ q) (hr : r < 4) :
    (n : ℝ) * singularFaceConvolution (4 * q + r) n ≤
      (2 * (4 : ℝ) ^ (4 * q + r) / ((q - 1).factorial : ℝ)) *
        (((n + q : ℕ) : ℝ) ^ ((q : ℝ) + (r : ℝ) / 4)) := by
  let B : ℝ := ((n + q : ℕ) : ℝ)
  let A : ℝ := 2 * (4 : ℝ) ^ (4 * q + r) / ((q - 1).factorial : ℝ)
  let e : ℝ := (q : ℝ) - 1 + (r : ℝ) / 4
  have hB : 0 < B := by
    dsimp [B]
    exact_mod_cast (by omega : 0 < n + q)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hbase : (n : ℝ) ≤ B := by
    dsimp [B]
    exact_mod_cast (Nat.le_add_right n q)
  have hraw := singularFaceConvolution_shifted_factorial_bound q r n hq hr
  have hrawB : singularFaceConvolution (4 * q + r) n ≤ A * B ^ e := by
    simpa only [A, B, e, shiftedFractionalWeight, Nat.cast_add] using hraw
  calc
    (n : ℝ) * singularFaceConvolution (4 * q + r) n ≤
        (n : ℝ) * (A * B ^ e) :=
      mul_le_mul_of_nonneg_left hrawB (Nat.cast_nonneg n)
    _ ≤ B * (A * B ^ e) :=
      mul_le_mul_of_nonneg_right hbase
        (mul_nonneg hA (Real.rpow_nonneg hB.le e))
    _ = A * B ^ (e + 1) := by
      rw [Real.rpow_add hB e 1]
      simp only [Real.rpow_one]
      ring
    _ = A * B ^ ((q : ℝ) + (r : ℝ) / 4) := by
      congr 1
      congr 1
      dsimp [e]
      ring
    _ = (2 * (4 : ℝ) ^ (4 * q + r) / ((q - 1).factorial : ℝ)) *
          (((n + q : ℕ) : ℝ) ^ ((q : ℝ) + (r : ℝ) / 4)) := rfl

end

end GinibreProducts
