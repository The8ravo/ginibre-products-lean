import GinibreProducts.Estimates.QuarterBinomial
import GinibreProducts.Estimates.SingularConvolution

/-! Exact generalized-binomial majorants for singular face convolutions.
The bound is valid for every number of singular factors. -/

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

end

end GinibreProducts
