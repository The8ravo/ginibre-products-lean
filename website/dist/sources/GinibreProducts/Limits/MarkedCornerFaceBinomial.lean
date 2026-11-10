import GinibreProducts.Estimates.ModerateBinomial
import GinibreProducts.Limits.MarkedCornerLattice

/-! The binomial envelope of the face sum with a separate marked corner. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits

open Estimates

theorem markedCornerFaceSum_le_binomial (d n : ℕ) (R : Finset (Fin d)) :
    singleFaceKernelSum d n (markedCornerFaceKernel R) ≤
      (44 : ℝ) ^ (d + 1) * Ring.multichoose (1 / 2 + (Rᶜ.card : ℝ) / 4) n := by
  classical
  have hcard : Rᶜ.card + R.card = d := by
    rw [add_comm]
    simp
  have hparam : ((Rᶜ.card + 2 : ℕ) : ℝ) / 4 = 1 / 2 + (Rᶜ.card : ℝ) / 4 := by
    push_cast
    ring
  apply (markedCornerFaceSum_le_mixed d n R).trans
  apply (mixedFaceConvolution_le_multichoose (Rᶜ.card + 2) R.card n (by omega)).trans
  rw [hparam]
  apply mul_le_mul_of_nonneg_right _ (multichoose_nonneg (by positivity) n)
  rw [pow_add (4 : ℝ) _ 2]
  calc
    _ ≤ ((44 : ℝ) ^ Rᶜ.card * 44) * 44 ^ R.card := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
        (by norm_num) (by positivity) (by positivity)
    _ = _ := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega

section Graph

variable {Face Edge : Type*} [Fintype Face] [Fintype Edge]

private theorem sum_markedDiagram_faceSides (d : Face → ℕ) (S : Edge × Bool ≃ FreeSide d) :
    (∑ f, d f) = 2 * Fintype.card Edge := by
  calc
    _ = Fintype.card (FreeSide d) := by simp [FreeSide, Fintype.card_sigma]
    _ = Fintype.card (Edge × Bool) := (Fintype.card_congr S).symm
    _ = _ := by simp [Fintype.card_prod, Nat.mul_comm]

variable [DecidableEq Edge] [DecidableEq Face]

/-- The geometric envelope of a mode is a product of explicit positive
binomial coefficients, one per labelled face. -/
theorem markedCornerGraphSum_le_prod_binomial (d : Face → ℕ) (S : Edge × Bool ≃ FreeSide d)
    (J : Finset Edge) (n : Face → ℕ) :
    markedCornerGraphSum d S J n ≤
      (44 : ℝ) ^ (2 * Fintype.card Edge + Fintype.card Face) *
        ∏ f, Ring.multichoose (1 / 2 + ((markedCornerRegularSides S J f)ᶜ.card : ℝ) / 4) (n f) := by
  classical
  apply (markedCornerGraphSum_le_prod_face d S J n).trans
  calc
    _ ≤ ∏ f, (44 : ℝ) ^ (d f + 1) *
        Ring.multichoose (1 / 2 + ((markedCornerRegularSides S J f)ᶜ.card : ℝ) / 4) (n f) := by
      apply Finset.prod_le_prod
      · intro f _
        unfold singleFaceKernelSum
        exact Finset.sum_nonneg fun m _ => Finset.prod_nonneg fun i _ =>
          markedCornerFaceKernel_nonneg _ i (singleFaceSideCount m i)
      · intro f _
        exact markedCornerFaceSum_le_binomial (d f) (n f) (markedCornerRegularSides S J f)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sum_markedDiagram_faceSides d S]
      simp

omit [DecidableEq Face] in
/-- The sum of the face exponents uses at most two sides per edge. -/
theorem markedCornerGraph_binomial_exponent_sum_le (d : Face → ℕ)
    (S : Edge × Bool ≃ FreeSide d) (J : Finset Edge) :
    (∑ f, ((1 / 2 : ℝ) + ((markedCornerRegularSides S J f)ᶜ.card : ℝ) / 4)) ≤
      (Fintype.card Face : ℝ) / 2 + (Fintype.card Edge : ℝ) / 2 := by
  have hside (f : Face) : ((markedCornerRegularSides S J f)ᶜ.card : ℝ) ≤ d f := by
    exact_mod_cast (show (markedCornerRegularSides S J f)ᶜ.card ≤ d f by
      simpa using Finset.card_le_univ ((markedCornerRegularSides S J f)ᶜ))
  calc
    _ ≤ ∑ f, ((1 / 2 : ℝ) + (d f : ℝ) / 4) := by
      apply Finset.sum_le_sum
      intro f _
      linarith [hside f]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.sum_div, ← Nat.cast_sum, sum_markedDiagram_faceSides d S]
      push_cast
      ring

end Graph

end GinibreProducts.Limits
