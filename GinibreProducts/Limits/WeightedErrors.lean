import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relative errors before summing decorations

The errors in this file are measured against positive weights.  Consequently
the bounds depend on their total mass, with no cardinality factor.  The finite
index set may depend on the matrix size or on the number of factors.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits
noncomputable section

variable {D : Type*}

/-- Sum a common relative error against its actual positive masses. -/
theorem abs_sum_sub_weighted_le (s : Finset D) (A W : D → ℝ)
    (c I ε : ℝ)
    (hApprox : ∀ δ ∈ s, |A δ - c * W δ * I| ≤ ε * c * W δ) :
    |(∑ δ ∈ s, A δ) - c * (∑ δ ∈ s, W δ) * I| ≤
      ε * c * (∑ δ ∈ s, W δ) := by
  have hLeading : c * (∑ δ ∈ s, W δ) * I =
      ∑ δ ∈ s, c * W δ * I := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hLeading, ← Finset.sum_sub_distrib]
  calc
    |∑ δ ∈ s, (A δ - c * W δ * I)| ≤
        ∑ δ ∈ s, |A δ - c * W δ * I| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ δ ∈ s, ε * c * W δ := Finset.sum_le_sum hApprox
    _ = ε * c * (∑ δ ∈ s, W δ) := by rw [Finset.mul_sum]

/-- The same estimate after a positive dimensional normalization. -/
theorem abs_mul_sum_sub_weighted_le (s : Finset D) (A W : D → ℝ)
    (d c I ε : ℝ) (hd : 0 ≤ d)
    (hApprox : ∀ δ ∈ s, |A δ - c * W δ * I| ≤ ε * c * W δ) :
    |d * (∑ δ ∈ s, A δ) - (d * c * (∑ δ ∈ s, W δ)) * I| ≤
      ε * (d * c * (∑ δ ∈ s, W δ)) := by
  have hRewrite : d * (∑ δ ∈ s, A δ) -
      (d * c * (∑ δ ∈ s, W δ)) * I =
      d * ((∑ δ ∈ s, A δ) - c * (∑ δ ∈ s, W δ) * I) := by ring
  rw [hRewrite, abs_mul, abs_of_nonneg hd]
  calc
    _ ≤ d * (ε * c * (∑ δ ∈ s, W δ)) :=
      mul_le_mul_of_nonneg_left (abs_sum_sub_weighted_le s A W c I ε hApprox) hd
    _ = _ := by ring

/-- Exact total mass cancellation removes every dependence on the number of
decorations from a uniform relative error. -/
theorem abs_mul_sum_sub_of_mass_identity (s : Finset D) (A W : D → ℝ)
    (d c I ε C : ℝ) (hd : 0 ≤ d)
    (hMass : d * c * (∑ δ ∈ s, W δ) = C)
    (hApprox : ∀ δ ∈ s, |A δ - c * W δ * I| ≤ ε * c * W δ) :
    |d * (∑ δ ∈ s, A δ) - C * I| ≤ ε * C := by
  simpa only [hMass] using
    abs_mul_sum_sub_weighted_le s A W d c I ε hd hApprox

/-- A relative error on each positive factor gives the expected product upper
bound. Zero comparison weights are allowed. -/
theorem prod_le_of_relative_error (s : Finset D) (A B : D → ℝ)
    {ε : ℝ} (_hε : 0 ≤ ε)
    (hA : ∀ i ∈ s, 0 ≤ A i) (_hB : ∀ i ∈ s, 0 ≤ B i)
    (hApprox : ∀ i ∈ s, |A i - B i| ≤ ε * B i) :
    (∏ i ∈ s, A i) ≤ (1 + ε) ^ s.card * ∏ i ∈ s, B i := by
  calc
    _ ≤ ∏ i ∈ s, (1 + ε) * B i := by
      apply Finset.prod_le_prod hA
      intro i hi
      have h := (abs_le.mp (hApprox i hi)).2
      nlinarith
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

/-- The modulus for a fixed finite product is `(1+ε)^E-1`.  In particular it
does not depend on the decoration or on the sizes of its positive weights. -/
theorem abs_prod_sub_prod_le_relative (s : Finset D) (A B : D → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ i ∈ s, 0 ≤ A i) (hB : ∀ i ∈ s, 0 ≤ B i)
    (hApprox : ∀ i ∈ s, |A i - B i| ≤ ε * B i) :
    |(∏ i ∈ s, A i) - ∏ i ∈ s, B i| ≤
      ((1 + ε) ^ s.card - 1) * ∏ i ∈ s, B i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hAs : ∀ j ∈ s, 0 ≤ A j := fun j hj => hA j (Finset.mem_insert_of_mem hj)
    have hBs : ∀ j ∈ s, 0 ≤ B j := fun j hj => hB j (Finset.mem_insert_of_mem hj)
    have hApproxs : ∀ j ∈ s, |A j - B j| ≤ ε * B j :=
      fun j hj => hApprox j (Finset.mem_insert_of_mem hj)
    have hAi := hA i (Finset.mem_insert_self i s)
    have hBi := hB i (Finset.mem_insert_self i s)
    have hErr := ih hAs hBs hApproxs
    have hUpper := prod_le_of_relative_error s A B hε hAs hBs hApproxs
    have hProdA : 0 ≤ ∏ j ∈ s, A j := Finset.prod_nonneg hAs
    have hProdB : 0 ≤ ∏ j ∈ s, B j := Finset.prod_nonneg hBs
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    have hSplit : A i * (∏ j ∈ s, A j) - B i * (∏ j ∈ s, B j) =
        (A i - B i) * (∏ j ∈ s, A j) +
          B i * ((∏ j ∈ s, A j) - ∏ j ∈ s, B j) := by ring
    rw [hSplit]
    calc
      _ ≤ |(A i - B i) * (∏ j ∈ s, A j)| +
          |B i * ((∏ j ∈ s, A j) - ∏ j ∈ s, B j)| := abs_add_le _ _
      _ = |A i - B i| * (∏ j ∈ s, A j) +
          B i * |(∏ j ∈ s, A j) - ∏ j ∈ s, B j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hProdA, abs_of_nonneg hBi]
      _ ≤ (ε * B i) * ((1 + ε) ^ s.card * ∏ j ∈ s, B j) +
          B i * (((1 + ε) ^ s.card - 1) * ∏ j ∈ s, B j) :=
        add_le_add
          (mul_le_mul (hApprox i (Finset.mem_insert_self i s)) hUpper
            hProdA (mul_nonneg hε hBi))
          (mul_le_mul_of_nonneg_left hErr hBi)
      _ = ((1 + ε) ^ (s.card + 1) - 1) * (B i * ∏ j ∈ s, B j) := by
        rw [pow_succ]
        ring

end
end GinibreProducts.Limits
