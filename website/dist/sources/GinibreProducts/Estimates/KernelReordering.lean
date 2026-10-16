import GinibreProducts.Estimates.SingularConvolution
import Mathlib.RingTheory.PowerSeries.Basic

/-! The side-assignment sum does not depend on the order in which its side
kernels are listed.  We prove this by identifying the finite convolution with
a coefficient of a product of formal power series.  No convergence of the
series is involved. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts
noncomputable section

/-- An ordered finite face convolution is a coefficient of the product of its
formal generating series. -/
theorem kernelFaceConvolution_eq_powerSeries_coeff
    (fs : List (ℕ → ℝ)) (n : ℕ) :
    kernelFaceConvolution fs n =
      PowerSeries.coeff n ((fs.map PowerSeries.mk).prod) := by
  induction fs generalizing n with
  | nil => simp [kernelFaceConvolution]
  | cons f fs ih =>
    rw [kernelFaceConvolution]
    simp only [List.map_cons, List.prod_cons, PowerSeries.coeff_mul,
      PowerSeries.coeff_mk]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp_rw [← ih]

/-- Permuting the side kernels leaves every face coefficient unchanged. -/
theorem kernelFaceConvolution_perm
    {fs gs : List (ℕ → ℝ)} (h : fs.Perm gs) (n : ℕ) :
    kernelFaceConvolution fs n = kernelFaceConvolution gs n := by
  rw [kernelFaceConvolution_eq_powerSeries_coeff,
    kernelFaceConvolution_eq_powerSeries_coeff]
  exact congrArg (PowerSeries.coeff n) ((h.map PowerSeries.mk).prod_eq)

/-- The literal singular-first tuple sum in the manuscript equals the
regular-first convolution used for the recursive estimates. -/
theorem singularFirst_kernelFaceConvolution_eq_mixed
    (singular regular n : ℕ) :
    kernelFaceConvolution
      (List.replicate singular singularSideWeight ++
        List.replicate regular sideWeight) n =
      mixedFaceConvolution singular regular n := by
  unfold mixedFaceConvolution
  exact kernelFaceConvolution_perm List.perm_append_comm n

/-- The exact finite tuple sum with singular factors listed first. -/
theorem singularFirst_tuple_sum_eq_mixed
    (singular regular n : ℕ) :
    (∑ x ∈ Finset.Nat.antidiagonalTuple
        (List.replicate singular singularSideWeight ++
          List.replicate regular sideWeight).length n,
      ∏ i : Fin (List.replicate singular singularSideWeight ++
          List.replicate regular sideWeight).length,
        ((List.replicate singular singularSideWeight ++
          List.replicate regular sideWeight).get i) (x i)) =
      mixedFaceConvolution singular regular n := by
  rw [← kernelFaceConvolution_eq_tuple_sum,
    singularFirst_kernelFaceConvolution_eq_mixed]

end
end GinibreProducts
