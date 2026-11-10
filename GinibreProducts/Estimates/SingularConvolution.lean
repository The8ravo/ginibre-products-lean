import GinibreProducts.Estimates.Convolution
import GinibreProducts.Estimates.SingularRegularStability
import Mathlib.RingTheory.PowerSeries.Basic

/-! Finite face convolutions with distinct side kernels.

The recursive definition follows the manuscript's ordered list of sides.  The
tuple identity below records the literal constrained sum used in the graph
expansion, including the empty face-list case.  Quantitative bounds are added
after the singular and regular kernel estimates. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts
noncomputable section

/-- A finite ordered convolution of functions on the nonnegative integers. -/
def kernelFaceConvolution : List (ℕ → ℝ) → ℕ → ℝ
  | [], n => if n = 0 then 1 else 0
  | f :: fs, n => ∑ i ∈ Finset.range (n + 1),
      f i * kernelFaceConvolution fs (n - i)

/-- The face convolution with the regular factors first, so adding one regular
side is a direct recursive convolution. -/
def mixedFaceConvolution (singular regular n : ℕ) : ℝ :=
  kernelFaceConvolution
    (List.replicate regular sideWeight ++
      List.replicate singular singularSideWeight) n

/-- The convolution containing only the singular side factors. -/
def singularFaceConvolution (singular n : ℕ) : ℝ :=
  kernelFaceConvolution (List.replicate singular singularSideWeight) n

@[simp] lemma singularFaceConvolution_zero (n : ℕ) :
    singularFaceConvolution 0 n = if n = 0 then 1 else 0 := by
  rfl

lemma singularFaceConvolution_succ (singular n : ℕ) :
    singularFaceConvolution (singular + 1) n =
      ∑ i ∈ Finset.range (n + 1),
        singularSideWeight i * singularFaceConvolution singular (n - i) := by
  rfl

lemma singularFaceConvolution_nonneg (singular n : ℕ) :
    0 ≤ singularFaceConvolution singular n := by
  induction singular generalizing n with
  | zero =>
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn]
  | succ singular ih =>
    rw [singularFaceConvolution_succ]
    exact Finset.sum_nonneg (fun i _ =>
      mul_nonneg (singularSideWeight_nonneg i) (ih (n - i)))

@[simp] lemma mixedFaceKernel_length (singular regular : ℕ) :
    (List.replicate regular sideWeight ++
      List.replicate singular singularSideWeight).length = regular + singular := by
  simp

@[simp] lemma mixedFaceConvolution_zero_regular (singular n : ℕ) :
    mixedFaceConvolution singular 0 n = singularFaceConvolution singular n := by
  rfl

lemma mixedFaceConvolution_succ_regular (singular regular n : ℕ) :
    mixedFaceConvolution singular (regular + 1) n =
      ∑ i ∈ Finset.range (n + 1),
        sideWeight i * mixedFaceConvolution singular regular (n - i) := by
  rfl

/-- The zero-singular case agrees with the independently checked regular
convolution from `Convolution.lean`. -/
lemma mixedFaceConvolution_nonneg (singular regular n : ℕ) :
    0 ≤ mixedFaceConvolution singular regular n := by
  induction regular generalizing n with
  | zero => simpa using singularFaceConvolution_nonneg singular n
  | succ regular ih =>
    rw [mixedFaceConvolution_succ_regular]
    exact Finset.sum_nonneg (fun i _ =>
      mul_nonneg (sideWeight_nonneg i) (ih (n - i)))

/-- This transfer keeps one absolute factor `22` per regular side, uniformly
when the number of sides grows.  The hypothesis is a genuine all-`n` estimate
for the singular-only convolution. -/
theorem mixedFaceConvolution_le_of_singular_bound
    (singular regular : ℕ) (e A : ℝ)
    (he : -(3 : ℝ) / 4 ≤ e) (hA : 0 ≤ A)
    (hs : ∀ n : ℕ,
      singularFaceConvolution singular n ≤ A * fractionalWeight e n)
    (n : ℕ) :
    mixedFaceConvolution singular regular n ≤
      22 ^ regular * A * fractionalWeight e n := by
  induction regular generalizing n with
  | zero => simpa using hs n
  | succ regular ih =>
    rw [mixedFaceConvolution_succ_regular]
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 1),
          sideWeight i *
            (22 ^ regular * A * fractionalWeight e (n - i)) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (ih (n - i)) (sideWeight_nonneg i)
      _ = 22 ^ regular * A *
          (∑ i ∈ Finset.range (n + 1),
            sideWeight i * fractionalWeight e (n - i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ 22 ^ regular * A * (22 * fractionalWeight e n) := by
        exact mul_le_mul_of_nonneg_left
          (sideWeight_fractionalWeight_convolution_le e he n)
          (mul_nonneg (pow_nonneg (by norm_num) _) hA)
      _ = 22 ^ (regular + 1) * A * fractionalWeight e n := by
        rw [pow_succ]
        ring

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

end
end GinibreProducts
