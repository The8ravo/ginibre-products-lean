import GinibreProducts.Estimates.Convolution
import GinibreProducts.Estimates.SingularRegularStability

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
lemma mixedFaceConvolution_zero_singular (regular n : ℕ) :
    mixedFaceConvolution 0 regular n = regularFaceConvolution regular n := by
  induction regular generalizing n with
  | zero => cases n <;> rfl
  | succ regular ih =>
    rw [mixedFaceConvolution_succ_regular, regularFaceConvolution]
    simp_rw [ih]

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

/-- The shifted envelope needed when four singular sides have been grouped.
The shift is essential: replacing `n+q` by `n+1` would lose a factor of order
`q^(s/4)`, which the graph-tail argument cannot afford. -/
def shiftedFractionalWeight (q : ℕ) (e : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + q) ^ e

lemma shiftedFractionalWeight_nonneg (q : ℕ) (e : ℝ) (n : ℕ) :
    0 ≤ shiftedFractionalWeight q e n := by
  unfold shiftedFractionalWeight
  positivity

lemma shiftedFractionalWeight_mono (q : ℕ) (e : ℝ) (he : 0 ≤ e)
    {i n : ℕ} (hin : i ≤ n) :
    shiftedFractionalWeight q e i ≤ shiftedFractionalWeight q e n := by
  unfold shiftedFractionalWeight
  apply Real.rpow_le_rpow (by positivity)
  · exact_mod_cast Nat.add_le_add_right hin q
  · exact he

theorem sideWeight_shiftedFractionalWeight_convolution_le_three
    (q : ℕ) (e : ℝ) (he : 0 ≤ e) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1),
      sideWeight i * shiftedFractionalWeight q e (n - i)) ≤
        3 * shiftedFractionalWeight q e n := by
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1),
        sideWeight i * shiftedFractionalWeight q e n := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        (shiftedFractionalWeight_mono q e he (Nat.sub_le n i))
        (sideWeight_nonneg i)
    _ = shiftedFractionalWeight q e n *
          (∑ i ∈ Finset.range (n + 1), sideWeight i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ shiftedFractionalWeight q e n * 3 :=
      mul_le_mul_of_nonneg_left (sum_sideWeight_le_three n)
        (shiftedFractionalWeight_nonneg q e n)
    _ = 3 * shiftedFractionalWeight q e n := by ring

/-- The growing singular-side estimate transfers through any number of regular
sides with a constant `3^regular`, without changing its factorial denominator. -/
theorem mixedFaceConvolution_le_of_shifted_singular_bound
    (singular regular q : ℕ) (e A : ℝ)
    (he : 0 ≤ e) (hA : 0 ≤ A)
    (hs : ∀ n : ℕ,
      singularFaceConvolution singular n ≤
        A * shiftedFractionalWeight q e n)
    (n : ℕ) :
    mixedFaceConvolution singular regular n ≤
      3 ^ regular * A * shiftedFractionalWeight q e n := by
  induction regular generalizing n with
  | zero => simpa using hs n
  | succ regular ih =>
    rw [mixedFaceConvolution_succ_regular]
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 1),
          sideWeight i *
            (3 ^ regular * A * shiftedFractionalWeight q e (n - i)) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (ih (n - i)) (sideWeight_nonneg i)
      _ = 3 ^ regular * A *
          (∑ i ∈ Finset.range (n + 1),
            sideWeight i * shiftedFractionalWeight q e (n - i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ 3 ^ regular * A * (3 * shiftedFractionalWeight q e n) := by
        exact mul_le_mul_of_nonneg_left
          (sideWeight_shiftedFractionalWeight_convolution_le_three q e he n)
          (mul_nonneg (pow_nonneg (by norm_num) _) hA)
      _ = 3 ^ (regular + 1) * A * shiftedFractionalWeight q e n := by
        rw [pow_succ]
        ring

private lemma kernel_tuple_sum_map_flatMap {A B : Type*}
    (l : List A) (f : A → List B) (g : B → ℝ) :
    ((l.flatMap f).map g).sum =
      (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

private lemma kernel_tuple_sum_map_range (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton, Finset.sum_range_succ, ih]

/-- An ordered convolution is exactly its finite sum over compositions of `n`.
This form is convenient when side kernels vary from edge to edge. -/
theorem kernelFaceConvolution_eq_tuple_sum
    (fs : List (ℕ → ℝ)) (n : ℕ) :
    kernelFaceConvolution fs n =
      ∑ x ∈ Finset.Nat.antidiagonalTuple fs.length n,
        ∏ i : Fin fs.length, (fs.get i) (x i) := by
  change kernelFaceConvolution fs n =
    ((List.Nat.antidiagonalTuple fs.length n).map
      (fun x => ∏ i : Fin fs.length, (fs.get i) (x i))).sum
  induction fs generalizing n with
  | nil => cases n <;> simp [kernelFaceConvolution, List.Nat.antidiagonalTuple]
  | cons f fs ih =>
    rw [kernelFaceConvolution]
    change _ =
      (((List.Nat.antidiagonal n).flatMap fun ni =>
        (List.Nat.antidiagonalTuple fs.length ni.2).map
          (fun x => Fin.cons ni.1 x)).map
        (fun x : Fin (fs.length + 1) → ℕ =>
          ∏ i : Fin (fs.length + 1), ((f :: fs).get i) (x i))).sum
    rw [kernel_tuple_sum_map_flatMap]
    simp only [List.map_map, Function.comp_def, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, List.get_cons_zero, List.get_cons_succ']
    simp_rw [List.sum_map_mul_left, ← ih]
    simpa only [List.Nat.antidiagonal, List.map_map, Function.comp_def] using
      (kernel_tuple_sum_map_range
        (fun i => f i * kernelFaceConvolution fs (n - i)) (n + 1)).symm

/-- The literal finite side-assignment sum in the growing-face estimate. -/
theorem mixedFaceConvolution_eq_tuple_sum
    (singular regular n : ℕ) :
    mixedFaceConvolution singular regular n =
      ∑ x ∈ Finset.Nat.antidiagonalTuple
          (List.replicate regular sideWeight ++
            List.replicate singular singularSideWeight).length n,
        ∏ i : Fin (List.replicate regular sideWeight ++
            List.replicate singular singularSideWeight).length,
          ((List.replicate regular sideWeight ++
            List.replicate singular singularSideWeight).get i) (x i) :=
  kernelFaceConvolution_eq_tuple_sum
    (List.replicate regular sideWeight ++
      List.replicate singular singularSideWeight) n

end
end GinibreProducts
