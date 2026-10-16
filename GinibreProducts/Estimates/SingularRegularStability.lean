import GinibreProducts.Estimates.Convolution

/-! A regular side may be added to a singular face convolution without changing
its power of the face length.  The constant is absolute, including when the
number of regular sides grows with the matrix parameters. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts
noncomputable section

/-- The power weight needed after convolving singular sides. -/
def fractionalWeight (e : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ e

lemma fractionalWeight_pos (e : ℝ) (n : ℕ) : 0 < fractionalWeight e n := by
  unfold fractionalWeight
  positivity

lemma singularSideWeight_nonneg (n : ℕ) : 0 ≤ singularSideWeight n :=
  (singularSideWeight_pos n).le

private lemma singularSideWeight_le_two_mul {i n : ℕ}
    (h : n + 1 ≤ 2 * (i + 1)) :
    singularSideWeight i ≤ 2 * singularSideWeight n := by
  have hreal : (n : ℝ) + 1 ≤ 2 * ((i : ℝ) + 1) := by exact_mod_cast h
  have hpow := Real.rpow_le_rpow_of_nonpos
    (by positivity : 0 < (n : ℝ) + 1) hreal
    (by norm_num : -(3 : ℝ) / 4 ≤ 0)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow
  have hhalf : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(3 : ℝ) / 4) := by
    have h := Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1 : ℝ) ≤ -(3 : ℝ) / 4)
    norm_num at h ⊢
    exact h
  have hmul := mul_le_mul_of_nonneg_right hhalf (singularSideWeight_nonneg i)
  change (2 : ℝ) ^ (-(3 : ℝ) / 4) * singularSideWeight i ≤
    singularSideWeight n at hpow
  nlinarith

private lemma singularSideWeight_mul_sideWeight_le (n i : ℕ) (hi : i ≤ n) :
    singularSideWeight i * sideWeight (n - i) ≤
      2 * singularSideWeight n * sideWeight (n - i) +
        4 * sideWeight n * singularSideWeight i := by
  have hsi := singularSideWeight_nonneg i
  have hsj := sideWeight_nonneg (n - i)
  have hsn := singularSideWeight_nonneg n
  have hwn := sideWeight_nonneg n
  by_cases h : n + 1 ≤ 2 * (i + 1)
  · have hb := singularSideWeight_le_two_mul h
    have hm := mul_le_mul_of_nonneg_right hb hsj
    nlinarith [mul_nonneg hwn hsi]
  · have hj : n + 1 ≤ 2 * (n - i + 1) := by omega
    have hb := sideWeight_le_four_mul hj
    have hm := mul_le_mul_of_nonneg_left hb hsi
    nlinarith [mul_nonneg hsn hsj]

private lemma sideWeight_mul_quarter_le_singular (n : ℕ) :
    sideWeight n * ((n : ℝ) + 1) ^ ((1 : ℝ) / 4) ≤
      singularSideWeight n := by
  have hb : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp : 0 < (n : ℝ) + 1 := lt_of_lt_of_le zero_lt_one hb
  change (((n : ℝ) + 1) ^ (-(3 : ℝ) / 2)) *
    (((n : ℝ) + 1) ^ ((1 : ℝ) / 4)) ≤
      ((n : ℝ) + 1) ^ (-(3 : ℝ) / 4)
  rw [← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)

/-- Convolution of the base singular weight with one regular side. -/
theorem singularSideWeight_convolution_le (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1),
      singularSideWeight i * sideWeight (n - i)) ≤
        22 * singularSideWeight n := by
  have hreflect :
      (∑ i ∈ Finset.range (n + 1), sideWeight (n - i)) =
        ∑ i ∈ Finset.range (n + 1), sideWeight i := by
    simpa using Finset.sum_range_reflect sideWeight (n + 1)
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1),
        (2 * singularSideWeight n * sideWeight (n - i) +
          4 * sideWeight n * singularSideWeight i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact singularSideWeight_mul_sideWeight_le n i
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ = 2 * singularSideWeight n *
        (∑ i ∈ Finset.range (n + 1), sideWeight i) +
        4 * sideWeight n *
          (∑ i ∈ Finset.range (n + 1), singularSideWeight i) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hreflect]
    _ ≤ 2 * singularSideWeight n * 3 +
        4 * sideWeight n *
          (4 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 4)) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (sum_sideWeight_le_three n)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
            (singularSideWeight_nonneg n)))
        (mul_le_mul_of_nonneg_left (sum_singularSideWeight_le n)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
            (sideWeight_nonneg n)))
    _ ≤ 22 * singularSideWeight n := by
      have h := sideWeight_mul_quarter_le_singular n
      nlinarith

/-- Every exponent at least `-3/4` obeys the same absolute regular-convolution
bound. In particular this covers `e = ℓ/4 - 1` for every `ℓ ≥ 1`. -/
theorem fractionalWeight_convolution_le (e : ℝ)
    (he : -(3 : ℝ) / 4 ≤ e) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1),
      fractionalWeight e i * sideWeight (n - i)) ≤
        22 * fractionalWeight e n := by
  let d : ℝ := e + 3 / 4
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hdecomp (i : ℕ) :
      fractionalWeight e i =
        singularSideWeight i * fractionalWeight d i := by
    have hp : 0 < (i : ℝ) + 1 := by positivity
    unfold fractionalWeight singularSideWeight
    calc
      ((i : ℝ) + 1) ^ e = ((i : ℝ) + 1) ^ (-(3 : ℝ) / 4 + d) := by
        congr 1
        dsimp [d]
        ring
      _ = _ := Real.rpow_add hp _ _
  have hmono (i : ℕ) (hi : i ≤ n) :
      fractionalWeight d i ≤ fractionalWeight d n := by
    unfold fractionalWeight
    apply Real.rpow_le_rpow (by positivity)
    · exact_mod_cast Nat.add_le_add_right hi 1
    · exact hd
  calc
    _ = ∑ i ∈ Finset.range (n + 1),
        (singularSideWeight i * fractionalWeight d i) *
          sideWeight (n - i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hdecomp i]
    _ ≤ ∑ i ∈ Finset.range (n + 1),
        (singularSideWeight i * fractionalWeight d n) *
          sideWeight (n - i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (hmono i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
          (singularSideWeight_nonneg i))
        (sideWeight_nonneg _)
    _ = fractionalWeight d n *
          (∑ i ∈ Finset.range (n + 1),
            singularSideWeight i * sideWeight (n - i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ fractionalWeight d n * (22 * singularSideWeight n) :=
      mul_le_mul_of_nonneg_left (singularSideWeight_convolution_le n)
        (fractionalWeight_pos d n).le
    _ = 22 * fractionalWeight e n := by
      rw [hdecomp n]
      ring

/-- The same estimate in the order used when a regular side is prepended to a
face convolution. -/
theorem sideWeight_fractionalWeight_convolution_le (e : ℝ)
    (he : -(3 : ℝ) / 4 ≤ e) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1),
      sideWeight i * fractionalWeight e (n - i)) ≤
        22 * fractionalWeight e n := by
  have hreflect :
      (∑ i ∈ Finset.range (n + 1),
        sideWeight (n - i) * fractionalWeight e (n - (n - i))) =
      ∑ i ∈ Finset.range (n + 1),
        sideWeight i * fractionalWeight e (n - i) := by
    simpa using Finset.sum_range_reflect
      (fun i => sideWeight i * fractionalWeight e (n - i)) (n + 1)
  calc
    _ = ∑ i ∈ Finset.range (n + 1),
        sideWeight (n - i) * fractionalWeight e (n - (n - i)) := hreflect.symm
    _ = ∑ i ∈ Finset.range (n + 1),
        fractionalWeight e i * sideWeight (n - i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [Nat.sub_sub_self hin]
      ring
    _ ≤ _ := fractionalWeight_convolution_le e he n

end
end GinibreProducts
