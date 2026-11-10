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

/-- An exponent of at least minus one costs at most a factor of two on the upper half. -/
lemma fractionalWeight_le_two_mul {e : ℝ} (he : -1 ≤ e) {i n : ℕ}
    (hi : i ≤ n) (hhalf : n + 1 ≤ 2 * (i + 1)) :
    fractionalWeight e i ≤ 2 * fractionalWeight e n := by
  have hi' : (i : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hi 1
  have hh : (n : ℝ) + 1 ≤ 2 * ((i : ℝ) + 1) := by exact_mod_cast hhalf
  unfold fractionalWeight
  rw [show e = e + 1 - 1 by ring,
    Real.rpow_sub_one (by positivity : (i : ℝ) + 1 ≠ 0),
    Real.rpow_sub_one (by positivity : (n : ℝ) + 1 ≠ 0)]
  calc
    _ ≤ ((n : ℝ) + 1) ^ (e + 1) / ((i : ℝ) + 1) := by gcongr; linarith
    _ ≤ ((n : ℝ) + 1) ^ (e + 1) / (((n : ℝ) + 1) / 2) := by gcongr; linarith
    _ = _ := by field_simp

private lemma singularSideWeight_le_two_mul {i n : ℕ} (hi : i ≤ n)
    (hhalf : n + 1 ≤ 2 * (i + 1)) :
    singularSideWeight i ≤ 2 * singularSideWeight n :=
  fractionalWeight_le_two_mul (by norm_num) hi hhalf

private lemma singularSideWeight_mul_sideWeight_le (n i : ℕ) (hi : i ≤ n) :
    singularSideWeight i * sideWeight (n - i) ≤
      2 * singularSideWeight n * sideWeight (n - i) +
        4 * sideWeight n * singularSideWeight i := by
  have hsi := singularSideWeight_nonneg i
  have hsj := sideWeight_nonneg (n - i)
  have hsn := singularSideWeight_nonneg n
  have hwn := sideWeight_nonneg n
  by_cases h : n + 1 ≤ 2 * (i + 1)
  · have hb := singularSideWeight_le_two_mul hi h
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
  have hreflect : (∑ i ∈ Finset.range (n + 1), sideWeight (n - i)) =
      ∑ i ∈ Finset.range (n + 1), sideWeight i := by
    simpa using Finset.sum_range_reflect sideWeight (n + 1)
  have hpoint := Finset.sum_le_sum (s := Finset.range (n + 1)) (fun i hi =>
    singularSideWeight_mul_sideWeight_le n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hreflect] at hpoint
  refine hpoint.trans ?_
  have hregular := mul_le_mul_of_nonneg_left (sum_sideWeight_le_three n)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (singularSideWeight_nonneg n))
  have hsingular := mul_le_mul_of_nonneg_left (sum_singularSideWeight_le n)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sideWeight_nonneg n))
  exact (add_le_add hregular hsingular).trans (by nlinarith [sideWeight_mul_quarter_le_singular n])

/-- Two singular side weights give the marked-corner exponent. -/
theorem singularSideWeight_self_convolution_le (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), singularSideWeight i * singularSideWeight (n - i)) ≤
      16 * fractionalWeight (-1 / 2) n := by
  have hreflect : (∑ i ∈ Finset.range (n + 1), singularSideWeight (n - i)) =
      ∑ i ∈ Finset.range (n + 1), singularSideWeight i := by
    simpa using Finset.sum_range_reflect singularSideWeight (n + 1)
  have hfac : 0 ≤ 2 * singularSideWeight n :=
    mul_nonneg (by norm_num) (singularSideWeight_nonneg n)
  have hpoint (i : ℕ) (hi : i ≤ n) :
      singularSideWeight i * singularSideWeight (n - i) ≤
        2 * singularSideWeight n * singularSideWeight i +
        2 * singularSideWeight n * singularSideWeight (n - i) := by
    by_cases h : n + 1 ≤ 2 * (i + 1)
    · exact (mul_le_mul_of_nonneg_right (singularSideWeight_le_two_mul hi h)
        (singularSideWeight_nonneg _)).trans (le_add_of_nonneg_left (mul_nonneg hfac (singularSideWeight_nonneg _)))
    · rw [mul_comm (singularSideWeight i)]
      exact (mul_le_mul_of_nonneg_right (singularSideWeight_le_two_mul (Nat.sub_le ..) (by omega))
        (singularSideWeight_nonneg _)).trans (le_add_of_nonneg_right (mul_nonneg hfac (singularSideWeight_nonneg _)))
  have hsum := Finset.sum_le_sum (s := Finset.range (n + 1)) (fun i hi =>
    hpoint i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hreflect, ← add_mul] at hsum
  have hfac' : 0 ≤ (2 + 2) * singularSideWeight n :=
    mul_nonneg (by norm_num) (singularSideWeight_nonneg n)
  refine hsum.trans ((mul_le_mul_of_nonneg_left (sum_singularSideWeight_le n) hfac').trans_eq ?_)
  unfold singularSideWeight fractionalWeight
  calc
    _ = 16 * (((n : ℝ) + 1) ^ (-(3 : ℝ) / 4) * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add (by positivity)]; norm_num

/-- Factor off the excess power of the perimeter before applying a base singular convolution. -/
theorem fractionalWeight_convolution_of_singular_le {n : ℕ} {e r C : ℝ}
    (he : -(3 : ℝ) / 4 ≤ e) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (q : ℕ → ℕ) (hq : ∀ i ≤ n, q i ≤ n)
    (h : (∑ i ∈ Finset.range (n + 1), w i * singularSideWeight (q i)) ≤
      C * fractionalWeight r n) :
    (∑ i ∈ Finset.range (n + 1), w i * fractionalWeight e (q i)) ≤
      C * fractionalWeight (r + (e + 3 / 4)) n := by
  let p := e + 3 / 4
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hsplit (j : ℕ) : fractionalWeight e j = fractionalWeight p j * singularSideWeight j := by
    unfold fractionalWeight singularSideWeight
    rw [← Real.rpow_add (by positivity)]
    congr 1
    dsimp [p]
    ring
  calc
    _ = ∑ i ∈ Finset.range (n + 1), fractionalWeight p (q i) *
        (w i * singularSideWeight (q i)) := by simp_rw [hsplit, mul_left_comm (w _)]
    _ ≤ ∑ i ∈ Finset.range (n + 1), fractionalWeight p n *
        (w i * singularSideWeight (q i)) := Finset.sum_le_sum fun i hi => by
      have hqn := hq i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hqn 1) hp)
        (mul_nonneg (hw i) (singularSideWeight_nonneg _))
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ fractionalWeight p n * (C * fractionalWeight r n) :=
      mul_le_mul_of_nonneg_left h (fractionalWeight_pos p n).le
    _ = _ := by unfold fractionalWeight; rw [mul_left_comm, mul_comm (_ ^ p), ← Real.rpow_add (by positivity)]

/-- Every exponent at least `-3/4` obeys the same absolute regular-convolution
bound. In particular this covers `e = ℓ/4 - 1` for every `ℓ ≥ 1`. -/
theorem fractionalWeight_convolution_le (e : ℝ)
    (he : -(3 : ℝ) / 4 ≤ e) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1),
      fractionalWeight e i * sideWeight (n - i)) ≤
        22 * fractionalWeight e n := by
  have h := fractionalWeight_convolution_of_singular_le he (fun i => sideWeight (n - i))
    (fun _ => sideWeight_nonneg _) id (fun _ hi => hi)
    (r := -(3 : ℝ) / 4) (C := 22) (n := n) (by
      simpa only [id_eq, mul_comm, fractionalWeight, singularSideWeight] using
        singularSideWeight_convolution_le n)
  simpa only [id_eq, mul_comm, show -(3 : ℝ) / 4 + (e + 3 / 4) = e by ring] using h

/-- The same estimate in the order used when a regular side is prepended to a
face convolution. -/
theorem sideWeight_fractionalWeight_convolution_le (e : ℝ)
    (he : -(3 : ℝ) / 4 ≤ e) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1),
      sideWeight i * fractionalWeight e (n - i)) ≤
        22 * fractionalWeight e n := by
  calc
    _ = ∑ i ∈ Finset.range (n + 1), sideWeight (n - i) * fractionalWeight e (n - (n - i)) := by
      simpa using (Finset.sum_range_reflect (fun i => sideWeight i * fractionalWeight e (n - i))
        (n + 1)).symm
    _ = ∑ i ∈ Finset.range (n + 1), fractionalWeight e i * sideWeight (n - i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Nat.sub_sub_self (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), mul_comm]
    _ ≤ _ := fractionalWeight_convolution_le e he n

end
end GinibreProducts
