import GinibreProducts.Estimates.ChainCoefficientBounds
import GinibreProducts.Estimates.SingularRegularStability
import GinibreProducts.Estimates.SideWeightTail

/-!
# Uniform large-shift bounds in a two-side singular convolution

The endpoint regions are controlled separately from the probability tail.
This is needed because the singular kernel at a nearly exhausted side is
not bounded relative to its value at the original total length.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Estimates
noncomputable section

/-- The shifted summable kernel has the correct square-root tail even when
the first term is included. -/
theorem sideWeight_add_sum_le (v x : ℕ) :
    (∑ u ∈ Finset.range (x + 1), sideWeight (u + v)) ≤
      3 * fractionalWeight (-1 / 2 : ℝ) v := by
  have hFirst : sideWeight v ≤ fractionalWeight (-1 / 2 : ℝ) v := by
    unfold sideWeight fractionalWeight
    exact Real.rpow_le_rpow_of_exponent_le
      (by linarith [Nat.cast_nonneg (α := ℝ) v]) (by norm_num)
  have hRest : (∑ u ∈ Finset.range x, sideWeight (u + 1 + v)) ≤
      2 * fractionalWeight (-1 / 2 : ℝ) v := by
    simpa only [fractionalWeight, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      sideWeight_shift_sum_range_le v x
  rw [Finset.sum_range_succ']
  simp only [Nat.zero_add]
  linarith

/-- The reflected version is the finite interval used in a coefficient
convolution rectangle. -/
theorem sideWeight_sub_add_sum_le (x v : ℕ) :
    (∑ i ∈ Finset.range (x + 1), sideWeight (x - i + v)) ≤
      3 * fractionalWeight (-1 / 2 : ℝ) v := by
  have hReflect :
      (∑ i ∈ Finset.range (x + 1), sideWeight (x - i + v)) =
        ∑ i ∈ Finset.range (x + 1), sideWeight (i + v) := by
    simpa using Finset.sum_range_reflect (fun u => sideWeight (u + v)) (x + 1)
  rw [hReflect]
  exact sideWeight_add_sum_le v x

/-- A quarter of the total length suffices for the regular-kernel bound.
The harmless constant sixteen avoids any fractional-power arithmetic. -/
theorem sideWeight_le_sixteen_mul {i n : ℕ} (h : n + 1 ≤ 4 * (i + 1)) :
    sideWeight i ≤ 16 * sideWeight n := by
  have h₁ : sideWeight i ≤ 4 * sideWeight (2 * i + 1) :=
    sideWeight_le_four_mul (by omega)
  have h₂ : sideWeight (2 * i + 1) ≤ 4 * sideWeight n :=
    sideWeight_le_four_mul (by omega)
  have h := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0 : ℝ) ≤ 4))
  nlinarith

/-- Summing over one residual coordinate and its regular shift costs only
the square-root tail of the other total side length. -/
theorem sideWeight_rectangle_endpoint_le (x y : ℕ) :
    (∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
      sideWeight j * sideWeight (x - i + (y - j))) ≤
        66 * fractionalWeight (-1 / 2 : ℝ) y := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ j ∈ Finset.range (y + 1),
        sideWeight j * (∑ i ∈ Finset.range (x + 1), sideWeight (x - i + (y - j))) := by
      simp_rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.range (y + 1),
        sideWeight j * (3 * fractionalWeight (-1 / 2 : ℝ) (y - j)) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (sideWeight_sub_add_sum_le x (y - j)) (sideWeight_nonneg j)
    _ = 3 * (∑ j ∈ Finset.range (y + 1),
        sideWeight j * fractionalWeight (-1 / 2 : ℝ) (y - j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ 3 * (22 * fractionalWeight (-1 / 2 : ℝ) y) :=
      mul_le_mul_of_nonneg_left
        (sideWeight_fractionalWeight_convolution_le (-1 / 2 : ℝ) (by norm_num) y) (by norm_num)
    _ = _ := by ring

private theorem rectangle_tail_mass_le (A : ℕ × ℕ → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hA : ∀ p, 0 ≤ A p)
    (hBound : ∀ p, A p ≤ c * (sideWeight p.1 * sideWeight p.2)) (M x y : ℕ) :
    (∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
      if M < i ∨ M < j then A (i, j) else 0) ≤
        12 * c * ((M : ℝ) + 1) ^ (-1 / 2 : ℝ) := by
  let T : ℕ × ℕ → ℝ := fun p => if M < p.1 ∨ M < p.2 then A p else 0
  have hAs : Summable A := Summable.of_nonneg_of_le hA hBound
    ((summable_sideWeight.mul_of_nonneg summable_sideWeight sideWeight_nonneg sideWeight_nonneg).mul_left c)
  have hTs : Summable T := by
    apply Summable.of_nonneg_of_le _ _ hAs
    · intro p
      dsimp [T]
      split <;> simp only [hA, le_refl]
    · intro p
      dsimp [T]
      split <;> simp only [hA, le_refl]
  have hT0 (p : ℕ × ℕ) : 0 ≤ T p := by
    dsimp [T]
    split <;> simp only [hA, le_refl]
  have hFinite : (∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1), T (i, j)) ≤
      ∑' p : ℕ × ℕ, T p := by
    rw [← Finset.sum_product]
    exact hTs.sum_le_tsum _ (fun p _ => hT0 p)
  exact hFinite.trans (sideProductCoefficientTail_bound A c hc hA hBound M)

/-- A large shift is either controlled by its mass tail while the residual
length stays large, or by one endpoint correction. -/
private theorem rectangle_tail_point_le (A : ℕ × ℕ → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hA : ∀ p, 0 ≤ A p)
    (hBound : ∀ p, A p ≤ c * (sideWeight p.1 * sideWeight p.2))
    (M x y i j : ℕ) (hi : i ≤ x) (hj : j ≤ y) :
    (if M < i ∨ M < j then A (i, j) * sideWeight (x - i + (y - j)) else 0) ≤
      (4 * sideWeight (x + y)) * (if M < i ∨ M < j then A (i, j) else 0) +
        (16 * c * sideWeight (x + y)) *
          (sideWeight j * sideWeight (x - i + (y - j)) +
            sideWeight i * sideWeight (x - i + (y - j))) := by
  have hAi : 0 ≤ A (i, j) := hA (i, j)
  have hwi : 0 ≤ sideWeight i := sideWeight_nonneg i
  have hwj : 0 ≤ sideWeight j := sideWeight_nonneg j
  have hwt : 0 ≤ sideWeight (x + y) := sideWeight_nonneg _
  have hwr : 0 ≤ sideWeight (x - i + (y - j)) := sideWeight_nonneg _
  have hExtra : 0 ≤ (16 * c * sideWeight (x + y)) *
      (sideWeight j * sideWeight (x - i + (y - j)) +
        sideWeight i * sideWeight (x - i + (y - j))) := by positivity
  by_cases hTail : M < i ∨ M < j
  · rw [if_pos hTail, if_pos hTail]
    by_cases hRem : x + y + 1 ≤ 2 * (x - i + (y - j) + 1)
    · have hw := sideWeight_le_four_mul hRem
      have h := mul_le_mul_of_nonneg_left hw (hA (i, j))
      nlinarith
    · have hLarge : x + y + 1 ≤ 4 * (i + 1) ∨ x + y + 1 ≤ 4 * (j + 1) := by omega
      have hAprod : A (i, j) * sideWeight (x - i + (y - j)) ≤
          c * (sideWeight i * sideWeight j) * sideWeight (x - i + (y - j)) :=
        mul_le_mul_of_nonneg_right (hBound (i, j)) (sideWeight_nonneg _)
      rcases hLarge with hLarge | hLarge
      · have hw := sideWeight_le_sixteen_mul hLarge
        have h := mul_le_mul_of_nonneg_right hw
          (mul_nonneg (mul_nonneg hc (sideWeight_nonneg j)) (sideWeight_nonneg (x - i + (y - j))))
        have h0 : 0 ≤ (4 * sideWeight (x + y)) * A (i, j) := by positivity
        have h1 : 0 ≤ (16 * c * sideWeight (x + y)) *
            (sideWeight i * sideWeight (x - i + (y - j))) := by positivity
        nlinarith
      · have hw := sideWeight_le_sixteen_mul hLarge
        have h := mul_le_mul_of_nonneg_right hw
          (mul_nonneg (mul_nonneg hc (sideWeight_nonneg i)) (sideWeight_nonneg (x - i + (y - j))))
        have h0 : 0 ≤ (4 * sideWeight (x + y)) * A (i, j) := by positivity
        have h1 : 0 ≤ (16 * c * sideWeight (x + y)) *
            (sideWeight j * sideWeight (x - i + (y - j))) := by positivity
        nlinarith
  · rw [if_neg hTail, if_neg hTail, mul_zero, zero_add]
    exact hExtra

/-- The singular coefficient convolution outside a fixed square has a
uniform relative square-root tail, including both near-total-shift endpoints.
The amplitude `c` may itself be the exact critical mass of a decoration. -/
theorem rectangle_singular_convolution_tail_le (A : ℕ × ℕ → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hA : ∀ p, 0 ≤ A p)
    (hBound : ∀ p, A p ≤ c * (sideWeight p.1 * sideWeight p.2))
    (M x y : ℕ) (hx : M ≤ x) (hy : M ≤ y) :
    (∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
      if M < i ∨ M < j then A (i, j) * sideWeight (x - i + (y - j)) else 0) ≤
        2160 * c * sideWeight (x + y) * ((M : ℝ) + 1) ^ (-1 / 2 : ℝ) := by
  let r : ℝ := ((M : ℝ) + 1) ^ (-1 / 2 : ℝ)
  let w : ℝ := sideWeight (x + y)
  have hr : 0 ≤ r := Real.rpow_nonneg (by positivity) _
  have hw : 0 ≤ w := sideWeight_nonneg _
  have hX : fractionalWeight (-1 / 2 : ℝ) x ≤ r := by
    unfold fractionalWeight r
    apply Real.rpow_le_rpow_of_nonpos (by positivity)
    · exact_mod_cast Nat.add_le_add_right hx 1
    · norm_num
  have hY : fractionalWeight (-1 / 2 : ℝ) y ≤ r := by
    unfold fractionalWeight r
    apply Real.rpow_le_rpow_of_nonpos (by positivity)
    · exact_mod_cast Nat.add_le_add_right hy 1
    · norm_num
  have hEndY : (∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
      sideWeight j * sideWeight (x - i + (y - j))) ≤ 66 * r :=
    (sideWeight_rectangle_endpoint_le x y).trans
      (mul_le_mul_of_nonneg_left hY (by norm_num))
  have hEndX : (∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
      sideWeight i * sideWeight (x - i + (y - j))) ≤ 66 * r := by
    have h := (sideWeight_rectangle_endpoint_le y x).trans
      (mul_le_mul_of_nonneg_left hX (by norm_num))
    rw [Finset.sum_comm] at h
    simpa only [Nat.add_comm] using h
  calc
    _ ≤ ∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
        ((4 * w) * (if M < i ∨ M < j then A (i, j) else 0) +
          (16 * c * w) * (sideWeight j * sideWeight (x - i + (y - j)) +
            sideWeight i * sideWeight (x - i + (y - j)))) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact rectangle_tail_point_le A hc hA hBound M x y i j
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _ = (4 * w) *
        (∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
          if M < i ∨ M < j then A (i, j) else 0) +
        (16 * c * w) *
          ((∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
            sideWeight j * sideWeight (x - i + (y - j))) +
          (∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
            sideWeight i * sideWeight (x - i + (y - j)))) := by
      simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    _ ≤ (4 * w) * (12 * c * r) + (16 * c * w) * (66 * r + 66 * r) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (rectangle_tail_mass_le A hc hA hBound M x y) (by positivity))
        (mul_le_mul_of_nonneg_left (add_le_add hEndY hEndX) (by positivity))
    _ = _ := by dsimp [w, r]; ring

end
end GinibreProducts.Estimates
