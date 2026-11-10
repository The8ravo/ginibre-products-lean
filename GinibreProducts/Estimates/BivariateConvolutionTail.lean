import GinibreProducts.Estimates.SingularRegularStability
import GinibreProducts.Estimates.SideWeightTail
import Mathlib.Topology.Algebra.InfiniteSum.Ring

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
  calc
    _ = ∑ i ∈ Finset.range (x + 1), sideWeight (i + v) := by
      simpa using Finset.sum_range_reflect (fun i => sideWeight (i + v)) (x + 1)
    _ ≤ _ := sideWeight_add_sum_le v x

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
  simp_rw [← Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range (y + 1),
        sideWeight j * (3 * fractionalWeight (-1 / 2 : ℝ) (y - j)) :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (sideWeight_sub_add_sum_le x (y - j)) (sideWeight_nonneg j)
    _ = 3 * (∑ j ∈ Finset.range (y + 1),
        sideWeight j * fractionalWeight (-1 / 2 : ℝ) (y - j)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := by
      simpa only [← mul_assoc, show (3 : ℝ) * 22 = 66 by norm_num] using mul_le_mul_of_nonneg_left
        (sideWeight_fractionalWeight_convolution_le (-1 / 2 : ℝ) (by norm_num) y)
        (by norm_num : (0 : ℝ) ≤ 3)

/-- Outside the square, at least one factor is in its one-dimensional tail. -/
theorem sideProductCoefficientTail_bound (A : ℕ × ℕ → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hA : ∀ p, 0 ≤ A p)
    (hbound : ∀ p, A p ≤ c * (sideWeight p.1 * sideWeight p.2)) (M : ℕ) :
    (∑' p : ℕ × ℕ, if M < p.1 ∨ M < p.2 then A p else 0) ≤
      12 * c * ((M : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
  let t (n : ℕ) := if M < n then sideWeight n else 0
  have ht0 (n : ℕ) : 0 ≤ t n := by dsimp [t]; split <;> simp [sideWeight_nonneg]
  have ht : Summable t := Summable.of_nonneg_of_le ht0
    (fun n => by dsimp [t]; split <;> simp [sideWeight_nonneg]) summable_sideWeight
  let L (p : ℕ × ℕ) := t p.1 * sideWeight p.2
  let R (p : ℕ × ℕ) := sideWeight p.1 * t p.2
  have hL : Summable L :=
    ht.mul_of_nonneg summable_sideWeight ht0 sideWeight_nonneg
  have hR : Summable R :=
    summable_sideWeight.mul_of_nonneg ht sideWeight_nonneg ht0
  let T (p : ℕ × ℕ) := if M < p.1 ∨ M < p.2 then A p else 0
  have hT0 (p : ℕ × ℕ) : 0 ≤ T p := by dsimp [T]; split <;> simp [hA]
  have hdom (p : ℕ × ℕ) : T p ≤ c * (L p + R p) := by
    have hLp : 0 ≤ L p := mul_nonneg (ht0 _) (sideWeight_nonneg _)
    have hRp : 0 ≤ R p := mul_nonneg (sideWeight_nonneg _) (ht0 _)
    by_cases hp : M < p.1 ∨ M < p.2
    · simp only [T, if_pos hp]
      apply (hbound p).trans (mul_le_mul_of_nonneg_left ?_ hc)
      rcases hp with h | h
      · simpa only [L, t, if_pos h] using
          (show L p ≤ L p + R p from le_add_of_nonneg_right hRp)
      · simpa only [R, t, if_pos h] using
          (show R p ≤ L p + R p from le_add_of_nonneg_left hLp)
    · simp only [T, if_neg hp]
      exact mul_nonneg hc (add_nonneg hLp hRp)
  have hLR := (hL.add hR).mul_left c
  have hT : Summable T := Summable.of_nonneg_of_le hT0 hdom hLR
  let r := ((M : ℝ) + 1) ^ (-(1 : ℝ) / 2)
  have hr : 0 ≤ r := Real.rpow_nonneg (by positivity) _
  have hmassT : (∑' n, t n) ≤ 2 * r := sideWeight_tail_le M
  have hmass := sideWeight_tsum_le_three
  have hprod := mul_le_mul hmassT hmass (tsum_nonneg sideWeight_nonneg)
    (mul_nonneg (by norm_num) hr)
  calc
    (∑' p, T p) ≤ ∑' p, c * (L p + R p) := hT.tsum_le_tsum hdom hLR
    _ = c * ((∑' n, t n) * (∑' n, sideWeight n) +
        (∑' n, sideWeight n) * (∑' n, t n)) := by
      rw [tsum_mul_left, hL.tsum_add hR,
        ht.tsum_mul_tsum summable_sideWeight hL,
        summable_sideWeight.tsum_mul_tsum ht hR]
    _ = c * ((∑' n, t n) * (∑' n, sideWeight n) +
        (∑' n, t n) * (∑' n, sideWeight n)) := by ring
    _ ≤ c * (2 * r * 3 + 2 * r * 3) :=
      mul_le_mul_of_nonneg_left (add_le_add hprod hprod) hc
    _ = _ := by dsimp [r]; ring

private theorem rectangle_tail_mass_le (A : ℕ × ℕ → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hA : ∀ p, 0 ≤ A p)
    (hBound : ∀ p, A p ≤ c * (sideWeight p.1 * sideWeight p.2)) (M x y : ℕ) :
    (∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
      if M < i ∨ M < j then A (i, j) else 0) ≤
        12 * c * ((M : ℝ) + 1) ^ (-1 / 2 : ℝ) := by
  let T : ℕ × ℕ → ℝ := fun p => if M < p.1 ∨ M < p.2 then A p else 0
  have hAs : Summable A := Summable.of_nonneg_of_le hA hBound
    ((summable_sideWeight.mul_of_nonneg summable_sideWeight sideWeight_nonneg sideWeight_nonneg).mul_left c)
  have hTs : Summable T := (hAs.indicator {p : ℕ × ℕ | M < p.1 ∨ M < p.2}).congr
    (fun p => by by_cases hp : M < p.1 ∨ M < p.2 <;> simp [T, hp])
  change (∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1), T (i, j)) ≤ _
  rw [← Finset.sum_product (f := T)]
  exact (hTs.sum_le_tsum _ (fun p _ => ite_nonneg (hA p) le_rfl)).trans
    (sideProductCoefficientTail_bound A c hc hA hBound M)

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
  let v := sideWeight (x - i + (y - j))
  let w := sideWeight (x + y)
  have hv : 0 ≤ v := sideWeight_nonneg _
  have hw : 0 ≤ w := sideWeight_nonneg _
  have hExtra : 0 ≤ (16 * c * w) * (sideWeight j * v + sideWeight i * v) :=
    mul_nonneg (by positivity) (add_nonneg (mul_nonneg (sideWeight_nonneg j) hv)
      (mul_nonneg (sideWeight_nonneg i) hv))
  split_ifs with hTail
  · by_cases hRem : x + y + 1 ≤ 2 * (x - i + (y - j) + 1)
    · calc
        A (i, j) * v ≤ A (i, j) * (4 * w) :=
          mul_le_mul_of_nonneg_left (sideWeight_le_four_mul hRem) (hA _)
        _ ≤ _ := by rw [mul_comm (A (i, j))]; exact le_add_of_nonneg_right hExtra
    · have hLarge : x + y + 1 ≤ 4 * (i + 1) ∨ x + y + 1 ≤ 4 * (j + 1) := by omega
      have endpoint (a b : ℕ) (ha : x + y + 1 ≤ 4 * (a + 1)) :
          c * (sideWeight a * sideWeight b) * v ≤
            (16 * c * w) * (sideWeight b * v + sideWeight a * v) := calc
        _ = sideWeight a * (c * sideWeight b * v) := by ring
        _ ≤ (16 * w) * (c * sideWeight b * v) :=
          mul_le_mul_of_nonneg_right (sideWeight_le_sixteen_mul ha)
            (mul_nonneg (mul_nonneg hc (sideWeight_nonneg b)) hv)
        _ = (16 * c * w) * (sideWeight b * v) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (mul_nonneg (sideWeight_nonneg a) hv)) (by positivity)
      apply (mul_le_mul_of_nonneg_right (hBound (i, j)) hv).trans
      refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by positivity : 0 ≤ 4 * w) (hA _)))
      rcases hLarge with h | h
      · exact endpoint i j h
      · simpa only [mul_comm (sideWeight j) (sideWeight i),
          add_comm (sideWeight i * v) (sideWeight j * v)] using endpoint j i h
  · simpa only [mul_zero, zero_add] using hExtra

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
  have hEnd (a b : ℕ) (hb : M ≤ b) :
      (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
        sideWeight j * sideWeight (a - i + (b - j))) ≤ 66 * r := by
    apply (sideWeight_rectangle_endpoint_le a b).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hb 1) (by norm_num)
  have hEndX : (∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
      sideWeight i * sideWeight (x - i + (y - j))) ≤ 66 * r := by
    have h := hEnd y x hx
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
        (mul_le_mul_of_nonneg_left (add_le_add (hEnd x y hy) hEndX) (by positivity))
    _ = _ := by dsimp [w, r]; ring

end
end GinibreProducts.Estimates
