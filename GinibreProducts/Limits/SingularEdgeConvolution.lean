import GinibreProducts.Limits.SingularProductAsymptotic
import GinibreProducts.Series.ChainCriticalMass
import GinibreProducts.Estimates.SingularRegularStability
import GinibreProducts.Estimates.Convolution
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Decoration-independent asymptotics of a genuine singular edge convolution

The array `q` may be the actual weighted coefficients of any literal finite
end-chain, corner, and multiplier product.  Its exact critical mass is `W`.
Both the local shift error and the endpoint remainder retain that mass.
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
  have hsum := Finset.sum_le_sum (s := Finset.range (x + 1)) fun i hi =>
    Finset.sum_le_sum (s := Finset.range (y + 1)) fun j hj =>
      rectangle_tail_point_le A hc hA hBound M x y i j
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hbound := add_le_add
    (mul_le_mul_of_nonneg_left (rectangle_tail_mass_le A hc hA hBound M x y)
      (by positivity : 0 ≤ 4 * w))
    (mul_le_mul_of_nonneg_left (add_le_add (hEnd x y hy) hEndX)
      (by positivity : 0 ≤ 16 * c * w))
  simp only [← Finset.mul_sum] at hbound
  refine hsum.trans (hbound.trans_eq ?_)
  dsimp [w, r]
  ring

end
end GinibreProducts.Estimates

namespace GinibreProducts.Limits
noncomputable section

open Estimates

def normalizedPsiCoefficient (K x y : ℕ) : ℝ :=
  bivariateWeightedTerm (rho K) (bivariateFussPsi K) (x, y)

theorem normalizedPsiCoefficient_eq (K x y : ℕ) :
    normalizedPsiCoefficient K x y =
      if y = 0 then 0 else normalizedBCoefficient K (x + y) := by
  unfold normalizedPsiCoefficient bivariateWeightedTerm
  rw [bivariateFussPsi_coeff]
  split_ifs <;> simp only [normalizedBCoefficient, mul_comm, mul_zero]

theorem normalizedPsiCoefficient_nonneg {K : ℕ} (hK : 0 < K) (x y : ℕ) :
    0 ≤ normalizedPsiCoefficient K x y := by
  rw [normalizedPsiCoefficient_eq]
  split
  · exact le_rfl
  · exact normalizedBCoefficient_nonneg_all hK _

theorem normalizedPsiCoefficient_le {K : ℕ} (hK : 0 < K) (x y : ℕ) :
    normalizedPsiCoefficient K x y ≤ 12 * bCoefficientPrefactor K * sideWeight (x + y) := by
  rw [normalizedPsiCoefficient_eq]
  split
  · exact mul_nonneg (mul_nonneg (by norm_num) (bCoefficientPrefactor_pos hK).le)
      (sideWeight_nonneg _)
  · exact normalizedBCoefficient_le_prefactor_sideWeight hK _

/-- On a positive two-side interior, every shift in a fixed square has one
common relative coefficient error.  Its constant is independent of `K`. -/
theorem normalizedPsiCoefficient_shift_error {K L M x y i j : ℕ}
    (hK : 0 < K) (hL : 0 < L) (hML : 2 * M ≤ L)
    (hx : L + M ≤ x) (hy : L + M ≤ y) (hi : i ≤ M) (hj : j ≤ M) :
    |normalizedPsiCoefficient K (x - i) (y - j) -
      bCoefficientPrefactor K * sideWeight (x + y)| ≤
        ((44 + 6 * (M : ℝ)) / (L : ℝ)) *
          (bCoefficientPrefactor K * sideWeight (x + y)) := by
  let u : ℕ := x - i + (y - j)
  let d : ℕ := i + j
  have hTotal : u + d = x + y := by dsimp [u, d]; omega
  have hu : L ≤ u := by dsimp [u]; omega
  have hu0 : 0 < u := hL.trans_le hu
  have hd : d ≤ 2 * M := by dsimp [d]; omega
  have hdu : d ≤ u + 1 := by omega
  have hy0 : y - j ≠ 0 := by omega
  have hB : 0 ≤ bCoefficientPrefactor K := (bCoefficientPrefactor_pos hK).le
  have hW : 0 ≤ sideWeight (x + y) := sideWeight_nonneg _
  have hCoeff : |normalizedPsiCoefficient K (x - i) (y - j) -
      bCoefficientPrefactor K * sideWeight u| ≤
        (11 / (u : ℝ)) * (bCoefficientPrefactor K * sideWeight u) := by
    rw [normalizedPsiCoefficient_eq, if_neg hy0]
    exact normalizedBCoefficient_sideWeight_error hK hu0
  have hWu : sideWeight u ≤ 4 * sideWeight (x + y) :=
    sideWeight_le_four_mul (by omega)
  have hFirst : |normalizedPsiCoefficient K (x - i) (y - j) -
      bCoefficientPrefactor K * sideWeight u| ≤
        (44 / (L : ℝ)) * (bCoefficientPrefactor K * sideWeight (x + y)) := calc
    _ ≤ _ := hCoeff
    _ ≤ (11 / (L : ℝ)) * (bCoefficientPrefactor K * (4 * sideWeight (x + y))) :=
      mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr hL) (Nat.cast_le.mpr hu))
        (mul_le_mul_of_nonneg_left hWu hB) (mul_nonneg hB (sideWeight_nonneg _)) (by positivity)
    _ = _ := by ring
  have hRatio : (3 * (d : ℝ) / ((u : ℝ) + 1)) ≤ 6 * (M : ℝ) / (L : ℝ) :=
    div_le_div₀ (by positivity) (by exact_mod_cast (by omega : 3 * d ≤ 6 * M))
      (Nat.cast_pos.mpr hL) (by exact_mod_cast (by omega : L ≤ u + 1))
  have hShift : |bCoefficientPrefactor K * sideWeight u -
      bCoefficientPrefactor K * sideWeight (x + y)| ≤
        (6 * (M : ℝ) / (L : ℝ)) * (bCoefficientPrefactor K * sideWeight (x + y)) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hB]
    have h := sideWeight_add_error u d hdu
    rw [hTotal] at h
    exact (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right hRatio hW)) hB).trans_eq
      (by ring)
  calc
    _ ≤ |normalizedPsiCoefficient K (x - i) (y - j) - bCoefficientPrefactor K * sideWeight u| +
        |bCoefficientPrefactor K * sideWeight u - bCoefficientPrefactor K * sideWeight (x + y)| :=
      abs_sub_le _ _ _
    _ ≤ _ := (add_le_add hFirst hShift).trans_eq (by ring)


def psiCoefficientConvolution (K : ℕ) (q : ℕ × ℕ → ℝ) (x y : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
    q (i, j) * normalizedPsiCoefficient K (x - i) (y - j)

private theorem coefficient_square_missing_mass_le (q : ℕ × ℕ → ℝ) (W c : ℝ)
    (hc : 0 ≤ c) (hq : ∀ p, 0 ≤ q p) (hqs : Summable q) (hMass : (∑' p, q p) = W)
    (hBound : ∀ p, q p ≤ c * (sideWeight p.1 * sideWeight p.2)) (M : ℕ) :
    W - (∑ p ∈ (Finset.range (M + 1)) ×ˢ (Finset.range (M + 1)), q p) ≤
      12 * c * ((M : ℝ) + 1) ^ (-1 / 2 : ℝ) := by
  let S : Finset (ℕ × ℕ) := (Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))
  have hsplit := hqs.sum_add_tsum_compl (s := S)
  rw [tsum_subtype, hMass] at hsplit
  change W - (∑ p ∈ S, q p) ≤ _
  rw [← hsplit, add_sub_cancel_left]
  simpa only [S, Set.indicator, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_product,
    Finset.mem_range, Nat.lt_succ_iff, not_and_or, not_le] using
    sideProductCoefficientTail_bound q c hc hq hBound M

private theorem psi_rectangle_tail_le {K : ℕ} (hK : 0 < K)
    (q : ℕ × ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c) (hq : ∀ p, 0 ≤ q p)
    (hBound : ∀ p, q p ≤ c * (sideWeight p.1 * sideWeight p.2))
    (M x y : ℕ) (hx : M ≤ x) (hy : M ≤ y) :
    (∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
      if M < i ∨ M < j then q (i, j) * normalizedPsiCoefficient K (x - i) (y - j) else 0) ≤
      25920 * c * bCoefficientPrefactor K * sideWeight (x + y) *
        ((M : ℝ) + 1) ^ (-1 / 2 : ℝ) := by
  have hB : 0 ≤ bCoefficientPrefactor K := (bCoefficientPrefactor_pos hK).le
  have hpoint (i j : ℕ) :
      (if M < i ∨ M < j then q (i, j) * normalizedPsiCoefficient K (x - i) (y - j) else 0) ≤
        (12 * bCoefficientPrefactor K) *
          (if M < i ∨ M < j then q (i, j) * sideWeight (x - i + (y - j)) else 0) := by
    split_ifs
    · simpa only [mul_left_comm] using
        mul_le_mul_of_nonneg_left (normalizedPsiCoefficient_le hK (x - i) (y - j)) (hq (i, j))
    · simp
  have hsum := Finset.sum_le_sum (s := Finset.range (x + 1)) (fun i _ =>
    Finset.sum_le_sum (s := Finset.range (y + 1)) (fun j _ => hpoint i j))
  simp only [← Finset.mul_sum] at hsum
  refine hsum.trans ?_
  convert mul_le_mul_of_nonneg_left (rectangle_singular_convolution_tail_le q hc hq hBound M x y hx hy)
    (by positivity : 0 ≤ 12 * bCoefficientPrefactor K) using 1
  ring

/-- The exact critical mass multiplies one common relative error modulus.
Zero masses are allowed, and no division by a decoration weight occurs. -/
theorem psiCoefficientConvolution_error {K L M x y : ℕ}
    (hK : 0 < K) (hL : 0 < L) (hML : 2 * M ≤ L)
    (hx : L + M ≤ x) (hy : L + M ≤ y)
    (q : ℕ × ℕ → ℝ) (W C : ℝ) (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hq : ∀ p, 0 ≤ q p) (hMass : (∑' p, q p) = W)
    (hBound : ∀ p, q p ≤ (C * W) * (sideWeight p.1 * sideWeight p.2)) :
    |psiCoefficientConvolution K q x y - W * bCoefficientPrefactor K * sideWeight (x + y)| ≤
      (W * (bCoefficientPrefactor K * sideWeight (x + y))) *
        (((44 + 6 * (M : ℝ)) / (L : ℝ)) +
          25932 * C * ((M : ℝ) + 1) ^ (-1 / 2 : ℝ)) := by
  classical
  let rect : Finset (ℕ × ℕ) := (Finset.range (x + 1)) ×ˢ (Finset.range (y + 1))
  let small : Finset (ℕ × ℕ) := (Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))
  let F : ℕ × ℕ → ℝ := fun p => normalizedPsiCoefficient K (x - p.1) (y - p.2)
  let c : ℝ := C * W
  let r : ℝ := ((M : ℝ) + 1) ^ (-1 / 2 : ℝ)
  let B : ℝ := bCoefficientPrefactor K * sideWeight (x + y)
  let δ : ℝ := (44 + 6 * (M : ℝ)) / (L : ℝ)
  have hc : 0 ≤ c := mul_nonneg hC hW
  have hB : 0 ≤ B := mul_nonneg (bCoefficientPrefactor_pos hK).le (sideWeight_nonneg _)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hSmall : small ⊆ rect := by
    intro p hp
    simp only [small, rect, Finset.mem_product, Finset.mem_range] at hp ⊢
    constructor <;> omega
  have hqs : Summable q := Summable.of_nonneg_of_le hq hBound
    ((summable_sideWeight.mul_of_nonneg summable_sideWeight sideWeight_nonneg sideWeight_nonneg).mul_left c)
  have hSmallMass : (∑ p ∈ small, q p) ≤ W := by
    rw [← hMass]
    exact hqs.sum_le_tsum small (fun p _ => hq p)
  have hMissing : W - (∑ p ∈ small, q p) ≤ 12 * c * r :=
    coefficient_square_missing_mass_le q W c hc hq hqs hMass hBound M
  have hLocal (p : ℕ × ℕ) (hp : p ∈ small) : |F p - B| ≤ δ * B := by
    have hp' : p.1 ≤ M ∧ p.2 ≤ M := by
      simpa only [small, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] using hp
    exact normalizedPsiCoefficient_shift_error hK hL hML hx hy hp'.1 hp'.2
  have hTailEq : (∑ p ∈ rect \ small, q p * F p) =
      ∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
        if M < i ∨ M < j then q (i, j) * F (i, j) else 0 := by
    rw [← Finset.sum_product', ← Finset.sum_filter]
    congr 1
    ext p
    simp only [rect, small, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range]
    omega
  have hRemainder : (∑ p ∈ rect \ small, q p * F p) ≤
      25920 * c * bCoefficientPrefactor K * sideWeight (x + y) * r := by
    rw [hTailEq]
    exact psi_rectangle_tail_le hK q hc hq hBound M x y (by omega) (by omega)
  let S : ℝ := ∑ p ∈ small, q p
  let T : ℝ := ∑ p ∈ rect \ small, q p * F p
  have hlocal : |∑ p ∈ small, q p * (F p - B)| ≤ δ * B * W := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ p ∈ small, δ * B * q p := Finset.sum_le_sum fun p hp => by
        rw [abs_mul, abs_of_nonneg (hq p), mul_comm (δ * B)]
        exact mul_le_mul_of_nonneg_left (hLocal p hp) (hq p)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hSmallMass (mul_nonneg hδ hB)
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun p _ =>
    mul_nonneg (hq p) (normalizedPsiCoefficient_nonneg hK _ _)
  have hWB : 0 ≤ (W - S) * B := mul_nonneg (sub_nonneg.mpr hSmallMass) hB
  have htail : |T - (W - S) * B| ≤
      25920 * c * bCoefficientPrefactor K * sideWeight (x + y) * r + B * (12 * c * r) := by
    calc
      _ ≤ T + (W - S) * B := abs_le.mpr ⟨by linarith, by linarith⟩
      _ ≤ _ := add_le_add hRemainder (by
        rw [mul_comm B]
        exact mul_le_mul_of_nonneg_right hMissing hB)
  have hConv : psiCoefficientConvolution K q x y = ∑ p ∈ rect, q p * F p := by
    dsimp only [rect, psiCoefficientConvolution]
    rw [Finset.sum_product]
  rw [hConv, mul_assoc W, show bCoefficientPrefactor K * sideWeight (x + y) = B from rfl]
  calc
    _ = |(∑ p ∈ small, q p * (F p - B)) + (T - (W - S) * B)| := by
      congr 1
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_sdiff (f := fun p => q p * F p) hSmall]
      change T + _ - _ = _ - S * B + _
      ring
    _ ≤ |∑ p ∈ small, q p * (F p - B)| + |T - (W - S) * B| := abs_add_le _ _
    _ ≤ _ := (add_le_add hlocal htail).trans_eq (by dsimp [B, δ, c, r]; ring)

end
end GinibreProducts.Limits
