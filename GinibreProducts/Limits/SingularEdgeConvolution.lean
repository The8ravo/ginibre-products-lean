import GinibreProducts.Limits.SingularProductAsymptotic
import GinibreProducts.Series.ChainCriticalMass
import GinibreProducts.Estimates.BivariateConvolutionTail

/-!
# Decoration-independent asymptotics of a genuine singular edge convolution

The array `q` may be the actual weighted coefficients of any literal finite
end-chain, corner, and multiplier product.  Its exact critical mass is `W`.
Both the local shift error and the endpoint remainder retain that mass.
-/

set_option autoImplicit false
open scoped BigOperators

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
  have hcompl : ((S : Set (ℕ × ℕ))ᶜ).indicator q =
      fun p => if M < p.1 ∨ M < p.2 then q p else 0 := by
    funext p
    have hp : p ∈ ((S : Set (ℕ × ℕ))ᶜ) ↔ M < p.1 ∨ M < p.2 := by
      simp only [S, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_product, Finset.mem_range]
      omega
    simp only [Set.indicator, hp]
  have hsplit := hqs.sum_add_tsum_compl (s := S)
  rw [tsum_subtype, hcompl, hMass] at hsplit
  change W - (∑ p ∈ S, q p) ≤ _
  rw [← hsplit, add_sub_cancel_left]
  exact sideProductCoefficientTail_bound q c hc hq hBound M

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
