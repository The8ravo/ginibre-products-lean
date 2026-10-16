import GinibreProducts.Limits.PsiCoefficient
import GinibreProducts.Limits.TruncatedPositiveConvolution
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

def psiCoefficientConvolution (K : ℕ) (q : ℕ × ℕ → ℝ) (x y : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
    q (i, j) * normalizedPsiCoefficient K (x - i) (y - j)

private theorem coefficient_square_missing_mass_le (q : ℕ × ℕ → ℝ) (W c : ℝ)
    (hc : 0 ≤ c) (hq : ∀ p, 0 ≤ q p) (hMass : (∑' p, q p) = W)
    (hBound : ∀ p, q p ≤ c * (sideWeight p.1 * sideWeight p.2)) (M : ℕ) :
    W - (∑ p ∈ (Finset.range (M + 1)) ×ˢ (Finset.range (M + 1)), q p) ≤
      12 * c * ((M : ℝ) + 1) ^ (-1 / 2 : ℝ) := by
  classical
  let S : Finset (ℕ × ℕ) := (Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))
  let small : ℕ × ℕ → ℝ := fun p => if p ∈ S then q p else 0
  let tail : ℕ × ℕ → ℝ := fun p => if M < p.1 ∨ M < p.2 then q p else 0
  have hqs : Summable q := Summable.of_nonneg_of_le hq hBound
    ((summable_sideWeight.mul_of_nonneg summable_sideWeight sideWeight_nonneg sideWeight_nonneg).mul_left c)
  have hss : Summable small := by
    apply Summable.of_nonneg_of_le _ _ hqs
    · intro p
      dsimp [small]
      split <;> simp only [hq, le_refl]
    · intro p
      dsimp [small]
      split <;> simp only [hq, le_refl]
  have hts : Summable tail := by
    apply Summable.of_nonneg_of_le _ _ hqs
    · intro p
      dsimp [tail]
      split <;> simp only [hq, le_refl]
    · intro p
      dsimp [tail]
      split <;> simp only [hq, le_refl]
  have hSmall : (∑' p, small p) = ∑ p ∈ S, q p := by
    rw [tsum_eq_sum (s := S) (fun p hp => by simp only [small, if_neg hp])]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [small, if_pos hp]
  have hSplit (p : ℕ × ℕ) : q p = small p + tail p := by
    dsimp [small, tail]
    have hMem : p ∈ S ↔ p.1 ≤ M ∧ p.2 ≤ M := by
      simp only [S, Finset.mem_product, Finset.mem_range]
      omega
    by_cases h₁ : p.1 ≤ M <;> by_cases h₂ : p.2 ≤ M <;>
      simp [hMem, h₁, h₂, show (M < p.1) ↔ ¬p.1 ≤ M by omega,
        show (M < p.2) ↔ ¬p.2 ≤ M by omega]
  have hDecomp : W = (∑ p ∈ S, q p) + ∑' p, tail p := by
    calc
      W = ∑' p, q p := hMass.symm
      _ = ∑' p, (small p + tail p) := tsum_congr hSplit
      _ = (∑' p, small p) + ∑' p, tail p := hss.tsum_add hts
      _ = _ := by rw [hSmall]
  have hTail : (∑' p, tail p) ≤ 12 * c * ((M : ℝ) + 1) ^ (-1 / 2 : ℝ) :=
    sideProductCoefficientTail_bound q c hc hq hBound M
  change W - (∑ p ∈ S, q p) ≤ _
  linarith

private theorem psi_rectangle_tail_le {K : ℕ} (hK : 0 < K)
    (q : ℕ × ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c) (hq : ∀ p, 0 ≤ q p)
    (hBound : ∀ p, q p ≤ c * (sideWeight p.1 * sideWeight p.2))
    (M x y : ℕ) (hx : M ≤ x) (hy : M ≤ y) :
    (∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
      if M < i ∨ M < j then q (i, j) * normalizedPsiCoefficient K (x - i) (y - j) else 0) ≤
      25920 * c * bCoefficientPrefactor K * sideWeight (x + y) *
        ((M : ℝ) + 1) ^ (-1 / 2 : ℝ) := by
  have hB : 0 ≤ bCoefficientPrefactor K := (bCoefficientPrefactor_pos hK).le
  calc
    _ ≤ ∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
        (12 * bCoefficientPrefactor K) *
          (if M < i ∨ M < j then q (i, j) * sideWeight (x - i + (y - j)) else 0) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      split_ifs
      · have h := mul_le_mul_of_nonneg_left (normalizedPsiCoefficient_le hK (x - i) (y - j)) (hq (i, j))
        exact h.trans_eq (by ring)
      · simp only [mul_zero, le_refl]
    _ = (12 * bCoefficientPrefactor K) *
        (∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
          if M < i ∨ M < j then q (i, j) * sideWeight (x - i + (y - j)) else 0) := by
      simp_rw [Finset.mul_sum]
    _ ≤ (12 * bCoefficientPrefactor K) *
        (2160 * c * sideWeight (x + y) * ((M : ℝ) + 1) ^ (-1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (rectangle_singular_convolution_tail_le q hc hq hBound M x y hx hy)
        (mul_nonneg (by norm_num) hB)
    _ = _ := by ring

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
    coefficient_square_missing_mass_le q W c hc hq hMass hBound M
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
  have h := abs_finite_convolution_sub_mass_le rect small hSmall q F W B δ (12 * c * r)
    (25920 * c * bCoefficientPrefactor K * sideWeight (x + y) * r)
    hq (fun p => normalizedPsiCoefficient_nonneg hK _ _) hB hδ hSmallMass hMissing hLocal hRemainder
  have hRect : (∑ p ∈ rect, q p * F p) = psiCoefficientConvolution K q x y := by
    dsimp only [rect]
    rw [Finset.sum_product]
    rfl
  rw [hRect] at h
  have hLeading : W * bCoefficientPrefactor K * sideWeight (x + y) = W * B := by
    dsimp [B]
    ring
  rw [hLeading]
  exact h.trans_eq (by dsimp [B, δ, c, r]; ring)

end
end GinibreProducts.Limits
