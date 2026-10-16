import GinibreProducts.Series.ChainCriticalMass
import GinibreProducts.Estimates.Convolution
import GinibreProducts.Limits.SingularProductAsymptotic
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# A finite factor convolved with the genuine singular chain

The finite factor retains its own critical amplitude.  The convolution
loses only an absolute constant and the actual inverse color count in the
singular coefficient.  All coefficients, including the axes, are covered.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations
noncomputable section

/-- Multiplication of actual weighted coefficients is a finite convolution.
The critical powers split exactly because the two index sums are fixed. -/
theorem bivariateWeightedTerm_mul_antidiagonal (r : ℝ)
    (A B : BivariateSeries ℝ) (x y : ℕ) :
    bivariateWeightedTerm r (A * B) (x, y) =
      ∑ p ∈ Finset.antidiagonal x, ∑ q ∈ Finset.antidiagonal y,
        bivariateWeightedTerm r A (p.1, q.1) *
          bivariateWeightedTerm r B (p.2, q.2) := by
  simp only [bivariateWeightedTerm, bivariateCoeff, PowerSeries.coeff_mul,
    map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  have hp' := Finset.mem_antidiagonal.mp hp
  have hq' := Finset.mem_antidiagonal.mp hq
  have hpow : x + y = (p.1 + q.1) + (p.2 + q.2) := by omega
  rw [hpow, pow_add]
  ring

theorem bivariateWeightedTerm_mul_range (r : ℝ)
    (A B : BivariateSeries ℝ) (x y : ℕ) :
    bivariateWeightedTerm r (A * B) (x, y) =
      ∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
        bivariateWeightedTerm r A (i, j) *
          bivariateWeightedTerm r B (x - i, y - j) := by
  rw [bivariateWeightedTerm_mul_antidiagonal,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ y

/-- The rectangle of two side allocations is contained in the three-factor
one-dimensional convolution.  Two uses of the proved constant 24 suffice. -/
theorem double_sideWeight_convolution_le (x y : ℕ) :
    (∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
      sideWeight i * sideWeight j * sideWeight ((x - i) + (y - j))) ≤
        (24 : ℝ) ^ 2 * sideWeight (x + y) := by
  have hinner (i : ℕ) (hi : i ∈ Finset.range (x + 1)) :
      (∑ j ∈ Finset.range (y + 1),
        sideWeight i * sideWeight j * sideWeight ((x - i) + (y - j))) ≤
          24 * (sideWeight i * sideWeight (x + y - i)) := by
    have hi' : i ≤ x := by have h := Finset.mem_range.mp hi; omega
    calc
      _ = sideWeight i * (∑ j ∈ Finset.range (y + 1),
          sideWeight j * sideWeight (x + y - i - j)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j ≤ y := by have h := Finset.mem_range.mp hj; omega
        rw [show (x - i) + (y - j) = x + y - i - j by omega]
        ring
      _ ≤ sideWeight i * (∑ j ∈ Finset.range (x + y - i + 1),
          sideWeight j * sideWeight (x + y - i - j)) := by
        apply mul_le_mul_of_nonneg_left _ (sideWeight_nonneg i)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.range_mono (by omega)
        · intro j hj hnot
          exact mul_nonneg (sideWeight_nonneg _) (sideWeight_nonneg _)
      _ ≤ sideWeight i * (24 * sideWeight (x + y - i)) :=
        mul_le_mul_of_nonneg_left
          (sideWeight_convolution_le_twenty_four (x + y - i)) (sideWeight_nonneg i)
      _ = _ := by ring
  calc
    _ ≤ ∑ i ∈ Finset.range (x + 1),
        24 * (sideWeight i * sideWeight (x + y - i)) :=
      Finset.sum_le_sum hinner
    _ = 24 * (∑ i ∈ Finset.range (x + 1),
        sideWeight i * sideWeight (x + y - i)) := by rw [Finset.mul_sum]
    _ ≤ 24 * (∑ i ∈ Finset.range (x + y + 1),
        sideWeight i * sideWeight (x + y - i)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.range_mono (by omega)
      · intro i hi hnot
        exact mul_nonneg (sideWeight_nonneg _) (sideWeight_nonneg _)
    _ ≤ 24 * (24 * sideWeight (x + y)) :=
      mul_le_mul_of_nonneg_left (sideWeight_convolution_le_twenty_four _) (by norm_num)
    _ = _ := by ring

/-- A two-side regular envelope convolved with a total-length envelope
keeps the latter decay.  The amplitude `a` can be the exact finite mass. -/
theorem bivariateWeightedTerm_mul_le_total_sideWeight (r : ℝ)
    (A B : BivariateSeries ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ x y, bivariateWeightedTerm r A (x, y) ≤
      a * sideWeight x * sideWeight y)
    (hB0 : ∀ x y, 0 ≤ bivariateWeightedTerm r B (x, y))
    (hB : ∀ x y, bivariateWeightedTerm r B (x, y) ≤ b * sideWeight (x + y))
    (x y : ℕ) :
    bivariateWeightedTerm r (A * B) (x, y) ≤
      (24 : ℝ) ^ 2 * a * b * sideWeight (x + y) := by
  rw [bivariateWeightedTerm_mul_range]
  calc
    _ ≤ ∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
        (a * sideWeight i * sideWeight j) * (b * sideWeight ((x - i) + (y - j))) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul (hA i j) (hB (x - i) (y - j))
        (hB0 _ _) (mul_nonneg (mul_nonneg ha (sideWeight_nonneg _)) (sideWeight_nonneg _))
    _ = (a * b) * (∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
        sideWeight i * sideWeight j * sideWeight ((x - i) + (y - j))) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ ≤ (a * b) * ((24 : ℝ) ^ 2 * sideWeight (x + y)) :=
      mul_le_mul_of_nonneg_left (double_sideWeight_convolution_le x y) (mul_nonneg ha hb)
    _ = _ := by ring

/-- The exact singular prefactor is no larger than the inverse color count. -/
theorem bCoefficientPrefactor_le_inverse_colorCount {K : ℕ} (hK : 0 < K) :
    bCoefficientPrefactor K ≤ 1 / ((K : ℝ) + 1) := by
  have hM : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hden : (0 : ℝ) < 2 * Real.pi * ((K : ℝ) + 1) ^ 3 := by positivity
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hlin : (K : ℝ) ≤ 2 * Real.pi * ((K : ℝ) + 1) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg K) (sub_nonneg.mpr hpi)]
  apply (sq_le_sq₀ (bCoefficientPrefactor_pos hK).le (by positivity)).mp
  rw [bCoefficientPrefactor_sq hK]
  apply (div_le_iff₀ hden).mpr
  have hid : (1 / ((K : ℝ) + 1)) ^ 2 *
      (2 * Real.pi * ((K : ℝ) + 1) ^ 3) = 2 * Real.pi * ((K : ℝ) + 1) := by
    field_simp [hM.ne']
    <;> ring
  rw [hid]
  exact hlin

theorem bivariateFussPsi_weightedTerm_bound {K : ℕ} (hK : 0 < K) (x y : ℕ) :
    bivariateWeightedTerm (rho K) (bivariateFussPsi K) (x, y) ≤
      (12 / ((K : ℝ) + 1)) * sideWeight (x + y) := by
  have hcoef : bivariateWeightedTerm (rho K) (bivariateFussPsi K) (x, y) ≤
      12 * bCoefficientPrefactor K * sideWeight (x + y) := by
    unfold bivariateWeightedTerm
    rw [bivariateFussPsi_coeff]
    by_cases hy : y = 0
    · rw [if_pos hy, zero_mul]
      exact mul_nonneg (mul_nonneg (by norm_num) (bCoefficientPrefactor_pos hK).le)
        (sideWeight_nonneg _)
    · rw [if_neg hy]
      simpa only [normalizedBCoefficient, mul_comm] using
        Limits.normalizedBCoefficient_le_prefactor_sideWeight hK (x + y)
  calc
    _ ≤ 12 * bCoefficientPrefactor K * sideWeight (x + y) := hcoef
    _ ≤ 12 * (1 / ((K : ℝ) + 1)) * sideWeight (x + y) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (bCoefficientPrefactor_le_inverse_colorCount hK)
          (by norm_num)) (sideWeight_nonneg _)
    _ = _ := by ring

/-- Applying the actual singular series to a finite factor preserves its
own amplitude and supplies one inverse power of the color count. -/
theorem bivariateWeightedTerm_mul_fussPsi_bound {K : ℕ} (hK : 0 < K)
    (A : BivariateSeries ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hA : ∀ x y, bivariateWeightedTerm (rho K) A (x, y) ≤
      a * sideWeight x * sideWeight y) (x y : ℕ) :
    bivariateWeightedTerm (rho K) (A * bivariateFussPsi K) (x, y) ≤
      (12 * (24 : ℝ) ^ 2) * a / ((K : ℝ) + 1) * sideWeight (x + y) := by
  have h := bivariateWeightedTerm_mul_le_total_sideWeight (rho K) A
    (bivariateFussPsi K) ha (by positivity : 0 ≤ 12 / ((K : ℝ) + 1)) hA
    (fun i j => mul_nonneg (bivariateFussPsi_nonnegative (R := ℝ) K i j)
      (pow_nonneg (rho_pos hK).le _)) (bivariateFussPsi_weightedTerm_bound hK) x y
  convert h using 1 <;> ring

end
end GinibreProducts.Decorations
