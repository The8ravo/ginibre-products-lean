import GinibreProducts.Estimates.FiniteFussMultiplier
import GinibreProducts.Limits.SingularEdgeConvolution
import GinibreProducts.Series.ChainCriticalMass
import GinibreProducts.Estimates.Convolution
import GinibreProducts.Limits.SingularProductAsymptotic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Convolution of arbitrary finite Fuss multipliers

The multiplier is a finite nonnegative combination of actual shifted powers
of the two independent Fuss series. Its shifts and exponent ratio have
arbitrary fixed bounds. The exact critical mass, coefficient envelope,
singular bound, and relative asymptotic are all uniform over its index type,
weights, and number of terms, as well as over every positive factor count.
-/

set_option autoImplicit false
open scoped BigOperators Topology
open Filter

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
  simp_rw [bivariateWeightedTerm_mul_antidiagonal,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- The rectangle of two side allocations is contained in the three-factor
one-dimensional convolution.  Two uses of the proved constant 24 suffice. -/
theorem double_sideWeight_convolution_le (x y : ℕ) :
    (∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
      sideWeight i * sideWeight j * sideWeight ((x - i) + (y - j))) ≤
        (24 : ℝ) ^ 2 * sideWeight (x + y) := by
  have hprefix (n m : ℕ) (hm : m ≤ n) :
      (∑ i ∈ Finset.range (m + 1), sideWeight i * sideWeight (n - i)) ≤
        24 * sideWeight n :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ => mul_nonneg (sideWeight_nonneg _) (sideWeight_nonneg _))).trans
      (sideWeight_convolution_le_twenty_four n)
  calc
    _ = ∑ i ∈ Finset.range (x + 1), sideWeight i *
        ∑ j ∈ Finset.range (y + 1), sideWeight j * sideWeight (x + y - i - j) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hi hj
      rw [show (x - i) + (y - j) = x + y - i - j by omega, mul_assoc]
    _ ≤ ∑ i ∈ Finset.range (x + 1), sideWeight i * (24 * sideWeight (x + y - i)) := by
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hprefix _ _ ?_)
        (sideWeight_nonneg i)
      have := Finset.mem_range.mp hi
      omega
    _ = 24 * (∑ i ∈ Finset.range (x + 1), sideWeight i * sideWeight (x + y - i)) := by
      simp_rw [mul_left_comm (sideWeight _) (24 : ℝ), ← Finset.mul_sum]
    _ ≤ 24 * (24 * sideWeight (x + y)) :=
      mul_le_mul_of_nonneg_left (hprefix (x + y) x (Nat.le_add_right _ _)) (by norm_num)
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
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul (hA i j) (hB (x - i) (y - j))
        (hB0 _ _) (mul_nonneg (mul_nonneg ha (sideWeight_nonneg _)) (sideWeight_nonneg _))
    _ = (a * b) * (∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
        sideWeight i * sideWeight j * sideWeight ((x - i) + (y - j))) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    _ ≤ (a * b) * ((24 : ℝ) ^ 2 * sideWeight (x + y)) :=
      mul_le_mul_of_nonneg_left (double_sideWeight_convolution_le x y) (mul_nonneg ha hb)
    _ = _ := by ring

/-- The exact singular prefactor is no larger than the inverse color count. -/
theorem bCoefficientPrefactor_le_inverse_colorCount {K : ℕ} (hK : 0 < K) :
    bCoefficientPrefactor K ≤ 1 / ((K : ℝ) + 1) := by
  apply (sq_le_sq₀ (bCoefficientPrefactor_pos hK).le (by positivity)).mp
  rw [bCoefficientPrefactor_sq hK, div_pow, one_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  nlinarith [mul_le_mul_of_nonneg_right hpi (show 0 ≤ ((K : ℝ) + 1) ^ 3 by positivity),
    sq_nonneg ((K : ℝ) + 1)]

theorem bivariateFussPsi_weightedTerm_bound {K : ℕ} (hK : 0 < K) (x y : ℕ) :
    bivariateWeightedTerm (rho K) (bivariateFussPsi K) (x, y) ≤
      (12 / ((K : ℝ) + 1)) * sideWeight (x + y) := by
  refine (Limits.normalizedPsiCoefficient_le hK x y).trans ?_
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (bCoefficientPrefactor_le_inverse_colorCount hK) (by norm_num))
    (sideWeight_nonneg _)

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
    (Limits.normalizedPsiCoefficient_nonneg hK) (bivariateFussPsi_weightedTerm_bound hK) x y
  convert h using 1
  ring

end
end GinibreProducts.Decorations

namespace GinibreProducts.Estimates.FiniteFussMultiplier
noncomputable section

open Limits Decorations

variable {K : ℕ} {ι : Type*} [Fintype ι] (d : FiniteFussMultiplier K ι)

/-- The normalized expression on the left of the manuscript convolution
lemma, with the actual finite multiplier and its actual critical mass. -/
def normalizedSingularCoefficient (x y : ℕ) : ℝ :=
  bivariateWeightedTerm (rho K) (d.series * bivariateFussPsi K) (x, y) / d.criticalMass

/-- The singular upper bound keeps the exact multiplier mass. Zero masses
are allowed in this unnormalized form. -/
theorem singular_coefficient_bound (hK : 0 < K) {c0 : ℝ} {s0 : ℕ}
    (hbounded : d.Bounded c0 s0) (x y : ℕ) :
    bivariateWeightedTerm (rho K) (d.series * bivariateFussPsi K) (x, y) ≤
      (12 * (24 : ℝ) ^ 2) * finiteFussMultiplierConstant c0 s0 * d.criticalMass /
        ((K : ℝ) + 1) * sideWeight (x + y) := by
  have h := bivariateWeightedTerm_mul_fussPsi_bound hK d.series
    (mul_nonneg (finiteFussMultiplierConstant_pos c0 s0).le (d.criticalMass_nonneg hK))
    (fun x y => d.coefficient_bound hK hbounded (x, y)) x y
  exact h.trans_eq (by ring)

/-- A quantitative relative error with a cutoff chosen independently of
the factor count, index type, multiplier weights, and number of terms. -/
theorem singular_coefficient_error {L M x y : ℕ}
    (hK : 0 < K) (hL : 0 < L) (hML : 2 * M ≤ L)
    (hx : L + M ≤ x) (hy : L + M ≤ y) {c0 : ℝ} {s0 : ℕ}
    (hbounded : d.Bounded c0 s0) :
    |bivariateWeightedTerm (rho K) (d.series * bivariateFussPsi K) (x, y) -
      d.criticalMass * bCoefficientPrefactor K * sideWeight (x + y)| ≤
      (d.criticalMass * (bCoefficientPrefactor K * sideWeight (x + y))) *
        (((44 + 6 * (M : ℝ)) / (L : ℝ)) +
          25932 * finiteFussMultiplierConstant c0 s0 * ((M : ℝ) + 1) ^ (-1 / 2 : ℝ)) := by
  rw [bivariateWeightedTerm_mul_range]
  exact psiCoefficientConvolution_error hK hL hML hx hy
    (bivariateWeightedTerm (rho K) d.series) d.criticalMass (finiteFussMultiplierConstant c0 s0)
    (d.criticalMass_nonneg hK) (finiteFussMultiplierConstant_pos c0 s0).le
    (d.coefficient_nonneg hK) (d.total_mass hK)
    (fun p => by simpa only [mul_assoc] using d.coefficient_bound hK hbounded p)

/-- The author's normalized all-index convolution bound. The only
nonvanishing assumption is that the represented series is nonzero. -/
theorem normalized_singular_coefficient_bound (hK : 0 < K) {c0 : ℝ} {s0 : ℕ}
    (hbounded : d.Bounded c0 s0) (hne : d.series ≠ 0) (x y : ℕ) :
    d.normalizedSingularCoefficient x y ≤
      (12 * (24 : ℝ) ^ 2) * finiteFussMultiplierConstant c0 s0 /
        ((K : ℝ) + 1) * sideWeight (x + y) := by
  have hW : 0 < d.criticalMass := d.criticalMass_pos_of_series_ne_zero hK hne
  unfold normalizedSingularCoefficient
  apply (div_le_iff₀ hW).mpr
  exact (d.singular_coefficient_bound hK hbounded x y).trans_eq (by ring)

/-- Normalization removes the exact mass from the common relative error. -/
theorem normalized_singular_coefficient_error {L M x y : ℕ}
    (hK : 0 < K) (hL : 0 < L) (hML : 2 * M ≤ L)
    (hx : L + M ≤ x) (hy : L + M ≤ y) {c0 : ℝ} {s0 : ℕ}
    (hbounded : d.Bounded c0 s0) (hne : d.series ≠ 0) :
    |d.normalizedSingularCoefficient x y - bCoefficientPrefactor K * sideWeight (x + y)| ≤
      (bCoefficientPrefactor K * sideWeight (x + y)) *
        (((44 + 6 * (M : ℝ)) / (L : ℝ)) +
          25932 * finiteFussMultiplierConstant c0 s0 * ((M : ℝ) + 1) ^ (-1 / 2 : ℝ)) := by
  have hW : 0 < d.criticalMass := d.criticalMass_pos_of_series_ne_zero hK hne
  rw [normalizedSingularCoefficient, div_sub' hW.ne', abs_div, abs_of_pos hW, div_le_iff₀ hW]
  rw [← mul_assoc d.criticalMass]
  exact (d.singular_coefficient_error hK hL hML hx hy hbounded).trans_eq (by ring)

/-- The leading term is exactly the paper's prefactor times
`(x+y)^(-3/2)`, rather than a constant-factor comparison. -/
theorem normalized_singular_raw_relative_error {L M x y : ℕ}
    (hK : 0 < K) (hL : 0 < L) (hML : 2 * M ≤ L)
    (hx : L + M ≤ x) (hy : L + M ≤ y) {c0 : ℝ} {s0 : ℕ}
    (hbounded : d.Bounded c0 s0) (hne : d.series ≠ 0) :
    |d.normalizedSingularCoefficient x y / bCoefficientLeading K (x + y) - 1| ≤
      (((44 + 6 * (M : ℝ)) / (L : ℝ)) +
        25932 * finiteFussMultiplierConstant c0 s0 * ((M : ℝ) + 1) ^ (-1 / 2 : ℝ)) +
        3 / ((x + y : ℕ) : ℝ) := by
  have hn : 0 < x + y := by omega
  have hB : 0 < bCoefficientLeading K (x + y) := bCoefficientLeading_pos hK hn
  let B := bCoefficientPrefactor K * sideWeight (x + y)
  let E := bCoefficientLeading K (x + y)
  let D : ℝ := ((44 + 6 * (M : ℝ)) / (L : ℝ)) +
    25932 * finiteFussMultiplierConstant c0 s0 * ((M : ℝ) + 1) ^ (-1 / 2 : ℝ)
  let δ : ℝ := 3 / ((x + y : ℕ) : ℝ)
  have hP : 0 ≤ bCoefficientPrefactor K := (bCoefficientPrefactor_pos hK).le
  have hSafe : B ≤ E := by
    dsimp [B, E, sideWeight]
    rw [bCoefficientLeading_eq_prefactor hK hn]
    apply mul_le_mul_of_nonneg_left _ hP
    exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hn) (by push_cast; linarith)
      (by norm_num)
  have hShift : |B - E| ≤ δ * B := by
    dsimp only [B, E, δ]
    rw [bCoefficientLeading_eq_prefactor hK hn, ← mul_sub, abs_mul, abs_of_nonneg hP,
      abs_sub_comm, mul_left_comm (3 / ((x + y : ℕ) : ℝ))]
    exact mul_le_mul_of_nonneg_left (raw_singularWeight_error hn) hP
  have hD : 0 ≤ D + δ := by
    have := (finiteFussMultiplierConstant_pos c0 s0).le
    dsimp [D, δ]
    positivity
  rw [div_sub' hB.ne', mul_one, abs_div, abs_of_pos hB, div_le_iff₀ hB]
  change |d.normalizedSingularCoefficient x y - E| ≤ (D + δ) * E
  have hNear : |d.normalizedSingularCoefficient x y - B| ≤ B * D :=
    d.normalized_singular_coefficient_error hK hL hML hx hy hbounded hne
  calc
    _ ≤ |d.normalizedSingularCoefficient x y - B| + |B - E| := abs_sub_le _ _ _
    _ ≤ B * D + δ * B := add_le_add hNear hShift
    _ = (D + δ) * B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hSafe hD

end
end GinibreProducts.Estimates.FiniteFussMultiplier

universe u

namespace GinibreProducts.Estimates.FiniteFussMultiplier
noncomputable section

open Limits Decorations

private theorem singularConvolution_cutoffs (C ε : ℝ) (hε : 0 < ε) :
    ∃ L M : ℕ, 0 < L ∧ 2 * M ≤ L ∧
      (44 + 6 * (M : ℝ)) / (L : ℝ) + 3 / (L : ℝ) +
        25932 * C * ((M : ℝ) + 1) ^ (-1 / 2 : ℝ) ≤ ε := by
  have hTop : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hTail : Tendsto (fun m : ℕ => 25932 * C * ((m : ℝ) + 1) ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hTop).const_mul (25932 * C)
  obtain ⟨M, hM⟩ := (hTail.eventually (Iio_mem_nhds (half_pos hε))).exists
  have hCut : Tendsto (fun l : ℕ => (47 + 6 * (M : ℝ)) / (l : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (47 + 6 * (M : ℝ))
  obtain ⟨L, hLM, hL⟩ := ((eventually_ge_atTop (2 * M + 1)).and
    (hCut.eventually (Iio_mem_nhds (half_pos hε)))).exists
  have hSmall : (44 + 6 * (M : ℝ)) / (L : ℝ) + 3 / (L : ℝ) < ε / 2 := by
    rw [← add_div, show (44 + 6 * (M : ℝ)) + 3 = 47 + 6 * (M : ℝ) by ring]
    exact hL
  exact ⟨L, M, by omega, by omega, by linarith only [hM, hSmall]⟩

/-- Uniform form with the all-index envelope as the leading weight.
The error keeps the full critical mass, including when that mass vanishes. -/
theorem singular_convolution_uniform (c0 : ℝ) (s0 : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ (K : ℕ) (ι : Type u) [Fintype ι] (d : FiniteFussMultiplier K ι),
      0 < K → d.Bounded c0 s0 → ∀ x y : ℕ, T ≤ min x y →
        |bivariateWeightedTerm (rho K) (d.series * bivariateFussPsi K) (x, y) -
          d.criticalMass * (bCoefficientPrefactor K * sideWeight (x + y))| ≤
        ε * (d.criticalMass * (bCoefficientPrefactor K * sideWeight (x + y))) := by
  obtain ⟨L, M, hL, hLM, hError⟩ :=
    singularConvolution_cutoffs (finiteFussMultiplierConstant c0 s0) ε hε
  refine ⟨L + M, ?_⟩
  intro K ι _ d hK hbounded x y hxy
  obtain ⟨hx, hy⟩ := le_min_iff.mp hxy
  have hSmall : (44 + 6 * (M : ℝ)) / (L : ℝ) +
      25932 * finiteFussMultiplierConstant c0 s0 * ((M : ℝ) + 1) ^ (-1 / 2 : ℝ) ≤ ε := by
    linarith only [hError, show 0 ≤ 3 / (L : ℝ) by positivity]
  have hMass := mul_nonneg (d.criticalMass_nonneg hK)
    (mul_nonneg (bCoefficientPrefactor_pos hK).le (sideWeight_nonneg (x + y)))
  simpa only [mul_comm ε, mul_assoc] using
    (d.singular_coefficient_error hK hL hLM hx hy hbounded).trans
      (mul_le_mul_of_nonneg_left hSmall hMass)

/-- The paper's relative `o(1)` is uniform over every positive `K`, every
finite index type, and every allowed nonzero multiplier. The threshold is
chosen before all of them, with only `c0` and `s0` fixed. -/
theorem normalized_singular_convolution_uniform (c0 : ℝ) (s0 : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ (K : ℕ) (ι : Type u) [Fintype ι]
      (d : FiniteFussMultiplier K ι), 0 < K → d.Bounded c0 s0 → d.series ≠ 0 →
      ∀ x y : ℕ, T ≤ min x y →
        |d.normalizedSingularCoefficient x y / bCoefficientLeading K (x + y) - 1| ≤ ε := by
  obtain ⟨L, M, hL, hLM, hError⟩ :=
    singularConvolution_cutoffs (finiteFussMultiplierConstant c0 s0) ε hε
  refine ⟨L + M, ?_⟩
  intro K ι _ d hK hbounded hne x y hxy
  obtain ⟨hx, hy⟩ := le_min_iff.mp hxy
  have hSum : L ≤ x + y := by omega
  have hExtra : 3 / ((x + y : ℕ) : ℝ) ≤ 3 / (L : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hSum)
  have h := d.normalized_singular_raw_relative_error hK hL hLM hx hy hbounded hne
  linarith only [h, hExtra, hError]

end
end GinibreProducts.Estimates.FiniteFussMultiplier
