import GinibreProducts.Estimates.FiniteFussMultiplier
import GinibreProducts.Limits.SingularEdgeConvolution
import GinibreProducts.Decorations.BivariateCoefficientConvolution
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

namespace GinibreProducts.Limits
noncomputable section

private theorem finiteMultiplier_natCast_add_one_tendsto_atTop :
    Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨n, hn⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop n] with m hm
  have hnm : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
  linarith

/-- The common modulus for the raw `(p+q)^(-3/2)` asymptotic. -/
private def finiteMultiplierModulus (C : ℝ) (m : ℕ) : ℝ :=
  28 / ((m : ℝ) + 1) + 25932 * C * ((m : ℝ) + 1) ^ (-1 / 2 : ℝ)

private theorem finiteMultiplierModulus_tendsto_zero (C : ℝ) :
    Tendsto (finiteMultiplierModulus C) atTop (𝓝 0) := by
  unfold finiteMultiplierModulus
  have hInv := tendsto_inv_atTop_zero.comp finiteMultiplier_natCast_add_one_tendsto_atTop
  have hRpow : Tendsto (fun m : ℕ => ((m : ℝ) + 1) ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        finiteMultiplier_natCast_add_one_tendsto_atTop
  have hFirst : Tendsto (fun m : ℕ => 28 / ((m : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using hInv.const_mul 28
  simpa only [zero_add, mul_zero] using hFirst.add (hRpow.const_mul (25932 * C))

private theorem finiteMultiplier_cutoff_ratio_le (m : ℕ) :
    (44 + 6 * (m : ℝ)) / ((2 * (m + 1) ^ 2 : ℕ) : ℝ) ≤ 25 / ((m : ℝ) + 1) := by
  have hDen : (0 : ℝ) < ((2 * (m + 1) ^ 2 : ℕ) : ℝ) := by positivity
  apply (div_le_div_iff₀ hDen (by positivity : 0 < (m : ℝ) + 1)).mpr
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) m, sq_nonneg (m : ℝ)]

end
end GinibreProducts.Limits

namespace GinibreProducts.Estimates.FiniteFussMultiplier
noncomputable section

open Limits Decorations

variable {K : ℕ} {ι : Type*} [Fintype ι] (d : FiniteFussMultiplier K ι)

/-- The normalized expression on the left of the manuscript convolution
lemma, with the actual finite multiplier and its actual critical mass. -/
def normalizedSingularCoefficient (x y : ℕ) : ℝ :=
  bivariateWeightedTerm (rho K) (d.series * bivariateFussPsi K) (x, y) / d.criticalMass

/-- The upper bound also retains the exact singular prefactor, as needed
by the decorated-edge boundary estimates. -/
theorem singular_coefficient_prefactor_bound (hK : 0 < K) {c0 : ℝ} {s0 : ℕ}
    (hbounded : d.Bounded c0 s0) (x y : ℕ) :
    bivariateWeightedTerm (rho K) (d.series * bivariateFussPsi K) (x, y) ≤
      (12 * (24 : ℝ) ^ 2) * finiteFussMultiplierConstant c0 s0 * d.criticalMass *
        bCoefficientPrefactor K * sideWeight (x + y) := by
  have hC : 0 ≤ finiteFussMultiplierConstant c0 s0 := by
    unfold finiteFussMultiplierConstant
    positivity
  have h := bivariateWeightedTerm_mul_le_total_sideWeight (rho K) d.series
    (bivariateFussPsi K) (mul_nonneg hC (d.criticalMass_nonneg hK))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) (bCoefficientPrefactor_pos hK).le)
    (fun x y => d.coefficient_bound hK hbounded (x, y))
    (fun x y => normalizedPsiCoefficient_nonneg hK x y)
    (fun x y => normalizedPsiCoefficient_le hK x y) x y
  exact h.trans_eq (by ring)

/-- The singular upper bound keeps the exact multiplier mass. Zero masses
are allowed in this unnormalized form. -/
theorem singular_coefficient_bound (hK : 0 < K) {c0 : ℝ} {s0 : ℕ}
    (hbounded : d.Bounded c0 s0) (x y : ℕ) :
    bivariateWeightedTerm (rho K) (d.series * bivariateFussPsi K) (x, y) ≤
      (12 * (24 : ℝ) ^ 2) * finiteFussMultiplierConstant c0 s0 * d.criticalMass /
        ((K : ℝ) + 1) * sideWeight (x + y) := by
  have hC : 0 ≤ finiteFussMultiplierConstant c0 s0 := by
    unfold finiteFussMultiplierConstant
    positivity
  have h := bivariateWeightedTerm_mul_fussPsi_bound hK d.series
    (mul_nonneg hC (d.criticalMass_nonneg hK))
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
  let q : ℕ × ℕ → ℝ := bivariateWeightedTerm (rho K) d.series
  have hC : 0 ≤ finiteFussMultiplierConstant c0 s0 := by
    unfold finiteFussMultiplierConstant
    positivity
  have hBound (p : ℕ × ℕ) : q p ≤
      (finiteFussMultiplierConstant c0 s0 * d.criticalMass) *
        (sideWeight p.1 * sideWeight p.2) := by
    exact (d.coefficient_bound hK hbounded p).trans_eq (by ring)
  have h := psiCoefficientConvolution_error hK hL hML hx hy q d.criticalMass
    (finiteFussMultiplierConstant c0 s0) (d.criticalMass_nonneg hK) hC
    (fun p => d.coefficient_nonneg hK p) (d.total_mass hK) hBound
  have hExact : psiCoefficientConvolution K q x y =
      bivariateWeightedTerm (rho K) (d.series * bivariateFussPsi K) (x, y) := by
    exact (bivariateWeightedTerm_mul_range
      (rho K) d.series (bivariateFussPsi K) x y).symm
  rw [hExact] at h
  exact h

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
  have h := d.singular_coefficient_error hK hL hML hx hy hbounded
  have heq :
      |d.normalizedSingularCoefficient x y - bCoefficientPrefactor K * sideWeight (x + y)| =
        |bivariateWeightedTerm (rho K) (d.series * bivariateFussPsi K) (x, y) -
          d.criticalMass * bCoefficientPrefactor K * sideWeight (x + y)| / d.criticalMass := by
    have hCore : d.normalizedSingularCoefficient x y -
        bCoefficientPrefactor K * sideWeight (x + y) =
        (bivariateWeightedTerm (rho K) (d.series * bivariateFussPsi K) (x, y) -
          d.criticalMass * bCoefficientPrefactor K * sideWeight (x + y)) / d.criticalMass := by
      unfold normalizedSingularCoefficient
      field_simp [hW.ne']
    rw [hCore, abs_div, abs_of_pos hW]
  rw [heq]
  apply (div_le_iff₀ hW).mpr
  exact h.trans_eq (by ring)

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
  have hP : 0 ≤ bCoefficientPrefactor K := (bCoefficientPrefactor_pos hK).le
  let D : ℝ := ((44 + 6 * (M : ℝ)) / (L : ℝ)) +
    25932 * finiteFussMultiplierConstant c0 s0 * ((M : ℝ) + 1) ^ (-1 / 2 : ℝ)
  have hD : 0 ≤ D := by
    have hC : 0 ≤ finiteFussMultiplierConstant c0 s0 := by
      unfold finiteFussMultiplierConstant
      positivity
    dsimp [D]
    positivity
  have hSafe : bCoefficientPrefactor K * sideWeight (x + y) ≤
      bCoefficientLeading K (x + y) := by
    rw [bCoefficientLeading_eq_prefactor hK hn]
    apply mul_le_mul_of_nonneg_left _ hP
    exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hn) (by push_cast; linarith)
      (by norm_num)
  have hFirst : |d.normalizedSingularCoefficient x y -
      bCoefficientPrefactor K * sideWeight (x + y)| ≤
      D * bCoefficientLeading K (x + y) := by
    have h := d.normalized_singular_coefficient_error hK hL hML hx hy hbounded hne
    exact h.trans ((mul_le_mul_of_nonneg_right hSafe hD).trans_eq (by ring))
  have hSecond : |bCoefficientPrefactor K * sideWeight (x + y) -
      bCoefficientLeading K (x + y)| ≤
      (3 / ((x + y : ℕ) : ℝ)) * bCoefficientLeading K (x + y) := by
    have h3 : 0 ≤ 3 / ((x + y : ℕ) : ℝ) := by positivity
    calc
      _ = bCoefficientPrefactor K *
          |sideWeight (x + y) - ((x + y : ℕ) : ℝ) ^ (-3 / 2 : ℝ)| := by
        rw [bCoefficientLeading_eq_prefactor hK hn, ← mul_sub, abs_mul, abs_of_nonneg hP]
      _ ≤ bCoefficientPrefactor K *
          ((3 / ((x + y : ℕ) : ℝ)) * sideWeight (x + y)) := by
        apply mul_le_mul_of_nonneg_left _ hP
        simpa only [abs_sub_comm] using raw_singularWeight_error hn
      _ = (3 / ((x + y : ℕ) : ℝ)) *
          (bCoefficientPrefactor K * sideWeight (x + y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSafe h3
  have hTriangle := abs_add_le
    (d.normalizedSingularCoefficient x y - bCoefficientPrefactor K * sideWeight (x + y))
    (bCoefficientPrefactor K * sideWeight (x + y) - bCoefficientLeading K (x + y))
  rw [sub_add_sub_cancel] at hTriangle
  have hAbs := hTriangle.trans (add_le_add hFirst hSecond)
  have hEq : d.normalizedSingularCoefficient x y / bCoefficientLeading K (x + y) - 1 =
      (d.normalizedSingularCoefficient x y - bCoefficientLeading K (x + y)) /
        bCoefficientLeading K (x + y) := by field_simp [hB.ne']
  rw [hEq, abs_div, abs_of_pos hB]
  apply (div_le_iff₀ hB).mpr
  exact hAbs.trans_eq (by dsimp [D]; ring)

end
end GinibreProducts.Estimates.FiniteFussMultiplier

universe u

namespace GinibreProducts.Estimates.FiniteFussMultiplier
noncomputable section

open Limits

/-- The paper's relative `o(1)` is uniform over every positive `K`, every
finite index type, and every allowed nonzero multiplier. The threshold is
chosen before all of them, with only `c0` and `s0` fixed. -/
theorem normalized_singular_convolution_uniform (c0 : ℝ) (s0 : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ (K : ℕ) (ι : Type u) [Fintype ι]
      (d : FiniteFussMultiplier K ι), 0 < K → d.Bounded c0 s0 → d.series ≠ 0 →
      ∀ x y : ℕ, T ≤ min x y →
        |d.normalizedSingularCoefficient x y / bCoefficientLeading K (x + y) - 1| ≤ ε := by
  let C : ℝ := finiteFussMultiplierConstant c0 s0
  have hMod := finiteMultiplierModulus_tendsto_zero C
  obtain ⟨m, hm⟩ := (hMod.eventually (Iio_mem_nhds hε)).exists
  let L : ℕ := 2 * (m + 1) ^ 2
  have hL : 0 < L := by dsimp [L]; positivity
  have hML : 2 * m ≤ L := by dsimp [L]; nlinarith [Nat.zero_le m, Nat.zero_le (m ^ 2)]
  refine ⟨L + m, ?_⟩
  intro K ι _ d hK hbounded hne x y hxy
  have hx : L + m ≤ x := (le_min_iff.mp hxy).1
  have hy : L + m ≤ y := (le_min_iff.mp hxy).2
  have hn : 0 < x + y := by omega
  have hmn : m + 1 ≤ x + y := by omega
  have hmnR : (m : ℝ) + 1 ≤ ((x + y : ℕ) : ℝ) := by exact_mod_cast hmn
  have hExtra : 3 / ((x + y : ℕ) : ℝ) ≤ 3 / ((m : ℝ) + 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hmnR
  have h := d.normalized_singular_raw_relative_error hK hL hML hx hy hbounded hne
  calc
    _ ≤ (((44 + 6 * (m : ℝ)) / (L : ℝ)) +
        25932 * C * ((m : ℝ) + 1) ^ (-1 / 2 : ℝ)) +
        3 / ((x + y : ℕ) : ℝ) := h
    _ ≤ (25 / ((m : ℝ) + 1) +
        25932 * C * ((m : ℝ) + 1) ^ (-1 / 2 : ℝ)) +
        3 / ((m : ℝ) + 1) := by
      exact add_le_add (add_le_add (finiteMultiplier_cutoff_ratio_le m) (le_refl _)) hExtra
    _ = finiteMultiplierModulus C m := by unfold finiteMultiplierModulus; ring
    _ ≤ ε := hm.le

end
end GinibreProducts.Estimates.FiniteFussMultiplier
