import GinibreProducts.Estimates.FussBounds
import GinibreProducts.Series.ChainCriticalMass

/-!
# Arbitrary finite nonnegative Fuss multipliers

A finite multiplier is a nonnegative linear combination of the monomials
`u^alpha * v^beta * F_K(u)^mu * F_K(v)^nu`. Its actual critical coefficient
sum is the corresponding finite critical evaluation. Bounded shifts and
bounded exponent ratios give a product envelope with a constant depending
only on those two bounds, uniformly in the number and weights of the terms.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Estimates

noncomputable section

/-- The constant for a two-variable finite multiplier. -/
def finiteFussMultiplierConstant (c0 : ℝ) (s0 : ℕ) : ℝ :=
  ((4 : ℝ) ^ s0 * fussPowerBoundConstant c0) ^ 2

theorem finiteFussMultiplierConstant_pos (c0 : ℝ) (s0 : ℕ) :
    0 < finiteFussMultiplierConstant c0 s0 := by
  unfold finiteFussMultiplierConstant
  exact pow_pos (mul_pos (by positivity) (fussPowerBoundConstant_pos c0)) _

private theorem summable_scalarWeightedTerm_X_pow_mul (r : ℝ) (A : PowerSeries ℝ)
    (hA : Summable (scalarWeightedTerm r A)) (t : ℕ) :
    Summable (scalarWeightedTerm r (PowerSeries.X ^ t * A)) := by
  induction t with
  | zero => simpa only [pow_zero, one_mul] using hA
  | succ t ih =>
      have he : PowerSeries.X ^ (t + 1) * A =
          PowerSeries.X * (PowerSeries.X ^ t * A) := by
        rw [pow_succ]
        ac_rfl
      rw [he]
      exact summable_scalarWeightedTerm_X_mul r _ ih

private theorem scalarWeightedMass_X_pow_mul (r : ℝ) (A : PowerSeries ℝ)
    (hA : Summable (scalarWeightedTerm r A)) (t : ℕ) :
    scalarWeightedMass r (PowerSeries.X ^ t * A) = r ^ t * scalarWeightedMass r A := by
  induction t with
  | zero => simp only [pow_zero, one_mul]
  | succ t ih =>
      have he : PowerSeries.X ^ (t + 1) * A =
          PowerSeries.X * (PowerSeries.X ^ t * A) := by
        rw [pow_succ]
        ac_rfl
      rw [he, scalarWeightedMass_X_mul r _
        (summable_scalarWeightedTerm_X_pow_mul r A hA t), ih, pow_succ]
      ring

private theorem shiftedFussPower_criticalMass {K : ℕ} (hK : 0 < K) (t ν : ℕ) :
    scalarWeightedMass (rho K)
      (PowerSeries.X ^ t * fussCatalanSeriesOver ℝ K ^ ν) = rho K ^ t * tau K ^ ν := by
  rw [scalarWeightedMass_X_pow_mul _ _ (summable_scalarWeightedTerm_fuss_pow hK ν),
    scalarWeightedMass_fuss_pow hK]

private theorem summable_shiftedFussPower_weightedTerm {K : ℕ}
    (hK : 0 < K) (t ν : ℕ) :
    Summable (scalarWeightedTerm (rho K)
      (PowerSeries.X ^ t * fussCatalanSeriesOver ℝ K ^ ν)) :=
  summable_scalarWeightedTerm_X_pow_mul _ _ (summable_scalarWeightedTerm_fuss_pow hK ν) t

private theorem shiftedFussPower_weightedCoefficient_exact {K : ℕ}
    (hK : 0 < K) (t ν m : ℕ) :
    scalarWeightedTerm (rho K)
      (PowerSeries.X ^ t * fussCatalanSeriesOver ℝ K ^ ν) (m + t) =
        (rho K ^ t * tau K ^ ν) * normalizedFussPowerCoefficient K ν m := by
  have hτ : tau K ^ ν ≠ 0 := pow_ne_zero _ (tau_pos hK).ne'
  simp only [scalarWeightedTerm, PowerSeries.coeff_X_pow_mul,
    normalizedFussPowerCoefficient, pow_add]
  field_simp [hτ]

private theorem sideWeight_finite_shift (m t : ℕ) :
    sideWeight m ≤ (4 : ℝ) ^ t * sideWeight (m + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hs : sideWeight (m + t) ≤ 4 * sideWeight (m + t + 1) :=
        sideWeight_le_four_mul (by omega)
      calc
        _ ≤ (4 : ℝ) ^ t * sideWeight (m + t) := ih
        _ ≤ (4 : ℝ) ^ t * (4 * sideWeight (m + t + 1)) :=
          mul_le_mul_of_nonneg_left hs (pow_nonneg (by norm_num) _)
        _ = (4 : ℝ) ^ (t + 1) * sideWeight (m + (t + 1)) := by
          rw [pow_succ, Nat.add_assoc]
          ring

/-- Arbitrary finite shifts are paid only in the uniform constant. -/
private theorem shiftedFussPower_weightedCoefficient_bound_general (c0 : ℝ) (s0 : ℕ)
    {K t ν : ℕ} (hK : 0 < K) (ht : t ≤ s0)
    (hν : (ν : ℝ) ≤ c0 * ((K : ℝ) + 1)) (m : ℕ) :
    scalarWeightedTerm (rho K)
      (PowerSeries.X ^ t * fussCatalanSeriesOver ℝ K ^ ν) m ≤
        ((4 : ℝ) ^ s0 * fussPowerBoundConstant c0) *
          (rho K ^ t * tau K ^ ν) * sideWeight m := by
  have hmass : 0 ≤ rho K ^ t * tau K ^ ν :=
    mul_nonneg (pow_nonneg (rho_pos hK).le _) (pow_nonneg (tau_pos hK).le _)
  by_cases htm : t ≤ m
  · have hw : sideWeight (m - t) ≤ (4 : ℝ) ^ s0 * sideWeight m := by
      calc
        _ ≤ (4 : ℝ) ^ t * sideWeight ((m - t) + t) := sideWeight_finite_shift _ _
        _ ≤ (4 : ℝ) ^ s0 * sideWeight ((m - t) + t) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht)
            (sideWeight_nonneg _)
        _ = _ := by rw [Nat.sub_add_cancel htm]
    calc
      _ = (rho K ^ t * tau K ^ ν) * normalizedFussPowerCoefficient K ν (m - t) := by
        simpa only [Nat.sub_add_cancel htm] using
          shiftedFussPower_weightedCoefficient_exact hK t ν (m - t)
      _ ≤ (rho K ^ t * tau K ^ ν) *
          (fussPowerBoundConstant c0 * sideWeight (m - t)) :=
        mul_le_mul_of_nonneg_left (normalizedFussPowerCoefficient_bound c0 hK hν) hmass
      _ ≤ (rho K ^ t * tau K ^ ν) *
          (fussPowerBoundConstant c0 * ((4 : ℝ) ^ s0 * sideWeight m)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hw (fussPowerBoundConstant_pos c0).le) hmass
      _ = _ := by ring
  · have hz : PowerSeries.coeff m
        (PowerSeries.X ^ t * fussCatalanSeriesOver ℝ K ^ ν) = 0 := by
      rw [PowerSeries.coeff_X_pow_mul', if_neg htm]
    rw [scalarWeightedTerm, hz, zero_mul]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by positivity) (fussPowerBoundConstant_pos c0).le) hmass)
      (sideWeight_nonneg m)

private theorem shiftedFussPower_coefficient_nonneg (K t ν m : ℕ) :
    0 ≤ PowerSeries.coeff m
      (PowerSeries.X ^ t * fussCatalanSeriesOver ℝ K ^ ν) := by
  rw [PowerSeries.coeff_X_pow_mul']
  split
  · rw [coeff_fussCatalanSeriesOver_pow]
    exact Nat.cast_nonneg _
  · exact le_rfl

private theorem shiftedFussPower_weightedCoefficient_nonneg {K : ℕ}
    (hK : 0 < K) (t ν m : ℕ) :
    0 ≤ scalarWeightedTerm (rho K)
      (PowerSeries.X ^ t * fussCatalanSeriesOver ℝ K ^ ν) m :=
  mul_nonneg (shiftedFussPower_coefficient_nonneg K t ν m)
    (pow_nonneg (rho_pos hK).le _)

/-- Finite coefficients and exponents of an actual formal multiplier.
No bound on the size of the finite index type or on its weights is imposed. -/
structure FiniteFussMultiplier (K : ℕ) (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  alpha : ι → ℕ
  beta : ι → ℕ
  mu : ι → ℕ
  nu : ι → ℕ
  weight_nonneg : ∀ i, 0 ≤ weight i

namespace FiniteFussMultiplier

variable {K : ℕ} {ι : Type*} [Fintype ι] (d : FiniteFussMultiplier K ι)

def termSeries (i : ι) : BivariateSeries ℝ :=
  d.weight i •
    (bivariateUMap (PowerSeries.X ^ d.alpha i * fussCatalanSeriesOver ℝ K ^ d.mu i) *
      bivariateVMap (PowerSeries.X ^ d.beta i * fussCatalanSeriesOver ℝ K ^ d.nu i))

def series : BivariateSeries ℝ := ∑ i, d.termSeries i

def termCriticalMass (i : ι) : ℝ :=
  d.weight i * rho K ^ (d.alpha i + d.beta i) * tau K ^ (d.mu i + d.nu i)

/-- Exact finite evaluation at the positive critical parameters. -/
def criticalMass : ℝ := ∑ i, d.termCriticalMass i

/-- The two uniform bounds needed for coefficient control. -/
def Bounded (c0 : ℝ) (s0 : ℕ) : Prop :=
  ∀ i, d.alpha i ≤ s0 ∧ d.beta i ≤ s0 ∧
    (d.mu i : ℝ) ≤ c0 * ((K : ℝ) + 1) ∧
    (d.nu i : ℝ) ≤ c0 * ((K : ℝ) + 1)

def weightedCoefficient (p : ℕ × ℕ) : ℝ :=
  bivariateWeightedTerm (rho K) d.series p

def normalizedCoefficient (p : ℕ × ℕ) : ℝ :=
  d.weightedCoefficient p / d.criticalMass

theorem termSeries_eq_monomial (i : ι) :
    d.termSeries i = d.weight i •
      (bivariateU ^ d.alpha i * bivariateV ^ d.beta i *
        bivariateFussLeft K ^ d.mu i * bivariateFussRight K ^ d.nu i) := by
  simp only [termSeries, map_mul, map_pow, bivariateUMap_X, bivariateVMap_X,
    bivariateFussLeft, bivariateFussRight]
  congr 1
  ring

theorem series_eq_monomials :
    d.series = ∑ i, d.weight i •
      (bivariateU ^ d.alpha i * bivariateV ^ d.beta i *
        bivariateFussLeft K ^ d.mu i * bivariateFussRight K ^ d.nu i) := by
  unfold series
  exact Finset.sum_congr rfl (fun i _ => d.termSeries_eq_monomial i)

private theorem term_weightedCoefficient (i : ι) (p : ℕ × ℕ) :
    bivariateWeightedTerm (rho K) (d.termSeries i) p =
      d.weight i *
        scalarWeightedTerm (rho K)
          (PowerSeries.X ^ d.alpha i * fussCatalanSeriesOver ℝ K ^ d.mu i) p.1 *
        scalarWeightedTerm (rho K)
          (PowerSeries.X ^ d.beta i * fussCatalanSeriesOver ℝ K ^ d.nu i) p.2 := by
  unfold termSeries
  simp only [bivariateWeightedTerm, bivariateCoeff, PowerSeries.coeff_smul, smul_eq_mul]
  change (d.weight i * bivariateCoeff p.1 p.2
    (bivariateUMap _ * bivariateVMap _)) * rho K ^ (p.1 + p.2) = _
  rw [bivariateCoeff_uMap_mul_vMap]
  simp only [scalarWeightedTerm, pow_add]
  ring

private theorem coefficient_eq_sum (p : ℕ × ℕ) :
    bivariateWeightedTerm (rho K) d.series p =
      ∑ i, bivariateWeightedTerm (rho K) (d.termSeries i) p := by
  classical
  exact bivariateWeightedTerm_finset_sum _ Finset.univ d.termSeries p

private theorem term_coefficient_nonneg (hK : 0 < K) (i : ι) (p : ℕ × ℕ) :
    0 ≤ bivariateWeightedTerm (rho K) (d.termSeries i) p := by
  rw [d.term_weightedCoefficient]
  exact mul_nonneg
    (mul_nonneg (d.weight_nonneg i) (shiftedFussPower_weightedCoefficient_nonneg hK _ _ _))
    (shiftedFussPower_weightedCoefficient_nonneg hK _ _ _)

theorem coefficient_nonneg (hK : 0 < K) (p : ℕ × ℕ) :
    0 ≤ bivariateWeightedTerm (rho K) d.series p := by
  rw [d.coefficient_eq_sum]
  exact Finset.sum_nonneg (fun i _ => d.term_coefficient_nonneg hK i p)

theorem raw_coefficient_nonneg (hK : 0 < K) (p q : ℕ) :
    0 ≤ bivariateCoeff p q d.series := by
  have h := d.coefficient_nonneg hK (p, q)
  exact (mul_nonneg_iff_of_pos_right (pow_pos (rho_pos hK) (p + q))).mp h

private theorem term_summable (hK : 0 < K) (i : ι) :
    Summable (bivariateWeightedTerm (rho K) (d.termSeries i)) := by
  have hs := summable_bivariateWeightedTerm_uMap_mul_vMap (rho K)
    (PowerSeries.X ^ d.alpha i * fussCatalanSeriesOver ℝ K ^ d.mu i)
    (PowerSeries.X ^ d.beta i * fussCatalanSeriesOver ℝ K ^ d.nu i)
    (summable_shiftedFussPower_weightedTerm hK _ _)
    (summable_shiftedFussPower_weightedTerm hK _ _)
  apply (hs.mul_left (d.weight i)).congr
  intro p
  rw [d.term_weightedCoefficient, bivariateWeightedTerm_uMap_mul_vMap]
  ring

theorem summable (hK : 0 < K) :
    Summable (bivariateWeightedTerm (rho K) d.series) := by
  classical
  exact summable_bivariateWeightedTerm_finset_sum _ Finset.univ d.termSeries
    (fun i _ => d.term_summable hK i)

private theorem term_total_mass (hK : 0 < K) (i : ι) :
    bivariateWeightedMass (rho K) (d.termSeries i) = d.termCriticalMass i := by
  have hs := summable_bivariateWeightedTerm_uMap_mul_vMap (rho K)
    (PowerSeries.X ^ d.alpha i * fussCatalanSeriesOver ℝ K ^ d.mu i)
    (PowerSeries.X ^ d.beta i * fussCatalanSeriesOver ℝ K ^ d.nu i)
    (summable_shiftedFussPower_weightedTerm hK _ _)
    (summable_shiftedFussPower_weightedTerm hK _ _)
  have he : bivariateWeightedTerm (rho K) (d.termSeries i) = fun p =>
      d.weight i * bivariateWeightedTerm (rho K)
        (bivariateUMap (PowerSeries.X ^ d.alpha i * fussCatalanSeriesOver ℝ K ^ d.mu i) *
          bivariateVMap (PowerSeries.X ^ d.beta i * fussCatalanSeriesOver ℝ K ^ d.nu i)) p := by
    funext p
    rw [d.term_weightedCoefficient, bivariateWeightedTerm_uMap_mul_vMap]
    ring
  unfold bivariateWeightedMass
  rw [he, hs.tsum_mul_left]
  change d.weight i * bivariateWeightedMass (rho K) _ = _
  rw [bivariateWeightedMass_uMap_mul_vMap _ _ _
    (summable_shiftedFussPower_weightedTerm hK _ _)
    (summable_shiftedFussPower_weightedTerm hK _ _),
    shiftedFussPower_criticalMass hK,
    shiftedFussPower_criticalMass hK]
  unfold termCriticalMass
  simp only [pow_add]
  ring

/-- The critical polynomial is the convergent coefficient sum of the actual series. -/
theorem total_mass (hK : 0 < K) :
    bivariateWeightedMass (rho K) d.series = d.criticalMass := by
  classical
  rw [series, bivariateWeightedMass_finset_sum _ _ _ (fun i _ => d.term_summable hK i)]
  exact Finset.sum_congr rfl (fun i _ => d.term_total_mass hK i)

private theorem termCriticalMass_nonneg (hK : 0 < K) (i : ι) :
    0 ≤ d.termCriticalMass i :=
  mul_nonneg (mul_nonneg (d.weight_nonneg i) (pow_nonneg (rho_pos hK).le _))
    (pow_nonneg (tau_pos hK).le _)

theorem criticalMass_nonneg (hK : 0 < K) : 0 ≤ d.criticalMass :=
  Finset.sum_nonneg (fun i _ => d.termCriticalMass_nonneg hK i)

theorem criticalMass_pos_of_weight_pos (hK : 0 < K)
    (hpos : ∃ i, 0 < d.weight i) : 0 < d.criticalMass := by
  obtain ⟨i, hi⟩ := hpos
  apply Finset.sum_pos' (fun j _ => d.termCriticalMass_nonneg hK j)
  refine ⟨i, Finset.mem_univ _, ?_⟩
  exact mul_pos (mul_pos hi (pow_pos (rho_pos hK) _)) (pow_pos (tau_pos hK) _)

private theorem exists_weight_pos_of_series_ne_zero (hne : d.series ≠ 0) :
    ∃ i, 0 < d.weight i := by
  by_contra h
  push Not at h
  apply hne
  unfold series
  apply Finset.sum_eq_zero
  intro i hi
  have hw : d.weight i = 0 := le_antisymm (h i) (d.weight_nonneg i)
  simp [termSeries, hw]

theorem criticalMass_pos_of_series_ne_zero (hK : 0 < K) (hne : d.series ≠ 0) :
    0 < d.criticalMass :=
  d.criticalMass_pos_of_weight_pos hK (d.exists_weight_pos_of_series_ne_zero hne)

theorem criticalMass_pos_iff_series_ne_zero (hK : 0 < K) :
    0 < d.criticalMass ↔ d.series ≠ 0 := by
  constructor
  · intro hmass hzero
    have hz : d.criticalMass = 0 := by
      rw [← d.total_mass hK, hzero]
      simp [bivariateWeightedMass, bivariateWeightedTerm, bivariateCoeff]
    exact hmass.ne' hz
  · exact d.criticalMass_pos_of_series_ne_zero hK

private theorem term_coefficient_bound {c0 : ℝ} {s0 : ℕ} (hK : 0 < K)
    (hbounded : d.Bounded c0 s0) (i : ι) (p : ℕ × ℕ) :
    bivariateWeightedTerm (rho K) (d.termSeries i) p ≤
      finiteFussMultiplierConstant c0 s0 * d.termCriticalMass i *
        sideWeight p.1 * sideWeight p.2 := by
  rcases hbounded i with ⟨hα, hβ, hμ, hν⟩
  have hl := shiftedFussPower_weightedCoefficient_bound_general c0 s0 hK hα hμ p.1
  have hr := shiftedFussPower_weightedCoefficient_bound_general c0 s0 hK hβ hν p.2
  have hleft : 0 ≤ ((4 : ℝ) ^ s0 * fussPowerBoundConstant c0) *
      (rho K ^ d.alpha i * tau K ^ d.mu i) * sideWeight p.1 := by
    exact mul_nonneg (mul_nonneg
      (mul_nonneg (by positivity) (fussPowerBoundConstant_pos c0).le)
      (mul_nonneg (pow_nonneg (rho_pos hK).le _) (pow_nonneg (tau_pos hK).le _)))
      (sideWeight_nonneg _)
  rw [d.term_weightedCoefficient, mul_assoc]
  calc
    _ ≤ d.weight i *
        ((((4 : ℝ) ^ s0 * fussPowerBoundConstant c0) *
            (rho K ^ d.alpha i * tau K ^ d.mu i) * sideWeight p.1) *
          (((4 : ℝ) ^ s0 * fussPowerBoundConstant c0) *
            (rho K ^ d.beta i * tau K ^ d.nu i) * sideWeight p.2)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hl hr (shiftedFussPower_weightedCoefficient_nonneg hK _ _ _) hleft)
        (d.weight_nonneg i)
    _ = _ := by simp only [finiteFussMultiplierConstant, termCriticalMass, pow_add]; ring

/-- Uniform product envelope; neither the number of terms nor their weights
enter the constant. -/
theorem coefficient_bound {c0 : ℝ} {s0 : ℕ} (hK : 0 < K)
    (hbounded : d.Bounded c0 s0) (p : ℕ × ℕ) :
    bivariateWeightedTerm (rho K) d.series p ≤
      finiteFussMultiplierConstant c0 s0 * d.criticalMass * sideWeight p.1 * sideWeight p.2 := by
  rw [d.coefficient_eq_sum]
  calc
    _ ≤ ∑ i, finiteFussMultiplierConstant c0 s0 * d.termCriticalMass i *
        sideWeight p.1 * sideWeight p.2 :=
      Finset.sum_le_sum (fun i _ => d.term_coefficient_bound hK hbounded i p)
    _ = _ := by simp only [criticalMass, Finset.mul_sum, Finset.sum_mul]

theorem normalized_nonneg (hK : 0 < K) (p : ℕ × ℕ) :
    0 ≤ d.normalizedCoefficient p :=
  div_nonneg (d.coefficient_nonneg hK p) (d.criticalMass_nonneg hK)

theorem normalized_summable (hK : 0 < K) : Summable d.normalizedCoefficient :=
  (d.summable hK).div_const d.criticalMass

theorem normalized_total_mass (hK : 0 < K) (hmass : 0 < d.criticalMass) :
    ∑' p, d.normalizedCoefficient p = 1 := by
  simp only [normalizedCoefficient, weightedCoefficient, tsum_div_const]
  change bivariateWeightedMass (rho K) d.series / d.criticalMass = 1
  rw [d.total_mass hK, div_self hmass.ne']

theorem normalized_bound {c0 : ℝ} {s0 : ℕ} (hK : 0 < K)
    (hbounded : d.Bounded c0 s0) (hmass : 0 < d.criticalMass) (p : ℕ × ℕ) :
    d.normalizedCoefficient p ≤
      finiteFussMultiplierConstant c0 s0 * sideWeight p.1 * sideWeight p.2 := by
  apply (div_le_iff₀ hmass).mpr
  exact (d.coefficient_bound hK hbounded p).trans_eq (by ring)

theorem normalized_total_mass_of_series_ne_zero (hK : 0 < K) (hne : d.series ≠ 0) :
    ∑' p, d.normalizedCoefficient p = 1 :=
  d.normalized_total_mass hK (d.criticalMass_pos_of_series_ne_zero hK hne)

theorem normalized_bound_of_series_ne_zero {c0 : ℝ} {s0 : ℕ} (hK : 0 < K)
    (hbounded : d.Bounded c0 s0) (hne : d.series ≠ 0) (p : ℕ × ℕ) :
    d.normalizedCoefficient p ≤
      finiteFussMultiplierConstant c0 s0 * sideWeight p.1 * sideWeight p.2 :=
  d.normalized_bound hK hbounded (d.criticalMass_pos_of_series_ne_zero hK hne) p

end FiniteFussMultiplier

end

end GinibreProducts.Estimates
