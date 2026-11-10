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
  have := fussPowerBoundConstant_pos c0
  positivity

private theorem hasSum_shiftedFussPower {K : ℕ} (hK : 0 < K) (t ν : ℕ) :
    HasSum (scalarWeightedTerm (rho K) (PowerSeries.X ^ t * fussCatalanSeriesOver ℝ K ^ ν))
      (rho K ^ t * tau K ^ ν) := by
  have hzero : (∑ i ∈ Finset.range t, scalarWeightedTerm (rho K)
      (PowerSeries.X ^ t * fussCatalanSeriesOver ℝ K ^ ν) i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [scalarWeightedTerm, PowerSeries.coeff_X_pow_mul',
      if_neg (not_le_of_gt (Finset.mem_range.mp hi)), zero_mul]
  have h := (summable_scalarWeightedTerm_fuss_pow hK ν).hasSum
  change HasSum _ (scalarWeightedMass (rho K) (fussCatalanSeriesOver ℝ K ^ ν)) at h
  rw [scalarWeightedMass_fuss_pow hK] at h
  apply (hasSum_nat_add_iff' t).mp
  rw [hzero, sub_zero]
  refine (h.mul_left (rho K ^ t)).congr_fun fun n => ?_
  simp only [scalarWeightedTerm, PowerSeries.coeff_X_pow_mul, pow_add]
  ring

private theorem shiftedFussPower_weightedCoefficient_exact {K : ℕ}
    (hK : 0 < K) (t ν m : ℕ) :
    scalarWeightedTerm (rho K) (PowerSeries.X ^ t * fussCatalanSeriesOver ℝ K ^ ν) m =
      if t ≤ m then (rho K ^ t * tau K ^ ν) * normalizedFussPowerCoefficient K ν (m - t)
      else 0 := by
  by_cases ht : t ≤ m
  · have hρ : rho K ^ m = rho K ^ t * rho K ^ (m - t) := by
      rw [← pow_add, Nat.add_sub_of_le ht]
    simp only [scalarWeightedTerm, PowerSeries.coeff_X_pow_mul', if_pos ht,
      normalizedFussPowerCoefficient, hρ]
    field_simp [pow_ne_zero ν (tau_pos hK).ne']
  · simp only [scalarWeightedTerm, PowerSeries.coeff_X_pow_mul', if_neg ht, zero_mul]

private theorem sideWeight_finite_shift (m t : ℕ) :
    sideWeight m ≤ (4 : ℝ) ^ t * sideWeight (m + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
      calc
        _ ≤ (4 : ℝ) ^ t * sideWeight (m + t) := ih
        _ ≤ (4 : ℝ) ^ t * (4 * sideWeight (m + t + 1)) := by
          gcongr
          exact sideWeight_le_four_mul (by omega)
        _ = _ := by rw [pow_succ, Nat.add_assoc, mul_assoc]

/-- Arbitrary finite shifts are paid only in the uniform constant. -/
private theorem shiftedFussPower_weightedCoefficient_bound_general (c0 : ℝ) (s0 : ℕ)
    {K t ν : ℕ} (hK : 0 < K) (ht : t ≤ s0)
    (hν : (ν : ℝ) ≤ c0 * ((K : ℝ) + 1)) (m : ℕ) :
    scalarWeightedTerm (rho K)
      (PowerSeries.X ^ t * fussCatalanSeriesOver ℝ K ^ ν) m ≤
        ((4 : ℝ) ^ s0 * fussPowerBoundConstant c0) *
          (rho K ^ t * tau K ^ ν) * sideWeight m := by
  have hρ := rho_pos hK
  have hτ := tau_pos hK
  have hc := fussPowerBoundConstant_pos c0
  have hs := sideWeight_nonneg m
  rw [shiftedFussPower_weightedCoefficient_exact hK]
  split_ifs with htm
  · have hshift : sideWeight (m - t) ≤ (4 : ℝ) ^ s0 * sideWeight m := by
      refine (by simpa only [Nat.sub_add_cancel htm] using sideWeight_finite_shift (m - t) t :
        sideWeight (m - t) ≤ (4 : ℝ) ^ t * sideWeight m).trans ?_
      gcongr
      norm_num
    calc
      _ ≤ (rho K ^ t * tau K ^ ν) *
          (fussPowerBoundConstant c0 * ((4 : ℝ) ^ s0 * sideWeight m)) := by
        gcongr
        exact (normalizedFussPowerCoefficient_bound c0 hK hν).trans (by gcongr)
      _ = _ := by ring
  · positivity

private theorem shiftedFussPower_weightedCoefficient_nonneg {K : ℕ}
    (hK : 0 < K) (t ν m : ℕ) :
    0 ≤ scalarWeightedTerm (rho K) (PowerSeries.X ^ t * fussCatalanSeriesOver ℝ K ^ ν) m := by
  rw [shiftedFussPower_weightedCoefficient_exact hK]
  split_ifs
  · exact mul_nonneg (by positivity [rho_pos hK, tau_pos hK])
      (normalizedFussPowerCoefficient_nonneg hK ν _)
  · exact le_rfl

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

private theorem term_hasSum (hK : 0 < K) (i : ι) :
    HasSum (bivariateWeightedTerm (rho K) (d.termSeries i)) (d.termCriticalMass i) := by
  have hleft := hasSum_shiftedFussPower hK (d.alpha i) (d.mu i)
  have hright := hasSum_shiftedFussPower hK (d.beta i) (d.nu i)
  have h := (hleft.mul hright (hleft.summable.mul_of_nonneg hright.summable
    (shiftedFussPower_weightedCoefficient_nonneg hK _ _)
    (shiftedFussPower_weightedCoefficient_nonneg hK _ _))).mul_left (d.weight i)
  have hm : d.weight i * ((rho K ^ d.alpha i * tau K ^ d.mu i) *
      (rho K ^ d.beta i * tau K ^ d.nu i)) = d.termCriticalMass i := by
    simp only [termCriticalMass, pow_add]
    ring
  rw [hm] at h
  exact h.congr_fun fun p => by rw [d.term_weightedCoefficient, mul_assoc]

/-- The critical polynomial is the convergent coefficient sum of the actual series. -/
theorem total_mass (hK : 0 < K) :
    bivariateWeightedMass (rho K) d.series = d.criticalMass := by
  classical
  have h := hasSum_sum (s := Finset.univ) (fun i _ => d.term_hasSum hK i)
  exact (h.congr_fun (d.coefficient_eq_sum)).tsum_eq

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

private theorem term_coefficient_bound {c0 : ℝ} {s0 : ℕ} (hK : 0 < K)
    (hbounded : d.Bounded c0 s0) (i : ι) (p : ℕ × ℕ) :
    bivariateWeightedTerm (rho K) (d.termSeries i) p ≤
      finiteFussMultiplierConstant c0 s0 * d.termCriticalMass i *
        sideWeight p.1 * sideWeight p.2 := by
  rcases hbounded i with ⟨hα, hβ, hμ, hν⟩
  have hl := shiftedFussPower_weightedCoefficient_bound_general c0 s0 hK hα hμ p.1
  have hr := shiftedFussPower_weightedCoefficient_bound_general c0 s0 hK hβ hν p.2
  have hρ := rho_pos hK
  have hτ := tau_pos hK
  have hc := fussPowerBoundConstant_pos c0
  have hs := sideWeight_nonneg p.1
  rw [d.term_weightedCoefficient, mul_assoc]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul hl hr (shiftedFussPower_weightedCoefficient_nonneg hK _ _ _) (by positivity))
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

end FiniteFussMultiplier

end

end GinibreProducts.Estimates
