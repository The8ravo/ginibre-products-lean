import GinibreProducts.Series.ChainCriticalMass
import GinibreProducts.Estimates.FussBounds

/-!
# Uniform coefficient and tail bounds for finite chain factors

Finite separated expansions transfer the uniform normalized Fuss--Catalan
coefficient estimate to the genuine regular and multiplier series. Their
actual critical masses supply the amplitudes, and the product side kernel
gives a uniform quantitative tail outside square truncations.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts

noncomputable section


def chainSideCoefficientConstant : ℝ := (fussPowerBoundConstant 2) ^ 2

theorem chainSideCoefficientConstant_pos : 0 < chainSideCoefficientConstant :=
  pow_pos (fussPowerBoundConstant_pos 2) 2

@[simp] theorem separatedFussSummand_coeff_zero_left (K α β y : ℕ) :
    bivariateCoeff 0 y (separatedFussSummand K α β) = 0 := by
  simp only [separatedFussSummand, bivariateCoeff_uMap_mul_vMap,
    PowerSeries.coeff_zero_X_mul, zero_mul]

@[simp] theorem separatedFussSummand_coeff_zero_right (K α β x : ℕ) :
    bivariateCoeff x 0 (separatedFussSummand K α β) = 0 := by
  simp only [separatedFussSummand, bivariateCoeff_uMap_mul_vMap,
    PowerSeries.coeff_zero_X_mul, mul_zero]

theorem separatedFussSummand_weighted_coefficient_exact {K : ℕ}
    (hK : 0 < K) (α β x y : ℕ) :
    bivariateWeightedTerm (rho K) (separatedFussSummand K α β) (x + 1, y + 1) =
      (rho K) ^ 2 * (tau K) ^ (α + β) *
        normalizedFussPowerCoefficient K α x * normalizedFussPowerCoefficient K β y := by
  have hα : tau K ^ α ≠ 0 := pow_ne_zero α (tau_pos hK).ne'
  have hβ : tau K ^ β ≠ 0 := pow_ne_zero β (tau_pos hK).ne'
  simp only [bivariateWeightedTerm, separatedFussSummand,
    bivariateCoeff_uMap_mul_vMap, PowerSeries.coeff_succ_X_mul,
    normalizedFussPowerCoefficient, pow_add, pow_succ]
  field_simp [hα, hβ]

theorem separatedFussSummand_weighted_coefficient_nonneg {K : ℕ}
    (hK : 0 < K) (α β x y : ℕ) :
    0 ≤ bivariateWeightedTerm (rho K) (separatedFussSummand K α β) (x + 1, y + 1) := by
  rw [separatedFussSummand_weighted_coefficient_exact hK]
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg (sq_nonneg _) (pow_nonneg (tau_pos hK).le _))
      (normalizedFussPowerCoefficient_nonneg hK α x))
    (normalizedFussPowerCoefficient_nonneg hK β y)

/-- The exponent ratio is at most two for each separated finite chain factor. -/
theorem separatedFussSummand_weighted_coefficient_bound {K : ℕ}
    (hK : 0 < K) (α β x y : ℕ)
    (hα : α ≤ 2 * (K + 1)) (hβ : β ≤ 2 * (K + 1)) :
    bivariateWeightedTerm (rho K) (separatedFussSummand K α β) (x + 1, y + 1) ≤
      chainSideCoefficientConstant * ((rho K) ^ 2 * (tau K) ^ (α + β)) *
        sideWeight x * sideWeight y := by
  have hαR : (α : ℝ) ≤ 2 * ((K : ℝ) + 1) := by exact_mod_cast hα
  have hβR : (β : ℝ) ≤ 2 * ((K : ℝ) + 1) := by exact_mod_cast hβ
  have hAx := normalizedFussPowerCoefficient_bound 2 hK hαR (m := x)
  have hBy := normalizedFussPowerCoefficient_bound 2 hK hβR (m := y)
  have hprod : normalizedFussPowerCoefficient K α x * normalizedFussPowerCoefficient K β y ≤
      (fussPowerBoundConstant 2 * sideWeight x) * (fussPowerBoundConstant 2 * sideWeight y) :=
    mul_le_mul hAx hBy (normalizedFussPowerCoefficient_nonneg hK β y)
      (mul_nonneg (fussPowerBoundConstant_pos 2).le (sideWeight_nonneg x))
  have hamp : 0 ≤ (rho K) ^ 2 * (tau K) ^ (α + β) :=
    mul_nonneg (sq_nonneg _) (pow_nonneg (tau_pos hK).le _)
  rw [separatedFussSummand_weighted_coefficient_exact hK]
  calc
    _ = ((rho K) ^ 2 * (tau K) ^ (α + β)) *
        (normalizedFussPowerCoefficient K α x * normalizedFussPowerCoefficient K β y) := by ring
    _ ≤ ((rho K) ^ 2 * (tau K) ^ (α + β)) *
        ((fussPowerBoundConstant 2 * sideWeight x) * (fussPowerBoundConstant 2 * sideWeight y)) :=
      mul_le_mul_of_nonneg_left hprod hamp
    _ = _ := by unfold chainSideCoefficientConstant; ring

theorem separatedFussSummand_coefficient_le_mass {K : ℕ}
    (hK : 0 < K) (α β x y : ℕ)
    (hα : α ≤ 2 * (K + 1)) (hβ : β ≤ 2 * (K + 1)) :
    bivariateWeightedTerm (rho K) (separatedFussSummand K α β) (x + 1, y + 1) ≤
      chainSideCoefficientConstant *
        bivariateWeightedMass (rho K) (separatedFussSummand K α β) * sideWeight x * sideWeight y := by
  rw [bivariateWeightedMass_separatedFussSummand hK]
  exact separatedFussSummand_weighted_coefficient_bound hK α β x y hα hβ

/-- A common coefficient envelope is preserved under a finite sum, with the
actual summed critical mass as amplitude. -/
theorem coefficient_le_mass_finset_sum {ι : Type*} [DecidableEq ι]
    (r c : ℝ) (s : Finset ι) (A : ι → BivariateSeries ℝ) (x y : ℕ)
    (hs : ∀ i ∈ s, Summable (bivariateWeightedTerm r (A i)))
    (hbound : ∀ i ∈ s,
      bivariateWeightedTerm r (A i) (x + 1, y + 1) ≤
        c * bivariateWeightedMass r (A i) * sideWeight x * sideWeight y) :
    bivariateWeightedTerm r (∑ i ∈ s, A i) (x + 1, y + 1) ≤
      c * bivariateWeightedMass r (∑ i ∈ s, A i) * sideWeight x * sideWeight y := by
  rw [bivariateWeightedTerm_finset_sum, bivariateWeightedMass_finset_sum r s A hs]
  calc
    _ ≤ ∑ i ∈ s, c * bivariateWeightedMass r (A i) * sideWeight x * sideWeight y :=
      Finset.sum_le_sum hbound
    _ = _ := by simp only [Finset.mul_sum, Finset.sum_mul]

theorem bivariateFussRegular_coefficient_le_mass {K : ℕ}
    (hK : 0 < K) (a b : Fin K) (x y : ℕ) :
    bivariateWeightedTerm (rho K) (bivariateFussRegular K a b) (x + 1, y + 1) ≤
      chainSideCoefficientConstant *
        bivariateWeightedMass (rho K) (bivariateFussRegular K a b) * sideWeight x * sideWeight y := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [bivariateFussRegular_expansion]
  apply coefficient_le_mass_finset_sum
  · intro j hj
    exact summable_separatedFussSummand hK _ _
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    exact separatedFussSummand_coefficient_le_mass hK _ _ x y (by omega) (by omega)

theorem bivariateFussMultiplier_coefficient_le_mass {K : ℕ}
    (hK : 0 < K) (a b : Fin K) (x y : ℕ) :
    bivariateWeightedTerm (rho K) (bivariateFussMultiplier K a b) (x + 1, y + 1) ≤
      chainSideCoefficientConstant *
        bivariateWeightedMass (rho K) (bivariateFussMultiplier K a b) * sideWeight x * sideWeight y := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [bivariateFussMultiplier_expansion]
  apply coefficient_le_mass_finset_sum
  · intro i hi
    apply summable_bivariateWeightedTerm_finset_sum
    intro j hj
    exact summable_separatedFussSummand hK _ _
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    apply coefficient_le_mass_finset_sum
    · intro j hj
      exact summable_separatedFussSummand hK _ _
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      exact separatedFussSummand_coefficient_le_mass hK _ _ x y (by omega) (by omega)

theorem bivariateFussRegular_coefficient_bound {K : ℕ}
    (hK : 0 < K) (a b : Fin K) (x y : ℕ) :
    bivariateCoeff (x + 1) (y + 1) (bivariateFussRegular K a b) *
        rho K ^ ((x + 1) + (y + 1)) ≤
      chainSideCoefficientConstant * regularMassMatrix K a b * sideWeight x * sideWeight y := by
  simpa only [bivariateWeightedTerm, bivariateWeightedMass_bivariateFussRegular hK,
    regularMassMatrix] using bivariateFussRegular_coefficient_le_mass hK a b x y

theorem bivariateFussMultiplier_coefficient_bound {K : ℕ}
    (hK : 0 < K) (a b : Fin K) (x y : ℕ) :
    bivariateCoeff (x + 1) (y + 1) (bivariateFussMultiplier K a b) *
        rho K ^ ((x + 1) + (y + 1)) ≤
      chainSideCoefficientConstant * multiplierMassMatrix K a b * sideWeight x * sideWeight y := by
  simpa only [bivariateWeightedTerm, bivariateWeightedMass_bivariateFussMultiplier hK,
    multiplierMassMatrix, endpointMass] using bivariateFussMultiplier_coefficient_le_mass hK a b x y

theorem bivariateCoeff_finset_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (A : ι → BivariateSeries ℝ) (x y : ℕ) :
    bivariateCoeff x y (∑ i ∈ s, A i) = ∑ i ∈ s, bivariateCoeff x y (A i) := by
  simp only [bivariateCoeff, map_sum]

@[simp] theorem bivariateFussRegular_coeff_zero_left (K : ℕ) (a b : Fin K) (y : ℕ) :
    bivariateCoeff 0 y (bivariateFussRegular (R := ℝ) K a b) = 0 := by
  rw [bivariateFussRegular_expansion, bivariateCoeff_finset_sum]
  simp only [separatedFussSummand_coeff_zero_left, Finset.sum_const_zero]

@[simp] theorem bivariateFussRegular_coeff_zero_right (K : ℕ) (a b : Fin K) (x : ℕ) :
    bivariateCoeff x 0 (bivariateFussRegular (R := ℝ) K a b) = 0 := by
  rw [bivariateFussRegular_expansion, bivariateCoeff_finset_sum]
  simp only [separatedFussSummand_coeff_zero_right, Finset.sum_const_zero]

@[simp] theorem bivariateFussMultiplier_coeff_zero_left (K : ℕ) (a b : Fin K) (y : ℕ) :
    bivariateCoeff 0 y (bivariateFussMultiplier (R := ℝ) K a b) = 0 := by
  rw [bivariateFussMultiplier_expansion, bivariateCoeff_finset_sum]
  simp_rw [bivariateCoeff_finset_sum, separatedFussSummand_coeff_zero_left]
  simp only [Finset.sum_const_zero]

@[simp] theorem bivariateFussMultiplier_coeff_zero_right (K : ℕ) (a b : Fin K) (x : ℕ) :
    bivariateCoeff x 0 (bivariateFussMultiplier (R := ℝ) K a b) = 0 := by
  rw [bivariateFussMultiplier_expansion, bivariateCoeff_finset_sum]
  simp_rw [bivariateCoeff_finset_sum, separatedFussSummand_coeff_zero_right]
  simp only [Finset.sum_const_zero]



/-- Removing the two compulsory root shifts costs one absolute factor. -/
theorem shiftedSideProduct_bound (A : ℕ × ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hx0 : ∀ y, A (0, y) = 0) (hy0 : ∀ x, A (x, 0) = 0)
    (hshift : ∀ x y, A (x + 1, y + 1) ≤ c * (sideWeight x * sideWeight y)) :
    ∀ p, A p ≤ 16 * c * (sideWeight p.1 * sideWeight p.2) := by
  rintro ⟨x, y⟩
  cases x with
  | zero =>
      rw [hx0]
      exact mul_nonneg (mul_nonneg (by norm_num) hc)
        (mul_nonneg (sideWeight_nonneg 0) (sideWeight_nonneg y))
  | succ x =>
      cases y with
      | zero =>
          rw [hy0]
          exact mul_nonneg (mul_nonneg (by norm_num) hc)
            (mul_nonneg (sideWeight_nonneg (x + 1)) (sideWeight_nonneg 0))
      | succ y =>
          have hx : sideWeight x ≤ 4 * sideWeight (x + 1) :=
            sideWeight_le_four_mul (by omega)
          have hy : sideWeight y ≤ 4 * sideWeight (y + 1) :=
            sideWeight_le_four_mul (by omega)
          calc
            _ ≤ c * (sideWeight x * sideWeight y) := hshift x y
            _ ≤ c * ((4 * sideWeight (x + 1)) * (4 * sideWeight (y + 1))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hx hy (sideWeight_nonneg y)
                  (mul_nonneg (by norm_num) (sideWeight_nonneg (x + 1)))) hc
            _ = _ := by ring

/-- A nonnegative two-side array dominated by the summable product kernel has
a uniform tail outside a square. -/
theorem sideProductCoefficientTail_bound (A : ℕ × ℕ → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hA : ∀ p, 0 ≤ A p)
    (hbound : ∀ p, A p ≤ c * (sideWeight p.1 * sideWeight p.2)) (M : ℕ) :
    (∑' p : ℕ × ℕ, if M < p.1 ∨ M < p.2 then A p else 0) ≤
      12 * c * ((M : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
  let w := sideWeight
  let t : ℕ → ℝ := fun n => if M < n then w n else 0
  let r : ℝ := ((M : ℝ) + 1) ^ (-(1 : ℝ) / 2)
  have hw0 (n : ℕ) : 0 ≤ w n := sideWeight_nonneg n
  have ht0 (n : ℕ) : 0 ≤ t n := by
    dsimp [t]
    split <;> simp only [hw0, le_refl]
  have htle (n : ℕ) : t n ≤ w n := by
    dsimp [t]
    split <;> simp only [le_refl, hw0]
  have ht : Summable t :=
    Summable.of_nonneg_of_le ht0 htle summable_sideWeight
  have hprod : Summable (fun p : ℕ × ℕ => w p.1 * w p.2) :=
    summable_sideWeight.mul_of_nonneg summable_sideWeight hw0 hw0
  have hAs : Summable A := Summable.of_nonneg_of_le hA hbound (hprod.mul_left c)
  have hAtail : Summable
      (fun p : ℕ × ℕ => if M < p.1 ∨ M < p.2 then A p else 0) := by
    apply Summable.of_nonneg_of_le _ _ hAs
    · intro p
      split <;> simp only [hA, le_refl]
    · intro p
      split <;> simp only [le_refl, hA]
  have hfirst : Summable (fun p : ℕ × ℕ => t p.1 * w p.2) :=
    ht.mul_of_nonneg summable_sideWeight ht0 hw0
  have hsecond : Summable (fun p : ℕ × ℕ => w p.1 * t p.2) :=
    summable_sideWeight.mul_of_nonneg ht hw0 ht0
  have hmajor (p : ℕ × ℕ) :
      (if M < p.1 ∨ M < p.2 then A p else 0) ≤
        c * (t p.1 * w p.2 + w p.1 * t p.2) := by
    by_cases hx : M < p.1 <;> by_cases hy : M < p.2
    · simp only [hx, hy, or_self, if_true, t]
      exact (hbound p).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg (hw0 p.1) (hw0 p.2))) hc)
    · simpa only [hx, hy, true_or, if_true, if_false, t, mul_zero, add_zero]
        using hbound p
    · simpa only [hx, hy, or_true, if_true, if_false, t, zero_mul, zero_add]
        using hbound p
    · simp only [hx, hy, or_self, if_false, t, zero_mul, mul_zero, add_zero, le_refl]
  have hfirstMass : (∑' p : ℕ × ℕ, t p.1 * w p.2) =
      (∑' n, t n) * (∑' n, w n) :=
    (ht.tsum_mul_tsum summable_sideWeight hfirst).symm
  have hsecondMass : (∑' p : ℕ × ℕ, w p.1 * t p.2) =
      (∑' n, w n) * (∑' n, t n) :=
    (summable_sideWeight.tsum_mul_tsum ht hsecond).symm
  have htmass : (∑' n, t n) ≤ 2 * r := sideWeight_tail_le M
  have hwmass : (∑' n, w n) ≤ 3 := sideWeight_tsum_le_three
  have htMass0 : 0 ≤ ∑' n, t n := tsum_nonneg ht0
  have hwMass0 : 0 ≤ ∑' n, w n := tsum_nonneg hw0
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by positivity) _
  calc
    _ ≤ ∑' p : ℕ × ℕ, c * (t p.1 * w p.2 + w p.1 * t p.2) :=
      hAtail.tsum_le_tsum hmajor ((hfirst.add hsecond).mul_left c)
    _ = c * ((∑' p : ℕ × ℕ, t p.1 * w p.2) +
        ∑' p : ℕ × ℕ, w p.1 * t p.2) := by
      rw [(hfirst.add hsecond).tsum_mul_left, hfirst.tsum_add hsecond]
    _ = c * ((∑' n, t n) * (∑' n, w n) +
        (∑' n, w n) * (∑' n, t n)) := by rw [hfirstMass, hsecondMass]
    _ ≤ c * ((2 * r) * 3 + 3 * (2 * r)) := by
      apply mul_le_mul_of_nonneg_left _ hc
      exact add_le_add
        (mul_le_mul htmass hwmass hwMass0 (mul_nonneg (by norm_num) hr0))
        (mul_le_mul hwmass htmass htMass0 (by norm_num))
    _ = _ := by ring


/-- One absolute constant covers the coefficients in their original indices. -/
def chainCoefficientEnvelopeConstant : ℝ := 16 * chainSideCoefficientConstant

theorem chainCoefficientEnvelopeConstant_pos : 0 < chainCoefficientEnvelopeConstant :=
  mul_pos (by norm_num) chainSideCoefficientConstant_pos

theorem bivariateFussRegular_coefficient_bound_all {K : ℕ} (hK : 0 < K)
    (a b : Fin K) (p : ℕ × ℕ) :
    bivariateWeightedTerm (rho K) (bivariateFussRegular K a b) p ≤
      chainCoefficientEnvelopeConstant * regularMassMatrix K a b *
        (sideWeight p.1 * sideWeight p.2) := by
  have hc : 0 ≤ chainSideCoefficientConstant * regularMassMatrix K a b :=
    mul_nonneg chainSideCoefficientConstant_pos.le (regularMassMatrix_bounds hK a b).1
  have hs := shiftedSideProduct_bound
    (bivariateWeightedTerm (rho K) (bivariateFussRegular K a b))
    (chainSideCoefficientConstant * regularMassMatrix K a b) hc
    (fun y => by simp only [bivariateWeightedTerm,
      bivariateFussRegular_coeff_zero_left, zero_mul])
    (fun x => by simp only [bivariateWeightedTerm,
      bivariateFussRegular_coeff_zero_right, zero_mul])
    (fun x y => by simpa only [bivariateWeightedTerm, mul_assoc] using
      bivariateFussRegular_coefficient_bound hK a b x y) p
  simpa only [chainCoefficientEnvelopeConstant, mul_assoc] using hs

theorem bivariateFussMultiplier_coefficient_bound_all {K : ℕ} (hK : 0 < K)
    (a b : Fin K) (p : ℕ × ℕ) :
    bivariateWeightedTerm (rho K) (bivariateFussMultiplier K a b) p ≤
      chainCoefficientEnvelopeConstant * multiplierMassMatrix K a b *
        (sideWeight p.1 * sideWeight p.2) := by
  have hc : 0 ≤ chainSideCoefficientConstant * multiplierMassMatrix K a b :=
    mul_nonneg chainSideCoefficientConstant_pos.le (multiplierMassMatrix_bounds hK a b).1
  have hs := shiftedSideProduct_bound
    (bivariateWeightedTerm (rho K) (bivariateFussMultiplier K a b))
    (chainSideCoefficientConstant * multiplierMassMatrix K a b) hc
    (fun y => by simp only [bivariateWeightedTerm,
      bivariateFussMultiplier_coeff_zero_left, zero_mul])
    (fun x => by simp only [bivariateWeightedTerm,
      bivariateFussMultiplier_coeff_zero_right, zero_mul])
    (fun x y => by simpa only [bivariateWeightedTerm, mul_assoc] using
      bivariateFussMultiplier_coefficient_bound hK a b x y) p
  simpa only [chainCoefficientEnvelopeConstant, mul_assoc] using hs

theorem bivariateFussRegular_uniform_coefficient_bound {K : ℕ} (hK : 0 < K)
    (a b : Fin K) (p : ℕ × ℕ) :
    bivariateWeightedTerm (rho K) (bivariateFussRegular K a b) p ≤
      (chainCoefficientEnvelopeConstant / ((K : ℝ) + 1)) *
        (sideWeight p.1 * sideWeight p.2) := by
  apply (bivariateFussRegular_coefficient_bound_all hK a b p).trans
  have hm := (regularMassMatrix_bounds hK a b).2
  have hscale := mul_le_mul_of_nonneg_left hm chainCoefficientEnvelopeConstant_pos.le
  simpa only [div_eq_mul_inv, one_mul] using
    mul_le_mul_of_nonneg_right hscale
      (mul_nonneg (sideWeight_nonneg p.1) (sideWeight_nonneg p.2))

theorem bivariateFussRegular_uniform_tail_bound {K : ℕ} (hK : 0 < K)
    (a b : Fin K) (M : ℕ) :
    (∑' p : ℕ × ℕ, if M < p.1 ∨ M < p.2 then
      bivariateWeightedTerm (rho K) (bivariateFussRegular K a b) p else 0) ≤
      (12 * chainCoefficientEnvelopeConstant) * regularMassMatrix K a b *
        ((M : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
  have hc : 0 ≤ chainCoefficientEnvelopeConstant * regularMassMatrix K a b :=
    mul_nonneg chainCoefficientEnvelopeConstant_pos.le (regularMassMatrix_bounds hK a b).1
  have hA (p : ℕ × ℕ) : 0 ≤
      bivariateWeightedTerm (rho K) (bivariateFussRegular K a b) p :=
    mul_nonneg (bivariateFussRegular_nonnegative K a b p.1 p.2)
      (pow_nonneg (rho_pos hK).le _)
  simpa only [mul_assoc] using sideProductCoefficientTail_bound _ _ hc hA
    (bivariateFussRegular_coefficient_bound_all hK a b) M

theorem bivariateFussMultiplier_uniform_tail_bound {K : ℕ} (hK : 0 < K)
    (a b : Fin K) (M : ℕ) :
    (∑' p : ℕ × ℕ, if M < p.1 ∨ M < p.2 then
      bivariateWeightedTerm (rho K) (bivariateFussMultiplier K a b) p else 0) ≤
      (12 * chainCoefficientEnvelopeConstant) * multiplierMassMatrix K a b *
        ((M : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
  have hc : 0 ≤ chainCoefficientEnvelopeConstant * multiplierMassMatrix K a b :=
    mul_nonneg chainCoefficientEnvelopeConstant_pos.le (multiplierMassMatrix_bounds hK a b).1
  have hA (p : ℕ × ℕ) : 0 ≤
      bivariateWeightedTerm (rho K) (bivariateFussMultiplier K a b) p :=
    mul_nonneg (bivariateFussMultiplier_nonnegative K a b p.1 p.2)
      (pow_nonneg (rho_pos hK).le _)
  simpa only [mul_assoc] using sideProductCoefficientTail_bound _ _ hc hA
    (bivariateFussMultiplier_coefficient_bound_all hK a b) M

end

end GinibreProducts

