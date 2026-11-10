import GinibreProducts.Estimates.EndpointKernelBounds
import GinibreProducts.Decorations.CriticalTreeBounds

/-! The regular endpoint kernels are bounded finite Fuss multipliers. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Estimates

noncomputable section

open FiniteFussMultiplier

private abbrev DTerms {K : ℕ} (i j : Fin K) :=
  Unit × Fin (min i.val j.val + 1)

private def regularDD {K : ℕ} (i j : Fin K) : FiniteFussMultiplier K (DTerms i j) :=
  (monomial K 0 0 (max i.val j.val + 1) 0).mul
    (thetaMultiplier K (min i.val j.val + 1))

private theorem regularDD_series {K : ℕ} (i j : Fin K) :
    (regularDD i j).series = edgeRegular K (i, false) (j, false) := by
  change _ = bivariateFussLeft K ^ (max i.val j.val + 1) *
    thetaLower (min i.val j.val + 1) (bivariateFussLeft K) (bivariateFussRight K)
  simp only [regularDD, series_mul, series_monomial, thetaMultiplier_series,
    pow_zero, one_mul, mul_one]

private theorem regularDD_bounded {K : ℕ} (i j : Fin K) :
    (regularDD i j).Bounded 2 0 := by
  unfold regularDD
  have hmax : max i.val j.val + 1 ≤ K + 1 := by
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hmin : min i.val j.val + 1 ≤ K + 1 := by
    have hi := i.isLt
    omega
  have hx : (monomial K 0 0 (max i.val j.val + 1) 0).Bounded 1 0 :=
    bounded_monomial le_rfl le_rfl
      (by rw [one_mul]; exact_mod_cast hmax)
      (by rw [one_mul, Nat.cast_zero]; positivity)
  convert bounded_mul _ _ hx (thetaMultiplier_bounded K _ hmin) using 1
  all_goals norm_num

private def regularMonotone {K : ℕ} (i j : Fin K) : FiniteFussMultiplier K Unit :=
  { monomial K 0 0 (j.val - i.val) (j.val - i.val) with
    weight := fun _ => if i ≤ j then 1 else 0
    weight_nonneg := fun _ => by split_ifs <;> norm_num }

private theorem regularMonotone_series {K : ℕ} (i j : Fin K) :
    (regularMonotone i j).series =
      if i ≤ j then (bivariateFussLeft K * bivariateFussRight K) ^ (j.val - i.val)
      else 0 := by
  rw [series_eq_monomials]
  by_cases h : i ≤ j <;> simp [regularMonotone, monomial, h, mul_pow]

private theorem regularMonotone_bounded {K : ℕ} (i j : Fin K) :
    (regularMonotone i j).Bounded 3 1 := by
  have hj := j.isLt
  have h : j.val - i.val ≤ K := by omega
  have hc : ((j.val - i.val : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr h
  intro x
  change 0 ≤ (1 : ℕ) ∧ 0 ≤ (1 : ℕ) ∧
    ((j.val - i.val : ℕ) : ℝ) ≤ 3 * ((K : ℝ) + 1) ∧
    ((j.val - i.val : ℕ) : ℝ) ≤ 3 * ((K : ℝ) + 1)
  refine ⟨by simp, by simp, ?_, ?_⟩ <;> linarith [Nat.cast_nonneg (α := ℝ) K]

private abbrev MTerms {K : ℕ} (i j : Fin K) :=
  Unit ⊕ (Unit × (Σ k : ↥(Finset.Ici i), DTerms k.val j))

private def regularUD {K : ℕ} (i j : Fin K) : FiniteFussMultiplier K (MTerms i j) :=
  (regularMonotone i j).add ((upperMultiplier K i).mul
    (FiniteFussMultiplier.sum fun k : ↥(Finset.Ici i) => regularDD k.val j))

private theorem regularUD_series {K : ℕ} (i j : Fin K) :
    (regularUD i j).series = edgeRegular K (i, true) (j, false) := by
  let w := bivariateFussLeft (R := ℝ) K * bivariateFussRight K
  change _ = (if i ≤ j then w ^ (j.val - i.val) else 0) +
    ((bivariateU * bivariateV) * w ^ (K - i.val)) *
      ∑ k ∈ Finset.Ici i, edgeRegular K (k, false) (j, false)
  simp only [regularUD, series_add, series_mul, series_sum, regularMonotone_series,
    upperMultiplier_series, regularDD_series, w]
  rw [Finset.sum_coe_sort (Finset.Ici i)
    (fun k : Fin K => edgeRegular K (k, false) (j, false))]

private theorem regularUD_bounded {K : ℕ} (i j : Fin K) :
    (regularUD i j).Bounded 3 1 := by
  apply bounded_add _ _ (regularMonotone_bounded i j)
  have hs : (FiniteFussMultiplier.sum
      fun k : ↥(Finset.Ici i) => regularDD k.val j).Bounded 2 0 :=
    bounded_sum _ (fun k => regularDD_bounded k.val j)
  convert bounded_mul _ _ (upperMultiplier_bounded K i) hs using 1
  all_goals norm_num

private abbrev UTerms {K : ℕ} (i j : Fin K) :=
  Unit × (Σ k : ↥(Finset.Ici i), MTerms j k.val)

private def regularUU {K : ℕ} (i j : Fin K) : FiniteFussMultiplier K (UTerms i j) :=
  (upperMultiplier K i).mul
    (FiniteFussMultiplier.sum fun k : ↥(Finset.Ici i) => regularUD j k.val)

private theorem regularUU_series {K : ℕ} (i j : Fin K) :
    (regularUU i j).series = edgeRegular K (i, true) (j, true) := by
  change _ = ((bivariateU * bivariateV) *
    (bivariateFussLeft K * bivariateFussRight K) ^ (K - i.val)) *
      ∑ k ∈ Finset.Ici i, edgeRegular K (j, true) (k, false)
  simp only [regularUU, series_mul, series_sum, upperMultiplier_series, regularUD_series]
  rw [Finset.sum_coe_sort (Finset.Ici i)
    (fun k : Fin K => edgeRegular K (j, true) (k, false))]

private theorem regularUU_bounded {K : ℕ} (i j : Fin K) :
    (regularUU i j).Bounded 4 2 := by
  unfold regularUU
  have hs : (FiniteFussMultiplier.sum
      fun k : ↥(Finset.Ici i) => regularUD j k.val).Bounded 3 1 :=
    bounded_sum _ (fun k => regularUD_bounded j k.val)
  convert bounded_mul _ _ (upperMultiplier_bounded K i) hs using 1
  all_goals norm_num

/-- Regular kernels have shifts at most two and Fuss exponents at most four
times the number of colors. -/
theorem edgeRegular_finiteMultiplier {K : ℕ} (s t : EdgeState K) :
    ∃ (ι : Type) (I : Fintype ι) (d : @FiniteFussMultiplier K ι I),
      @FiniteFussMultiplier.series K ι I d = edgeRegular K s t ∧
        @FiniteFussMultiplier.Bounded K ι I d 4 2 := by
  rcases s with ⟨i, a⟩
  rcases t with ⟨j, b⟩
  cases a <;> cases b
  · exact ⟨_, _, regularDD i j, regularDD_series i j,
      bounded_mono _ (regularDD_bounded i j) (by norm_num) (by norm_num)⟩
  · exact ⟨_, _, regularUD j i, regularUD_series j i,
      bounded_mono _ (regularUD_bounded j i) (by norm_num) (by norm_num)⟩
  · exact ⟨_, _, regularUD i j, regularUD_series i j,
      bounded_mono _ (regularUD_bounded i j) (by norm_num) (by norm_num)⟩
  · exact ⟨_, _, regularUU i j, regularUU_series i j, regularUU_bounded i j⟩

/-- Every coefficient of the regular part is nonnegative. -/
theorem edgeRegular_nonnegative {K : ℕ} (hK : 0 < K) (s t : EdgeState K) :
    BivariateCoeffNonnegative (edgeRegular (R := ℝ) K s t) := by
  obtain ⟨κ, I, e, he, _⟩ := edgeRegular_finiteMultiplier s t
  letI := I
  intro p q
  rw [← he]
  exact e.raw_coefficient_nonneg hK p q

/-- The regular coefficient estimate allows any additional bounded finite
corner multiplier. The mass on the right is the actual critical sum. -/
theorem edgeRegular_coefficient_bound {K : ℕ} (hK : 0 < K) (s t : EdgeState K)
    {ι : Type*} [Fintype ι] (d : FiniteFussMultiplier K ι)
    {c : ℝ} {shift : ℕ} (hd : d.Bounded c shift) (p q : ℕ) :
    bivariateWeightedTerm (rho K) (d.series * edgeRegular K s t) (p, q) ≤
      finiteFussMultiplierConstant (c + 4) (shift + 2) *
        (d.criticalMass * bivariateWeightedMass (rho K) (edgeRegular K s t)) *
        sideWeight p * sideWeight q := by
  obtain ⟨κ, I, e, he, hb⟩ := edgeRegular_finiteMultiplier s t
  letI := I
  have hm : e.criticalMass = bivariateWeightedMass (rho K) (edgeRegular K s t) := by
    rw [← e.total_mass hK, he]
  have h := (d.mul e).coefficient_bound hK (bounded_mul d e hd hb) (p, q)
  simpa only [series_mul, criticalMass_mul, hm, he] using h

private theorem regularDD_mass_bound {K : ℕ} (hK : 0 < K) (i j : Fin K) :
    (regularDD i j).criticalMass ≤ ((K : ℝ) + 1) * Real.exp 4 := by
  simp only [regularDD, criticalMass_mul, criticalMass_monomial, thetaMultiplier_mass,
    Nat.add_zero, pow_zero, one_mul, Nat.add_sub_cancel]
  have hi := i.isLt
  have hj := j.isLt
  have hm : ((min i.val j.val + 1 : ℕ) : ℝ) ≤ (K : ℝ) + 1 := by
    exact_mod_cast (show min i.val j.val + 1 ≤ K + 1 by omega)
  have hp : tau K ^ (max i.val j.val + 1 + min i.val j.val) ≤ Real.exp 4 := by
    have h := Decorations.tau_pow_le_exp_two_mul (C := 2) hK
      (show max i.val j.val + 1 + min i.val j.val ≤ 2 * (K + 1) by omega)
    norm_num at h
    exact h
  calc
    _ = ((min i.val j.val + 1 : ℕ) : ℝ) *
        tau K ^ (max i.val j.val + 1 + min i.val j.val) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul hm hp (pow_nonneg (tau_pos hK).le _) (by positivity)

private theorem regularMonotone_mass_bound {K : ℕ} (hK : 0 < K) (i j : Fin K) :
    (regularMonotone i j).criticalMass ≤ Real.exp 4 := by
  by_cases h : i ≤ j
  · simp [criticalMass, termCriticalMass, regularMonotone, monomial, h]
    have hj := j.isLt
    have hp := Decorations.tau_pow_le_exp_two_mul (C := 2) hK
      (show j.val - i.val + (j.val - i.val) ≤ 2 * (K + 1) by omega)
    norm_num at hp
    exact hp
  · simpa [criticalMass, termCriticalMass, regularMonotone, h] using (Real.exp_pos 4).le

private theorem sum_upper_le {K : ℕ} (i : Fin K) (f : ↥(Finset.Ici i) → ℝ)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ k, f k ≤ A) :
    (∑ k, f k) ≤ (K : ℝ) * A := by
  have hcard : Fintype.card ↥(Finset.Ici i) ≤ K := by
    rw [Fintype.card_coe]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card (Finset.subset_univ (Finset.Ici i))
  calc
    _ ≤ ∑ _k : ↥(Finset.Ici i), A := Finset.sum_le_sum (fun k _ => h k)
    _ = (Fintype.card ↥(Finset.Ici i) : ℝ) * A := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hA

private theorem upperMultiplier_mass_bound {K : ℕ} (hK : 0 < K) (i : Fin K) :
    (upperMultiplier K i).criticalMass ≤ (((K : ℝ) + 1)⁻¹) ^ 2 := by
  have h : rho K * tau K ^ (K - i.val) ≤ rho K * tau K ^ K :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_tau hK) (Nat.sub_le _ _))
      (rho_pos hK).le
  calc
    _ = (rho K * tau K ^ (K - i.val)) ^ 2 := by
      rw [upperMultiplier_mass, mul_pow, ← pow_mul, Nat.mul_comm 2]
    _ ≤ (rho K * tau K ^ K) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (rho_pos hK).le (pow_nonneg (tau_pos hK).le _)) h _
    _ = _ := by rw [rho_mul_tau_pow_K hK, one_div]

private theorem regularUD_mass_bound {K : ℕ} (hK : 0 < K) (i j : Fin K) :
    (regularUD i j).criticalMass ≤ 2 * Real.exp 4 := by
  simp only [regularUD, criticalMass_add, criticalMass_mul, criticalMass_sum]
  have h := sum_upper_le i (fun k => (regularDD k.val j).criticalMass)
    (by positivity : 0 ≤ ((K : ℝ) + 1) * Real.exp 4)
    (fun k => regularDD_mass_bound hK k.val j)
  have hC : (K : ℝ) ≤ (K : ℝ) + 1 := by linarith
  have hK1 : (K : ℝ) + 1 ≠ 0 := by positivity
  have h' := h.trans (mul_le_mul_of_nonneg_right hC (by positivity))
  calc
    _ ≤ Real.exp 4 + (((K : ℝ) + 1)⁻¹) ^ 2 * (((K : ℝ) + 1) *
        (((K : ℝ) + 1) * Real.exp 4)) := by
      apply add_le_add (regularMonotone_mass_bound hK i j)
      exact mul_le_mul (upperMultiplier_mass_bound hK i) h'
        (Finset.sum_nonneg fun k _ => (regularDD k.val j).criticalMass_nonneg hK)
        (by positivity)
    _ = _ := by field_simp [hK1]; ring

private theorem regularUU_mass_bound {K : ℕ} (hK : 0 < K) (i j : Fin K) :
    (regularUU i j).criticalMass ≤ (2 * Real.exp 4) / ((K : ℝ) + 1) := by
  simp only [regularUU, criticalMass_mul, criticalMass_sum]
  have h := sum_upper_le i (fun k => (regularUD j k.val).criticalMass)
    (by positivity : 0 ≤ 2 * Real.exp 4) (fun k => regularUD_mass_bound hK j k.val)
  have hC : (K : ℝ) ≤ (K : ℝ) + 1 := by linarith
  have hK1 : (K : ℝ) + 1 ≠ 0 := by positivity
  have h' := h.trans (mul_le_mul_of_nonneg_right hC (by positivity))
  calc
    _ ≤ (((K : ℝ) + 1)⁻¹) ^ 2 * (((K : ℝ) + 1) * (2 * Real.exp 4)) :=
      mul_le_mul (upperMultiplier_mass_bound hK i) h'
        (Finset.sum_nonneg fun k _ => (regularUD j k.val).criticalMass_nonneg hK)
        (by positivity)
    _ = _ := by field_simp [hK1]

/-- At the critical radius the regular mass has size proportional to
the color count, a constant, or its reciprocal, by outward signs. -/
theorem edgeRegular_criticalMass_bound {K : ℕ} (hK : 0 < K) (s t : EdgeState K) :
    bivariateWeightedMass (rho K) (edgeRegular K s t) ≤
      (2 * Real.exp 4) *
        (if s.2 then 1 else ((K : ℝ) + 1)) *
        (if t.2 then 1 else ((K : ℝ) + 1)) / ((K : ℝ) + 1) := by
  rcases s with ⟨i, a⟩
  rcases t with ⟨j, b⟩
  have hK1 : (K : ℝ) + 1 ≠ 0 := by positivity
  cases a <;> cases b
  · rw [← regularDD_series, (regularDD i j).total_mass hK]
    simp only [Bool.false_eq_true, if_false]
    rw [mul_div_cancel_right₀ _ hK1]
    nlinarith [regularDD_mass_bound hK i j, Real.exp_pos (4 : ℝ), Nat.cast_nonneg (α := ℝ) K]
  · change bivariateWeightedMass (rho K) (edgeRegular K (j, true) (i, false)) ≤ _
    rw [← regularUD_series j i, (regularUD j i).total_mass hK]
    simpa [hK1] using regularUD_mass_bound hK j i
  · rw [← regularUD_series i j, (regularUD i j).total_mass hK]
    simpa [hK1] using regularUD_mass_bound hK i j
  · rw [← regularUU_series, (regularUU i j).total_mass hK]
    simpa using regularUU_mass_bound hK i j

end
end GinibreProducts.Estimates
