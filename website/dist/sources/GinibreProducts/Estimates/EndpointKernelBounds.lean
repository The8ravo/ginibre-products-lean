import GinibreProducts.Decorations.CriticalCornerMatrix
import GinibreProducts.Series.ChainCriticalMass
import GinibreProducts.Estimates.EndpointKernel
import GinibreProducts.Estimates.FiniteFussAlgebra
import GinibreProducts.Limits.FiniteMultiplierConvolution

/-! Uniform singular coefficient estimates for the outward-state edge kernel. -/

set_option autoImplicit false

namespace GinibreProducts

noncomputable section

namespace Estimates

open FiniteFussMultiplier

def thetaMultiplier (K n : ℕ) : FiniteFussMultiplier K (Fin n) where
  weight _ := 1
  alpha _ := 0
  beta _ := 0
  mu i := n - 1 - i.val
  nu i := i.val
  weight_nonneg _ := zero_le_one

@[simp] theorem thetaMultiplier_series (K n : ℕ) :
    (thetaMultiplier K n).series =
      thetaLower n (bivariateFussLeft K) (bivariateFussRight K) := by
  simp only [series_eq_monomials, thetaMultiplier, one_smul, pow_zero, one_mul, thetaLower]
  exact Fin.sum_univ_eq_sum_range
    (fun j : ℕ => bivariateFussLeft (R := ℝ) K ^ (n - 1 - j) * bivariateFussRight K ^ j) n

theorem thetaMultiplier_bounded (K n : ℕ) (hn : n ≤ K + 1) :
    (thetaMultiplier K n).Bounded 1 0 := by
  intro i
  have hi := i.isLt
  simp only [thetaMultiplier, Nat.zero_le, one_mul, true_and]
  exact ⟨by exact_mod_cast (show n - 1 - i.val ≤ K + 1 by omega),
    by exact_mod_cast (show i.val ≤ K + 1 by omega)⟩

@[simp] theorem thetaMultiplier_mass (K n : ℕ) :
    (thetaMultiplier K n).criticalMass = (n : ℝ) * tau K ^ (n - 1) := by
  unfold criticalMass termCriticalMass
  have h (i : Fin n) : n - 1 - i.val + i.val = n - 1 := by
    have hi := i.isLt
    omega
  simp [thetaMultiplier, h]

def upperMultiplier (K : ℕ) (i : Fin K) : FiniteFussMultiplier K Unit :=
  monomial K 1 1 (K - i.val) (K - i.val)

@[simp] theorem upperMultiplier_series (K : ℕ) (i : Fin K) :
    (upperMultiplier K i).series =
      (bivariateU * bivariateV) * (bivariateFussLeft K * bivariateFussRight K) ^ (K - i.val) := by
  simp [upperMultiplier, mul_pow, mul_assoc]

@[simp] theorem upperMultiplier_mass (K : ℕ) (i : Fin K) :
    (upperMultiplier K i).criticalMass =
      rho K ^ 2 * tau K ^ (2 * (K - i.val)) := by
  simp [upperMultiplier, two_mul]

theorem upperMultiplier_bounded (K : ℕ) (i : Fin K) :
    (upperMultiplier K i).Bounded 1 1 := by
  have h : ((K - i.val : ℕ) : ℝ) ≤ (K : ℝ) + 1 := by
    exact_mod_cast (show K - i.val ≤ K + 1 by omega)
  exact bounded_monomial le_rfl le_rfl (by simpa using h) (by simpa using h)

private def upperEndpointMultiplier (K : ℕ) (i : Fin K) :=
  (upperMultiplier K i).mul
    (FiniteFussMultiplier.sum (fun k : ↥(Finset.Ici i) => thetaMultiplier K (k.val.val + 1)))

@[simp] private theorem upperEndpointMultiplier_series (K : ℕ) (i : Fin K) :
    (upperEndpointMultiplier K i).series = edgeEndpointFactor K (i, true) := by
  change _ = (bivariateU * bivariateV) *
    (bivariateFussLeft K * bivariateFussRight K) ^ (K - i.val) *
    ∑ k ∈ Finset.Ici i, thetaLower (k.val + 1) (bivariateFussLeft K) (bivariateFussRight K)
  simp only [upperEndpointMultiplier, series_mul, series_sum, upperMultiplier_series,
    thetaMultiplier_series]
  rw [Finset.sum_coe_sort (Finset.Ici i)
    (fun k : Fin K => thetaLower (k.val + 1) (bivariateFussLeft (R := ℝ) K) (bivariateFussRight K))]

private theorem lowerEndpointMultiplier_series (K : ℕ) (i : Fin K) :
    (thetaMultiplier K (i.val + 1)).series = edgeEndpointFactor K (i, false) :=
  thetaMultiplier_series K _

private theorem upperEndpointMultiplier_bounded (K : ℕ) (i : Fin K) :
    (upperEndpointMultiplier K i).Bounded 2 1 := by
  have h := (upperMultiplier K i).bounded_mul
    (FiniteFussMultiplier.sum (fun k : ↥(Finset.Ici i) => thetaMultiplier K (k.val.val + 1)))
    (upperMultiplier_bounded K i)
    (bounded_sum _ (fun k : ↥(Finset.Ici i) =>
      thetaMultiplier_bounded K (k.val.val + 1) (by
        have hk := k.val.isLt
        omega)))
  norm_num at h
  exact h

/-- The endpoint weight in the normalized leading edge coefficient. -/
def edgeEndpointMass (K : ℕ) (s : EdgeState K) : ℝ :=
  tau K * bivariateWeightedMass (rho K) (edgeEndpointFactor K s)

private theorem edgeEndpointMultiplier_exists {K : ℕ} (hK : 0 < K) (s : EdgeState K) :
    ∃ (ι : Type) (_ : Fintype ι) (d : FiniteFussMultiplier K ι),
      d.series = edgeEndpointFactor K s ∧ d.Bounded 2 1 ∧
      edgeEndpointMass K s = tau K * d.criticalMass := by
  rcases s with ⟨i, b⟩
  cases b
  · refine ⟨Fin (i.val + 1), inferInstance, thetaMultiplier K (i.val + 1), ?_, ?_, ?_⟩
    · exact lowerEndpointMultiplier_series K i
    · exact (thetaMultiplier K (i.val + 1)).bounded_mono
        (thetaMultiplier_bounded _ _ (by have hi := i.isLt; omega)) (by norm_num) (by omega)
    · unfold edgeEndpointMass
      rw [← lowerEndpointMultiplier_series K i, total_mass _ hK]
  · refine ⟨_, inferInstance, upperEndpointMultiplier K i, by simp,
      upperEndpointMultiplier_bounded K i, ?_⟩
    unfold edgeEndpointMass
    rw [← upperEndpointMultiplier_series K i, total_mass _ hK]

theorem edgeEndpointMass_decreasing {K : ℕ} (hK : 0 < K) (i : Fin K) :
    edgeEndpointMass K (i, false) = ((i.val : ℝ) + 1) * tau K ^ (i.val + 1) := by
  unfold edgeEndpointMass
  rw [← lowerEndpointMultiplier_series K i,
    total_mass _ hK, thetaMultiplier_mass, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    pow_succ]
  ring

theorem edgeEndpointMass_increasing_sum {K : ℕ} (hK : 0 < K) (i : Fin K) :
    edgeEndpointMass K (i, true) =
      tau K * (rho K ^ 2 * tau K ^ (2 * (K - i.val))) *
        ∑ k ∈ Finset.Ici i, ((k.val : ℝ) + 1) * tau K ^ k.val := by
  unfold edgeEndpointMass
  rw [← upperEndpointMultiplier_series, total_mass _ hK]
  simp only [upperEndpointMultiplier, criticalMass_mul, upperMultiplier_mass, criticalMass_sum,
    thetaMultiplier_mass, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [Finset.sum_coe_sort (Finset.Ici i)
    (fun k : Fin K => ((k.val : ℝ) + 1) * tau K ^ k.val)]
  ac_rfl

private theorem edgeSingularMultiplier_exists {K : ℕ} (hK : 0 < K) (s t : EdgeState K) :
    ∃ (ι : Type) (_ : Fintype ι) (d : FiniteFussMultiplier K ι),
      d.series * bivariateFussPsi K = edgeSingular K s t ∧
      d.Bounded 5 2 ∧ d.criticalMass = edgeEndpointMass K s * edgeEndpointMass K t := by
  obtain ⟨ι, _, a, ha, hba, hma⟩ := edgeEndpointMultiplier_exists hK s
  obtain ⟨κ, _, b, hb, hbb, hmb⟩ := edgeEndpointMultiplier_exists hK t
  let u := monomial K 0 0 1 1
  have hu : u.Bounded 1 0 := by
    have hk : ((1 : ℕ) : ℝ) ≤ 1 * ((K : ℝ) + 1) := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) K]
    exact bounded_monomial le_rfl le_rfl hk hk
  refine ⟨_, inferInstance, (a.mul b).mul u, ?_, ?_, ?_⟩
  · rw [series_mul, series_mul, ha, hb, edgeSingular, edgeSingularBase_eq_fussPsi]
    simp [u, mul_assoc]
  · have hh := (a.mul b).bounded_mul u (a.bounded_mul b hba hbb) hu
    norm_num at hh
    exact hh
  · rw [criticalMass_mul, criticalMass_mul, hma, hmb]
    simp [u]
    ring

/-- The singular convolution has nonnegative coefficients, also after
absorbing any finite nonnegative corner multiplier. -/
theorem edgeSingular_mul_nonneg {K : ℕ} (hK : 0 < K) {ι : Type*} [Fintype ι]
    (d : FiniteFussMultiplier K ι) (s t : EdgeState K) (p q : ℕ) :
    0 ≤ bivariateWeightedTerm (rho K) (d.series * edgeSingular K s t) (p, q) := by
  obtain ⟨κ, _, e, he, _, _⟩ := edgeSingularMultiplier_exists hK s t
  have hs : (d.mul e).series * bivariateFussPsi K = d.series * edgeSingular K s t := by
    rw [series_mul, mul_assoc, he]
  rw [← hs, Decorations.bivariateWeightedTerm_mul_range]
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
    mul_nonneg ((d.mul e).coefficient_nonneg hK (i, j))
      (Limits.normalizedPsiCoefficient_nonneg hK (p - i) (q - j))))

universe u

private theorem edgeSingularMultiplier_mul_exists {K : ℕ} {ι : Type u} [Fintype ι]
    (d : FiniteFussMultiplier K ι) (hK : 0 < K) {c : ℝ} {m : ℕ} (hd : d.Bounded c m)
    (s t : EdgeState K) :
    ∃ (κ : Type u) (_ : Fintype κ) (f : FiniteFussMultiplier K κ),
      f.series * bivariateFussPsi K = d.series * edgeSingular K s t ∧
      f.Bounded (c + 5) (m + 2) ∧
      f.criticalMass = d.criticalMass * (edgeEndpointMass K s * edgeEndpointMass K t) := by
  obtain ⟨κ, _, e, he, hb, hm⟩ := edgeSingularMultiplier_exists hK s t
  exact ⟨ι × κ, inferInstance, d.mul e, by rw [series_mul, mul_assoc, he],
    d.bounded_mul e hd hb, by rw [criticalMass_mul, hm]⟩

/-- The singular bound also allows a finite multiplier for the unmarked
corners on the two sides. Its mass enters multiplicatively. -/
theorem edgeSingular_mul_bound {K : ℕ} (hK : 0 < K) {ι : Type*} [Fintype ι]
    (d : FiniteFussMultiplier K ι) {c : ℝ} {m : ℕ} (hd : d.Bounded c m)
    (s t : EdgeState K) (p q : ℕ) :
    bivariateWeightedTerm (rho K) (d.series * edgeSingular K s t) (p, q) ≤
      (12 * (24 : ℝ) ^ 2) * finiteFussMultiplierConstant (c + 5) (m + 2) *
        (d.criticalMass * (edgeEndpointMass K s * edgeEndpointMass K t)) /
          ((K : ℝ) + 1) * sideWeight (p + q) := by
  obtain ⟨κ, _, f, hs, hb, hmass⟩ := edgeSingularMultiplier_mul_exists d hK hd s t
  rw [← hs, ← hmass]
  exact f.singular_coefficient_bound hK hb p q

/-- The uniform singular estimate using the summable leading weight on the
edge, with all endpoint and unmarked-corner masses included. -/
theorem edgeSingular_mul_uniform_succWeight (c : ℝ) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ (K : ℕ) (ι : Type u) [Fintype ι] (d : FiniteFussMultiplier K ι),
      0 < K → d.Bounded c m → ∀ (s t : EdgeState K) (p q : ℕ), T ≤ min p q →
      |bivariateWeightedTerm (rho K) (d.series * edgeSingular K s t) (p, q) -
        (d.criticalMass * (edgeEndpointMass K s * edgeEndpointMass K t)) *
          (bCoefficientPrefactor K * sideWeight (p + q))| ≤
      ε * ((d.criticalMass * (edgeEndpointMass K s * edgeEndpointMass K t)) *
        (bCoefficientPrefactor K * sideWeight (p + q))) := by
  obtain ⟨T, hT⟩ := singular_convolution_uniform.{u} (c + 5) (m + 2) ε hε
  refine ⟨T, ?_⟩
  intro K ι _ d hK hd s t p q hpq
  obtain ⟨κ, _, f, hs, hb, hmass⟩ := edgeSingularMultiplier_mul_exists d hK hd s t
  rw [← hs, ← hmass]
  exact hT K κ f hK hb p q hpq

/-- The singular error is relative to the exact critical mass and is uniform
in all outward states and in every allowed finite corner multiplier. -/
theorem edgeSingular_mul_uniform (c : ℝ) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ (K : ℕ) (ι : Type u) [Fintype ι] (d : FiniteFussMultiplier K ι),
      0 < K → d.Bounded c m → ∀ (s t : EdgeState K) (p q : ℕ), T ≤ min p q →
      |bivariateWeightedTerm (rho K) (d.series * edgeSingular K s t) (p, q) -
        (d.criticalMass * (edgeEndpointMass K s * edgeEndpointMass K t)) *
          bCoefficientLeading K (p + q)| ≤
      ε * ((d.criticalMass * (edgeEndpointMass K s * edgeEndpointMass K t)) *
        bCoefficientLeading K (p + q)) := by
  obtain ⟨T, hT⟩ := normalized_singular_convolution_uniform.{u} (c + 5) (m + 2) ε hε
  refine ⟨max T 1, ?_⟩
  intro K ι _ d hK hd s t p q hpq
  obtain ⟨κ, _, f, hs, hb, hmass⟩ := edgeSingularMultiplier_mul_exists d hK hd s t
  rw [← hs, ← hmass]
  by_cases hzero : f.series = 0
  · have hmass0 : f.criticalMass = 0 := by
      rw [← f.total_mass hK, hzero]
      simp [bivariateWeightedMass, bivariateWeightedTerm, bivariateCoeff]
    simp [hzero, hmass0, bivariateWeightedTerm, bivariateCoeff]
  · have hqp : 0 < p + q := by omega
    have hD : 0 < f.criticalMass * bCoefficientLeading K (p + q) :=
      mul_pos (f.criticalMass_pos_of_series_ne_zero hK hzero) (bCoefficientLeading_pos hK hqp)
    have ht : T ≤ min p q := (le_max_left _ _).trans hpq
    have hh := hT K κ f hK hb hzero p q ht
    have heq : f.normalizedSingularCoefficient p q / bCoefficientLeading K (p + q) - 1 =
      (bivariateWeightedTerm (rho K) (f.series * bivariateFussPsi K) (p, q) -
        f.criticalMass * bCoefficientLeading K (p + q)) /
          (f.criticalMass * bCoefficientLeading K (p + q)) := by
      unfold normalizedSingularCoefficient
      rw [div_div, sub_div, div_self hD.ne']
    rw [heq, abs_div, abs_of_pos hD] at hh
    exact (div_le_iff₀ hD).mp hh

end Estimates

end

end GinibreProducts

namespace GinibreProducts.Decorations

theorem endpointCriticalMass_bound {K c : ℕ} (hK : 0 < K) (hc : c ≤ K) (i : Fin 2) :
    endpointCriticalMass K c i ≤ Real.exp 2 * (if i = 0 then (K : ℝ) + 1 else 1) := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  by_cases hi : i = 0
  · simp only [endpointCriticalMass, if_pos hi]
    have hτ : tau K ^ c ≤ Real.exp 2 := by
      simpa using (tau_pow_le_exp_two_mul (C := 1) hK (by omega : c ≤ 1 * (K + 1)))
    have hc' : (c : ℝ) ≤ K := Nat.cast_le.mpr hc
    calc
      _ ≤ ((K : ℝ) + 1) * Real.exp 2 :=
        mul_le_mul (by linarith) hτ (pow_nonneg (tau_pos hK).le _) (by positivity)
      _ = _ := mul_comm _ _
  · simp only [endpointCriticalMass, if_neg hi, mul_one]
    have hτ : 1 ≤ tau K ^ (c + 1) := one_le_pow₀ (one_le_tau hK)
    have hratio : ((K : ℝ) - c) / K ≤ 1 :=
      (div_le_one hK').mpr (sub_le_self _ (Nat.cast_nonneg c))
    exact ((div_le_one (zero_lt_one.trans_le hτ)).mpr (hratio.trans hτ)).trans
      (Real.one_le_exp (by norm_num))

end GinibreProducts.Decorations

namespace GinibreProducts.Estimates

/-- The coefficient asymptotic and vertex matrix use the same endpoint mass. -/
theorem edgeEndpointMass_eq_endpointCriticalMass {K : ℕ} (hK : 0 < K) (s : EdgeState K) :
    edgeEndpointMass K s = if s.2 then Decorations.endpointCriticalMass K s.1.val 1
      else Decorations.endpointCriticalMass K (s.1.val + 1) 0 := by
  rcases s with ⟨i, b⟩
  cases b
  · simpa [Decorations.endpointCriticalMass] using edgeEndpointMass_decreasing hK i
  · simp only [if_true]
    rw [edgeEndpointMass_increasing_sum hK]
    calc
      _ = tau K * ((rho K * rho K) * (tau K * tau K) ^ (K - i.val) *
            ∑ j ∈ Finset.Ici i, thetaLower (j.val + 1) (tau K) (tau K)) := by
        simp_rw [thetaLower_self, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        simp only [pow_mul, pow_two]
        ring
      _ = _ := Decorations.endpointCriticalMass_up_eval hK i

theorem edgeEndpointMass_nonneg {K : ℕ} (hK : 0 < K) (s : EdgeState K) :
    0 ≤ edgeEndpointMass K s := by
  obtain ⟨ι, I, d, _, _, hm⟩ := edgeEndpointMultiplier_exists hK s
  letI := I
  rw [hm]
  exact mul_nonneg (tau_pos hK).le (d.criticalMass_nonneg hK)

theorem edgeEndpointMass_bound {K : ℕ} (hK : 0 < K) (s : EdgeState K) :
    edgeEndpointMass K s ≤ Real.exp 2 * (if s.2 then 1 else (K : ℝ) + 1) := by
  rw [edgeEndpointMass_eq_endpointCriticalMass hK]
  rcases s with ⟨i, b⟩
  cases b
  · simpa using Decorations.endpointCriticalMass_bound hK (Nat.succ_le_of_lt i.isLt) 0
  · simpa using Decorations.endpointCriticalMass_bound hK i.isLt.le 1

end GinibreProducts.Estimates
