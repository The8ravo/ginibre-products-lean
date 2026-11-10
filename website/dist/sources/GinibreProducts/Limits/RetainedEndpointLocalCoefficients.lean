import GinibreProducts.Limits.RetainedEndpointSector
import GinibreProducts.Estimates.EndpointKernelRegular
import GinibreProducts.Estimates.EndpointShiftedEstimate
import GinibreProducts.Estimates.EndpointMassBridge
import GinibreProducts.Limits.RetainedLeadingMass
import GinibreProducts.Ribbon.EndpointCornerAdmissibility

/-! Weighted coefficient forms at one retained edge and one marked corner. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits.RetainedGraphIntegral
noncomputable section

open Ribbon ActualMapClass RetainedTracePacket EdgeSubdivisionColors Estimates
open GinibreProducts.Series.GradedFiniteProducts PowerSeries CornerFactors

attribute [local instance] Classical.propDecidable

variable {s h K : ℕ} (q : RetainedMapIndex s h)

local notation "A" => representative q
local notation "P" => presentation q

local instance coefficientHalfedgeFintype : Fintype (A).map.Halfedge :=
  (A).map.toMultigraph.dartFintype

private theorem map_sideFactor (c : Corner) :
    PowerSeries.map (Nat.castRingHom ℝ) (sideFactor K X (fussCatalanSeries K) c) =
      sideFactor K X (fussCatalanSeriesOver ℝ K) c := by
  simp [sideFactor, fussCatalanSeriesOver]

private theorem map_derivative_nat (f : PowerSeries ℕ) :
    PowerSeries.map (Nat.castRingHom ℝ) (derivative ℕ f) =
      derivative ℝ (PowerSeries.map (Nat.castRingHom ℝ) f) := by
  ext j
  simp [coeff_derivative]

theorem weightedMarkedCorner_eq_derivative (X₀ : EndpointAssignment P K) (r : Fin s) (k : ℕ) :
    weightedMarkedCorner q X₀ r k = rho K ^ k * coeff k
      (X * derivative ℝ (sideFactor K X (fussCatalanSeriesOver ℝ K)
        (retainedCorner q X₀ (diagramMark q r)))) := by
  have hm : diagramMark q r ∈ Set.range (diagramMark q) := ⟨r, rfl⟩
  simp [weightedMarkedCorner, endpointCornerSeries, retainedSeries, pointedFactors,
    hm, map_derivative_nat, map_sideFactor]

/-- The two unmarked corner factors attached to an edge form one bounded
monomial in the two variables and their two Fuss--Catalan series. -/
def attachedCornerMultiplier (X : EndpointAssignment P K) (e : (P).Pair) :
    FiniteFussMultiplier K Unit :=
  FiniteFussMultiplier.monomial K
    (if (e, false) ∈ Set.range (diagramMark q) then 0 else upperIndicator (retainedCorner q X (e, false)))
    (if (e, true) ∈ Set.range (diagramMark q) then 0 else upperIndicator (retainedCorner q X (e, true)))
    (if (e, false) ∈ Set.range (diagramMark q) then 0 else exposed K (retainedCorner q X (e, false)))
    (if (e, true) ∈ Set.range (diagramMark q) then 0 else exposed K (retainedCorner q X (e, true)))

theorem attachedCornerMultiplier_bounded (X : EndpointAssignment P K) (e : (P).Pair) :
    (attachedCornerMultiplier q X e).Bounded 1 1 := by
  have ht (c : Corner) : upperIndicator c ≤ 1 := by
    cases c with
    | mk j p => cases p <;> simp [upperIndicator]
  have hd (p : (P).Pair × Bool) : (exposed K (retainedCorner q X p) : ℝ) ≤ (K : ℝ) + 1 := by
    have hc : (retainedCorner q X p).color ≤ K :=
      Nat.le_of_lt_succ (X.colors ((P).dartVertex (pairSideRows q p).val.1)).isLt
    exact_mod_cast (show exposed K (retainedCorner q X p) ≤ K + 1 by
      unfold exposed
      split <;> omega)
  unfold attachedCornerMultiplier
  apply FiniteFussMultiplier.bounded_monomial
  · split_ifs <;> first | exact ht _ | omega
  · split_ifs <;> first | exact ht _ | omega
  all_goals
    split_ifs
    · simpa only [Nat.cast_zero, one_mul] using (show 0 ≤ (K : ℝ) + 1 by positivity)
    · simpa only [one_mul] using hd _

theorem attachedCornerMultiplier_series (X : EndpointAssignment P K) (e : (P).Pair) :
    (attachedCornerMultiplier q X e).series =
      bivariateUMap (absorbedCorner (diagramMark q) (endpointCornerSeries q X) (e, false)) *
      bivariateVMap (absorbedCorner (diagramMark q) (endpointCornerSeries q X) (e, true)) := by
  classical
  unfold attachedCornerMultiplier absorbedCorner
  rw [FiniteFussMultiplier.series_monomial]
  split_ifs <;> simp_all [endpointCornerSeries, retainedSeries, pointedFactors,
    sideFactor, bivariateFussLeft, bivariateFussRight, fussCatalanSeriesOver]
  all_goals ring

theorem attachedCornerMultiplier_mass (X : EndpointAssignment P K) (e : (P).Pair) :
    (attachedCornerMultiplier q X e).criticalMass =
      (if (e, false) ∈ Set.range (diagramMark q) then 1 else
        sideFactor K (rho K) (tau K) (retainedCorner q X (e, false))) *
      (if (e, true) ∈ Set.range (diagramMark q) then 1 else
        sideFactor K (rho K) (tau K) (retainedCorner q X (e, true))) := by
  classical
  unfold attachedCornerMultiplier
  rw [FiniteFussMultiplier.criticalMass_monomial]
  split_ifs <;> simp [sideFactor, pow_add]
  all_goals ring

theorem attachedModeSeries_eq_multiplier (X : EndpointAssignment P K) (regular : Bool) (e : (P).Pair) :
    attachedModeSeries q X regular e = (attachedCornerMultiplier q X e).series *
      if regular then edgeRegular K (X.state ((P).pairEndpoint e false)) (X.state ((P).pairEndpoint e true))
      else edgeSingular K (X.state ((P).pairEndpoint e false)) (X.state ((P).pairEndpoint e true)) := by
  unfold attachedModeSeries absorbedEdgeKernel
  rw [attachedCornerMultiplier_series]

theorem retainedCorner_admissible (X : EndpointAssignment P K) (p : (P).Pair × Bool) :
    Admissible K (retainedCorner q X p) :=
  X.corner_admissible (pairSideRows q p).val

theorem weightedMarkedCorner_bound (hK : 0 < K) (X : EndpointAssignment P K)
    (r : Fin s) (k : ℕ) :
    weightedMarkedCorner q X r k ≤
      (24 * fussPowerBoundConstant 1) *
        sideFactor K (rho K) (tau K) (retainedCorner q X (diagramMark q r)) *
        (if (retainedCorner q X (diagramMark q r)).passage = .monotone then
          ((K : ℝ) + 1)⁻¹ else 1) * ((k : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
  rw [weightedMarkedCorner_eq_derivative]
  exact marked_sideFactor_uniform_bound hK _ (retainedCorner_admissible q X _) k

theorem weightedMarkedCorner_nonneg (hK : 0 < K) (X : EndpointAssignment P K)
    (r : Fin s) (k : ℕ) : 0 ≤ weightedMarkedCorner q X r k := by
  unfold weightedMarkedCorner endpointCornerSeries
  rw [PowerSeries.coeff_map]
  exact mul_nonneg (pow_nonneg (rho_pos hK).le _) (Nat.cast_nonneg _)

def markedEndpointLeading (X : EndpointAssignment P K) (r : Fin s) (k : ℕ) : ℝ :=
  let c := retainedCorner q X (diagramMark q r)
  sideFactor K (rho K) (tau K) c *
    ((exposed K c : ℝ) * markedCornerPrefactor K * ((k : ℝ) + 1) ^ (-1 / 2 : ℝ))

theorem markedEndpointLeading_pos (hK : 0 < K) (X : EndpointAssignment P K)
    (r : Fin s) (k : ℕ) : 0 < markedEndpointLeading q X r k := by
  let c := retainedCorner q X (diagramMark q r)
  have hd : 0 < exposed K c := by
    rcases c with ⟨j, p⟩
    cases p <;> simp [exposed]
  have hc : 0 < sideFactor K (rho K) (tau K) c :=
    mul_pos (pow_pos (rho_pos hK) _) (pow_pos (tau_pos hK) _)
  exact mul_pos hc (mul_pos (mul_pos (Nat.cast_pos.mpr hd) (markedCornerPrefactor_pos hK))
    (Real.rpow_pos_of_pos (by positivity) _))

theorem weightedMarkedCorner_relative (hK : 0 < K) (X : EndpointAssignment P K)
    (r : Fin s) (k : ℕ) (hk : 2 ≤ k) :
    |weightedMarkedCorner q X r k - markedEndpointLeading q X r k| ≤
      (81 / (k : ℝ)) * markedEndpointLeading q X r k := by
  let c := retainedCorner q X (diagramMark q r)
  let lead := markedEndpointLeading q X r k
  have hlead : 0 < lead := markedEndpointLeading_pos q hK X r k
  have he := marked_sideFactor_prefactor_regularized_relative_error hK c
    (retainedCorner_admissible q X _) k hk
  rw [← weightedMarkedCorner_eq_derivative q X r k] at he
  change |weightedMarkedCorner q X r k / lead - 1| ≤ 81 / (k : ℝ) at he
  rw [← div_self hlead.ne', ← sub_div, abs_div, abs_of_pos hlead] at he
  exact (div_le_iff₀ hlead).mp he

theorem attachedModeCoefficient_nonneg (hK : 0 < K) (X : EndpointAssignment P K)
    (regular : Bool) (e : (P).Pair) (p r : ℕ) :
    0 ≤ bivariateWeightedTerm (rho K) (attachedModeSeries q X regular e) (p, r) := by
  rw [attachedModeSeries_eq_multiplier]
  cases regular
  · exact edgeSingular_mul_nonneg hK _ _ _ p r
  · simp only [if_true]
    apply mul_nonneg
    · exact BivariateCoeffNonnegative.mul
        (fun a b => (attachedCornerMultiplier q X e).raw_coefficient_nonneg hK a b)
        (edgeRegular_nonnegative hK _ _) p r
    · exact pow_nonneg (rho_pos hK).le _

private def singularModeBoundConstant : ℝ :=
  (12 * (24 : ℝ) ^ 2) * finiteFussMultiplierConstant 6 3 * (Real.exp 2 * Real.exp 2)

private def regularModeBoundConstant : ℝ :=
  finiteFussMultiplierConstant 5 3 * (2 * Real.exp 4)

def attachedModeCoefficientBoundConstant : ℝ := max singularModeBoundConstant regularModeBoundConstant

theorem attachedModeCoefficientBoundConstant_pos : 0 < attachedModeCoefficientBoundConstant := by
  have hF := finiteFussMultiplierConstant_pos 6 3
  have hC : 0 < singularModeBoundConstant := by unfold singularModeBoundConstant; positivity
  exact hC.trans_le (le_max_left _ _)

/-- The one-edge sector envelope retains the two outward sign weights and
the full critical mass of the attached unmarked corners. -/
theorem attachedModeCoefficient_bound (hK : 0 < K) (X : EndpointAssignment P K)
    (regular : Bool) (e : (P).Pair) (p r : ℕ) :
    bivariateWeightedTerm (rho K) (attachedModeSeries q X regular e) (p, r) ≤
      attachedModeCoefficientBoundConstant * ((attachedCornerMultiplier q X e).criticalMass *
        (if (X.state ((P).pairEndpoint e false)).2 then 1 else (K : ℝ) + 1) *
        (if (X.state ((P).pairEndpoint e true)).2 then 1 else (K : ℝ) + 1)) /
          ((K : ℝ) + 1) *
        if regular then sideWeight p * sideWeight r else sideWeight (p + r) := by
  let C₀ := singularModeBoundConstant
  let C₁ := regularModeBoundConstant
  have hF₀ := finiteFussMultiplierConstant_pos 6 3
  have hF₁ := finiteFussMultiplierConstant_pos 5 3
  let u := X.state ((P).pairEndpoint e false)
  let v := X.state ((P).pairEndpoint e true)
  let d := attachedCornerMultiplier q X e
  let U : ℝ := if u.2 then 1 else (K : ℝ) + 1
  let V : ℝ := if v.2 then 1 else (K : ℝ) + 1
  have hU : 0 ≤ U := by dsimp [U]; split_ifs <;> positivity
  have hV : 0 ≤ V := by dsimp [V]; split_ifs <;> positivity
  have hd : 0 ≤ d.criticalMass := d.criticalMass_nonneg hK
  have hb := attachedCornerMultiplier_bounded q X e
  rw [attachedModeSeries_eq_multiplier]
  change bivariateWeightedTerm (rho K) (d.series *
    (if regular then edgeRegular K u v else edgeSingular K u v)) (p, r) ≤ _
  cases regular
  · simp only [Bool.false_eq_true, if_false]
    change _ ≤ max C₀ C₁ * (d.criticalMass * U * V) / ((K : ℝ) + 1) * sideWeight (p + r)
    have hUV : edgeEndpointMass K u * edgeEndpointMass K v ≤
        (Real.exp 2 * U) * (Real.exp 2 * V) :=
      mul_le_mul (edgeEndpointMass_bound hK u) (edgeEndpointMass_bound hK v)
        (edgeEndpointMass_nonneg hK v) (mul_nonneg (Real.exp_pos _).le hU)
    calc
      _ ≤ (12 * (24 : ℝ) ^ 2) * finiteFussMultiplierConstant 6 3 *
          (d.criticalMass * (edgeEndpointMass K u * edgeEndpointMass K v)) /
            ((K : ℝ) + 1) * sideWeight (p + r) := by
        simpa only [show (1 : ℝ) + 5 = 6 by norm_num] using edgeSingular_mul_bound hK d hb u v p r
      _ ≤ (12 * (24 : ℝ) ^ 2) * finiteFussMultiplierConstant 6 3 *
          (d.criticalMass * ((Real.exp 2 * U) * (Real.exp 2 * V))) /
            ((K : ℝ) + 1) * sideWeight (p + r) := by
        gcongr
        exact sideWeight_nonneg _
      _ = C₀ * (d.criticalMass * U * V) / ((K : ℝ) + 1) * sideWeight (p + r) := by
        dsimp [C₀, singularModeBoundConstant]
        ring
      _ ≤ _ := by
        have := sideWeight_nonneg (p + r)
        gcongr
        exact le_max_left _ _
  · simp only [if_true]
    change _ ≤ max C₀ C₁ * (d.criticalMass * U * V) / ((K : ℝ) + 1) *
      (sideWeight p * sideWeight r)
    calc
      _ ≤ finiteFussMultiplierConstant 5 3 *
          (d.criticalMass * bivariateWeightedMass (rho K) (edgeRegular K u v)) *
          sideWeight p * sideWeight r := by
        simpa only [show (1 : ℝ) + 4 = 5 by norm_num] using edgeRegular_coefficient_bound hK u v d hb p r
      _ ≤ finiteFussMultiplierConstant 5 3 *
          (d.criticalMass * ((2 * Real.exp 4) * U * V / ((K : ℝ) + 1))) *
          sideWeight p * sideWeight r := by
        have := sideWeight_nonneg p
        have := sideWeight_nonneg r
        gcongr
        exact edgeRegular_criticalMass_bound hK u v
      _ = C₁ * (d.criticalMass * U * V) / ((K : ℝ) + 1) *
          (sideWeight p * sideWeight r) := by dsimp [C₁, regularModeBoundConstant]; ring
      _ ≤ _ := by
        have := sideWeight_nonneg p
        have := sideWeight_nonneg r
        gcongr
        exact le_max_right _ _

def singularEndpointLeading (X : EndpointAssignment P K) (e : (P).Pair) (p r : ℕ) : ℝ :=
  (attachedCornerMultiplier q X e).criticalMass *
    (edgeEndpointMass K (X.state ((P).pairEndpoint e false)) *
      edgeEndpointMass K (X.state ((P).pairEndpoint e true))) *
    (bCoefficientPrefactor K * sideWeight (p + r))

theorem singularEndpointLeading_nonneg (hK : 0 < K) (X : EndpointAssignment P K)
    (e : (P).Pair) (p r : ℕ) : 0 ≤ singularEndpointLeading q X e p r :=
  mul_nonneg (mul_nonneg ((attachedCornerMultiplier q X e).criticalMass_nonneg hK)
    (mul_nonneg (edgeEndpointMass_nonneg hK _) (edgeEndpointMass_nonneg hK _)))
    (mul_nonneg (bCoefficientPrefactor_pos hK).le (sideWeight_nonneg _))

/-- The one-edge leading coefficient includes all attached unmarked corners. -/
theorem attachedSingularCoefficient_relative (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ {K : ℕ}, 0 < K → ∀ (X : EndpointAssignment P K)
      (e : (P).Pair) (p r : ℕ), T ≤ min p r →
      |bivariateWeightedTerm (rho K) (attachedModeSeries q X false e) (p, r) -
        singularEndpointLeading q X e p r| ≤ ε * singularEndpointLeading q X e p r := by
  obtain ⟨T, hT⟩ := edgeSingular_mul_uniform_shifted 1 1 ε hε
  refine ⟨T, ?_⟩
  intro K hK X e p r hpr
  simpa only [attachedModeSeries_eq_multiplier, Bool.false_eq_true, if_false,
    singularEndpointLeading] using
    hT K Unit (attachedCornerMultiplier q X e) hK (attachedCornerMultiplier_bounded q X e)
      (X.state ((P).pairEndpoint e false)) (X.state ((P).pairEndpoint e true)) p r hpr

end
end GinibreProducts.Limits.RetainedGraphIntegral
