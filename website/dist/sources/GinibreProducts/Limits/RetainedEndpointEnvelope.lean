import GinibreProducts.Limits.RetainedEndpointLocalCoefficients
import GinibreProducts.Limits.RetainedGraphLatticeComparison
import GinibreProducts.Decorations.EndpointColorEnvelope
import GinibreProducts.Decorations.CriticalTreeBounds

/-! Uniform coefficient bounds after the retained endpoint color sum. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits.RetainedGraphIntegral
noncomputable section

open Ribbon ActualMapClass RetainedTracePacket EdgeSubdivisionColors Estimates
open GinibreProducts.Decorations PowerSeries CornerFactors

attribute [local instance] Classical.propDecidable

variable {s h K : ℕ} (q : RetainedMapIndex s h)

local notation "A" => representative q
local notation "P" => presentation q
local notation "d" => sideDimensions (representative q)

local instance envelopeHalfedgeFintype : Fintype (A).map.Halfedge :=
  (A).map.toMultigraph.dartFintype
local instance envelopeOrbitFintype : Fintype (P).RotationOrbit := Fintype.ofFinite _
local instance envelopeEdgeFintype : Fintype (A).map.Edge := Fintype.ofFinite _
local instance envelopeEdgeDecidableEq : DecidableEq (A).map.Edge := Classical.decEq _

private def cornerDartOnSide : ((P).Pair × Bool) ≃ (A).map.Halfedge :=
  (pairSideRows q).trans ((markedPresentationOrientation q).cornerStartEquiv.symm.trans
    (P).cornerEquiv)

private theorem cornerDartOnSide_apply (p : ((P).Pair × Bool)) :
    cornerDartOnSide q p = (P).cornerDart (pairSideRows q p).val := rfl

private def markIndicator : (A).map.Halfedge → Bool :=
  (P).markedCornerIndicator (markedPresentationMarks q)

private theorem markIndicator_true (p : ((P).Pair × Bool)) :
    markIndicator q (cornerDartOnSide q p) = true ↔ p ∈ Set.range (diagramMark q) := by
  rw [cornerDartOnSide_apply]
  have h := (P).markedCornerIndicator_startFlag (retainedMark q) (pairSideRows q p)
  change (P).markedCornerIndicator (fun j => (retainedMark q j).val)
    ((P).cornerDart (pairSideRows q p).val) = true ↔
    p ∈ Set.range (diagramMark q)
  rw [h]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    simp only [diagramMark, hj, Equiv.symm_apply_apply]
  · rintro ⟨j, rfl⟩
    exact ⟨j, (Equiv.apply_symm_apply _ _).symm⟩

private def cornerMass (X₀ : EndpointAssignment P K) (p : ((P).Pair × Bool)) : ℝ :=
  sideFactor K (rho K) (tau K) (retainedCorner q X₀ p)

private def cornerGain (X₀ : EndpointAssignment P K) (p : ((P).Pair × Bool)) : ℝ :=
  if p ∈ Set.range (diagramMark q) ∧ (retainedCorner q X₀ p).passage = .monotone then
    ((K : ℝ) + 1)⁻¹ else 1

private theorem cornerMass_nonneg (hK : 0 < K) (X₀ : EndpointAssignment P K) (p : ((P).Pair × Bool)) :
    0 ≤ cornerMass q X₀ p := by
  unfold cornerMass sideFactor
  exact mul_nonneg (pow_nonneg (rho_pos hK).le _) (pow_nonneg (tau_pos hK).le _)

private theorem cornerGain_nonneg (X₀ : EndpointAssignment P K) (p : ((P).Pair × Bool)) :
    0 ≤ cornerGain q X₀ p := by
  unfold cornerGain
  split_ifs <;> positivity

private theorem fromOutward_upper (c : ℕ) (a b : Bool) :
    (fromOutward c a b).passage = .upper ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> simp [fromOutward]

private theorem fromOutward_monotone (c : ℕ) (a b : Bool) :
    (fromOutward c a b).passage = .monotone ↔ a ≠ b := by
  cases a <;> cases b <;> simp [fromOutward]

private theorem cornerMass_gain_bound (hK : 0 < K) (X₀ : EndpointAssignment P K) (p : ((P).Pair × Bool)) :
    let a := cornerDartOnSide q p
    let sign := fun f => !(X₀.state f).2
    cornerMass q X₀ p * cornerGain q X₀ p ≤
      Real.exp 2 * markedCornerSignEnvelope K (markIndicator q a) (sign a) (sign ((P).rotation a)) := by
  let sign := fun f => !(X₀.state f).2
  let a := cornerDartOnSide q p
  let f := (pairSideRows q p).val
  let c := retainedCorner q X₀ p
  have hc : c.color ≤ K := Nat.le_of_lt_succ (X₀.colors ((P).dartVertex f.1)).isLt
  have hU : c.passage = .upper ↔ sign a = true ∧ sign ((P).rotation a) = true := by
    have he := ((P).cornerDart_sign_damping sign f).1
    exact (fromOutward_upper _ _ _).trans (and_comm.trans he.symm)
  have hM : c.passage = .monotone ↔ sign a ≠ sign ((P).rotation a) := by
    have he := ((P).cornerDart_sign_damping sign f).2
    exact (fromOutward_monotone _ _ _).trans ((ne_comm).trans he.symm)
  have hd : exposed K c ≤ K + 1 := by
    unfold exposed
    split <;> omega
  have ht : tau K ^ exposed K c ≤ Real.exp 2 := by
    simpa using tau_pow_le_exp_two_mul (C := 1) hK (by simpa using hd)
  change rho K ^ upperIndicator c * tau K ^ exposed K c * cornerGain q X₀ p ≤ _
  unfold cornerGain markedCornerSignEnvelope
  change _ * (if p ∈ Set.range (diagramMark q) ∧ c.passage = .monotone then
    ((K : ℝ) + 1)⁻¹ else 1) ≤
      Real.exp 2 * ((if sign a = true ∧ sign ((P).rotation a) = true then
        ((K : ℝ) + 1)⁻¹ else 1) * if markIndicator q a = true ∧ sign a ≠ sign ((P).rotation a) then
          ((K : ℝ) + 1)⁻¹ else 1)
  simp only [hM, ← markIndicator_true q p, ← hU, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by split_ifs <;> positivity)
  by_cases hupper : c.passage = .upper
  · simp only [upperIndicator, hupper, pow_one, if_true]
    rw [mul_comm (Real.exp 2)]
    exact mul_le_mul (by simpa only [one_div] using rho_le_inverse_colorCount hK)
      ht (pow_nonneg (tau_pos hK).le _) (by positivity)
  · have hzero : upperIndicator c = 0 := by
      unfold upperIndicator
      split <;> simp_all
    simpa only [hzero, pow_zero, one_mul, if_neg hupper, mul_one] using ht

private theorem cornerProd_bound (hK : 0 < K) (X₀ : EndpointAssignment P K) :
    (∏ p : ((P).Pair × Bool), cornerMass q X₀ p * cornerGain q X₀ p) ≤
      (Real.exp 2) ^ (2 * q.1.val) * ∏ a : (A).map.Halfedge,
        markedCornerSignEnvelope K (markIndicator q a) (!(X₀.state a).2)
          (!(X₀.state ((P).rotation a)).2) := by
  have he : Fintype.card (P).Pair = q.1.val :=
    (Fintype.card_congr (pairToActualEdge q)).trans (edge_card A)
  calc
    _ ≤ ∏ p : ((P).Pair × Bool), Real.exp 2 * markedCornerSignEnvelope K
        (markIndicator q (cornerDartOnSide q p)) (!(X₀.state (cornerDartOnSide q p)).2)
        (!(X₀.state ((P).rotation (cornerDartOnSide q p))).2) :=
      Finset.prod_le_prod (fun p _ => mul_nonneg (cornerMass_nonneg q hK X₀ p)
        (cornerGain_nonneg q X₀ p)) (fun p _ => cornerMass_gain_bound q hK X₀ p)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_bool, he, mul_comm q.1.val 2]
      exact congrArg (fun r : ℝ => Real.exp 2 ^ (2 * q.1.val) * r)
        ((cornerDartOnSide q).prod_comp (fun a : (A).map.Halfedge =>
          markedCornerSignEnvelope K (markIndicator q a) (!(X₀.state a).2)
            (!(X₀.state ((P).rotation a)).2)))

private def unmarkedCornerMass (X₀ : EndpointAssignment P K) (p : ((P).Pair × Bool)) : ℝ :=
  if p ∈ Set.range (diagramMark q) then 1 else cornerMass q X₀ p

private theorem cornerProd_split (X₀ : EndpointAssignment P K) :
    (∏ r, cornerMass q X₀ (diagramMark q r) * cornerGain q X₀ (diagramMark q r)) *
      (∏ e : (P).Pair, unmarkedCornerMass q X₀ (e, false) * unmarkedCornerMass q X₀ (e, true)) =
    ∏ p : ((P).Pair × Bool), cornerMass q X₀ p * cornerGain q X₀ p := by
  classical
  let W := fun p : ((P).Pair × Bool) => cornerMass q X₀ p * cornerGain q X₀ p
  have hm : (∏ r, W (diagramMark q r)) =
      ∏ p : ((P).Pair × Bool), if p ∈ Set.range (diagramMark q) then W p else 1 := by
    calc
      _ = ∏ p : Set.range (diagramMark q), W p.val :=
        Fintype.prod_equiv (Equiv.ofInjective (diagramMark q) (diagramMark_injective q)) _ _
          (fun _ => rfl)
      _ = ∏ p ∈ Finset.univ.filter (fun p => p ∈ Set.range (diagramMark q)), W p :=
        (Finset.prod_subtype _ (by simp) W).symm
      _ = _ := Finset.prod_filter _ _
  have hu : (∏ e : (P).Pair, unmarkedCornerMass q X₀ (e, false) *
      unmarkedCornerMass q X₀ (e, true)) = ∏ p : ((P).Pair × Bool), unmarkedCornerMass q X₀ p := by
    rw [Fintype.prod_prod_type]
    simp only [Fintype.prod_bool, mul_comm]
  change (∏ r, W (diagramMark q r)) * _ = ∏ p : ((P).Pair × Bool), W p
  rw [hm, hu, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  by_cases hp : p ∈ Set.range (diagramMark q)
  · simp only [unmarkedCornerMass, if_pos hp, mul_one]
  · simp only [W, unmarkedCornerMass, cornerGain, hp, false_and, if_false, mul_one, one_mul]

private theorem sideKernelWeight_eq {n : Fin s → ℕ} (J : Finset (A).map.Edge)
    (m : LiteralSideCounts d n) (e : (P).Pair) :
    markedCornerEdgeWeight (retainedIncidence A) J m (pairToActualEdge q e) =
      if pairToActualEdge q e ∈ J then
        sideWeight (endpointSideGrade q m (e, false)) * sideWeight (endpointSideGrade q m (e, true))
      else sideWeight (endpointSideGrade q m (e, false) + endpointSideGrade q m (e, true)) := by
  rw [← markedCornerEdgeWeight_sideOrder (retainedIncidence A) (endpointSideIncidence q)
    (endpointSideIncidence_same_edge q)]
  have hside (b : Bool) : endpointSideIncidence q (pairToActualEdge q e, b) =
      pairSideCoordinate q (e, b) := by
    change pairSideCoordinate q ((pairToActualEdge q).symm (pairToActualEdge q e), b) = _
    rw [Equiv.symm_apply_apply]
  let weight (a b : FreeSide d) :=
    if pairToActualEdge q e ∈ J then
      sideWeight (markedCornerFreeCount m a) * sideWeight (markedCornerFreeCount m b)
    else sideWeight (markedCornerFreeCount m a + markedCornerFreeCount m b)
  change weight (endpointSideIncidence q (pairToActualEdge q e, false))
    (endpointSideIncidence q (pairToActualEdge q e, true)) =
      weight (pairSideCoordinate q (e, false)) (pairSideCoordinate q (e, true))
  exact congrArg₂ weight (hside false) (hside true)

private def pairSignMass (X₀ : EndpointAssignment P K) (e : (P).Pair) : ℝ :=
  ((K : ℝ) + 1)⁻¹ * (endpointSignEnvelope K (!(X₀.state ((P).pairEndpoint e false)).2) *
    endpointSignEnvelope K (!(X₀.state ((P).pairEndpoint e true)).2))

private theorem pairSignMass_nonneg (X₀ : EndpointAssignment P K) (e : (P).Pair) :
    0 ≤ pairSignMass q X₀ e := by
  unfold pairSignMass endpointSignEnvelope
  split_ifs <;> positivity

/-- Every term in a regular-edge sector has a nonnegative coefficient. -/
theorem endpointSectorCoefficient_nonneg (hK : 0 < K)
    (J : Finset (A).map.Edge) (n : Fin s → ℕ) (m : LiteralSideCounts d n) :
    0 ≤ endpointSectorCoefficient q K J n m := by
  unfold endpointSectorCoefficient
  exact Finset.sum_nonneg fun X₀ _ => mul_nonneg
    (Finset.prod_nonneg fun r _ => weightedMarkedCorner_nonneg q hK X₀ r _)
    (Finset.prod_nonneg fun e _ => attachedModeCoefficient_nonneg q hK X₀ _ e _ _)

private def endpointEnvelopeCore : ℝ :=
  (Real.exp 2) ^ 2 * (max 1 (24 * fussPowerBoundConstant 1)) ^ 2 *
    attachedModeCoefficientBoundConstant

private theorem endpointEnvelopeCore_pos : 0 < endpointEnvelopeCore := by
  unfold endpointEnvelopeCore
  exact mul_pos (mul_pos (pow_pos (Real.exp_pos _) _) (pow_pos (lt_of_lt_of_le zero_lt_one
    (le_max_left _ _)) _)) attachedModeCoefficientBoundConstant_pos

set_option maxHeartbeats 1200000 in
private theorem endpointSectorCoefficient_le_core (hK : 0 < K)
    (J : Finset (A).map.Edge) (n : Fin s → ℕ) (m : LiteralSideCounts d n) :
    endpointSectorCoefficient q K J n m ≤ (4 * endpointEnvelopeCore) ^ q.1.val *
      ((K : ℝ) + 1) ^ h * markedCornerGraphTerm d (retainedIncidence A) J n m := by
  classical
  let CE := attachedModeCoefficientBoundConstant
  let CM := 24 * fussPowerBoundConstant 1
  let C₀ := endpointEnvelopeCore
  have hCE : 0 < CE := attachedModeCoefficientBoundConstant_pos
  have hCM : 0 < CM := mul_pos (by norm_num) (fussPowerBoundConstant_pos 1)
  have hC₀ : 0 < C₀ := endpointEnvelopeCore_pos
  let W := markedCornerGraphTerm d (retainedIncidence A) J n m
  have hW : 0 ≤ W := markedCornerGraphTerm_nonneg d (retainedIncidence A) J n m
  have he : Fintype.card (P).Pair = q.1.val :=
    (Fintype.card_congr (pairToActualEdge q)).trans (edge_card A)
  have hs : s ≤ 2 * q.1.val := by
    have hb := Fintype.card_le_of_injective (diagramMark q) (diagramMark_injective q)
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, he, mul_comm q.1.val 2] at hb
    exact hb
  have hcPow : CM ^ s * CE ^ q.1.val * Real.exp 2 ^ (2 * q.1.val) ≤ C₀ ^ q.1.val := by
    have hb : CM ^ s ≤ (max 1 CM) ^ (2 * q.1.val) :=
      (pow_le_pow_left₀ hCM.le (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) hs)
    calc
      _ ≤ max 1 CM ^ (2 * q.1.val) * CE ^ q.1.val * Real.exp 2 ^ (2 * q.1.val) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (pow_nonneg hCE.le _))
          (pow_nonneg (Real.exp_pos _).le _)
      _ = C₀ ^ q.1.val := by
        change _ = ((Real.exp 2) ^ 2 * (max 1 CM) ^ 2 * CE) ^ q.1.val
        simp only [mul_pow, pow_mul]
        ring
  let T (X₀ : EndpointAssignment P K) : ℝ :=
    (∏ r, weightedMarkedCorner q X₀ r (m.val ⟨r, none⟩)) *
      ∏ e : (P).Pair, bivariateWeightedTerm (rho K)
        (attachedModeSeries q X₀ (decide (pairToActualEdge q e ∈ J)) e)
        (endpointSideGrade q m (e, false), endpointSideGrade q m (e, true))
  have hlocal (X₀ : EndpointAssignment P K) :
      T X₀ ≤ (C₀ ^ q.1.val * W) *
        retainedGraphSignEnvelope P K (markIndicator q) (fun a => !(X₀.state a).2) := by
    let U := unmarkedCornerMass q X₀
    let G := fun p : ((P).Pair × Bool) => cornerMass q X₀ p * cornerGain q X₀ p
    let wM := fun r : Fin s => markedCornerLatticeWeight (m.val ⟨r, none⟩)
    let wE := fun e : (P).Pair => markedCornerEdgeWeight (retainedIncidence A) J m (pairToActualEdge q e)
    let S := pairSignMass q X₀
    let D := fun a : (A).map.Halfedge => markedCornerSignEnvelope K (markIndicator q a)
      (!(X₀.state a).2) (!(X₀.state ((P).rotation a)).2)
    have hM (r : Fin s) : weightedMarkedCorner q X₀ r (m.val ⟨r, none⟩) ≤
        CM * G (diagramMark q r) * wM r := by
      have hm : diagramMark q r ∈ Set.range (diagramMark q) := ⟨r, rfl⟩
      simpa only [CM, G, wM, cornerMass, cornerGain, hm, true_and, mul_assoc,
        markedCornerLatticeWeight] using weightedMarkedCorner_bound q hK X₀ r (m.val ⟨r, none⟩)
    have hE (e : (P).Pair) : bivariateWeightedTerm (rho K)
        (attachedModeSeries q X₀ (decide (pairToActualEdge q e ∈ J)) e)
        (endpointSideGrade q m (e, false), endpointSideGrade q m (e, true)) ≤
          CE * (U (e, false) * U (e, true)) * S e * wE e := by
      refine (attachedModeCoefficient_bound q hK X₀ _ e _ _).trans_eq ?_
      have hsign (a : (A).map.Halfedge) :
          (if (X₀.state a).2 then 1 else (K : ℝ) + 1) =
            endpointSignEnvelope K (!(X₀.state a).2) := by
        unfold endpointSignEnvelope
        cases (X₀.state a).2 <;> rfl
      rw [attachedCornerMultiplier_mass, hsign, hsign]
      simp only [wE, U, S, unmarkedCornerMass, cornerMass, pairSignMass, sideKernelWeight_eq,
        decide_eq_true_eq, div_eq_mul_inv]
      ring
    have hW' : (∏ r, wM r) * (∏ e : (P).Pair, wE e) = W := by
      unfold W markedCornerGraphTerm
      exact congrArg (fun r : ℝ => (∏ f : Fin s, wM f) * r)
        ((pairToActualEdge q).prod_comp (fun e : (A).map.Edge =>
          markedCornerEdgeWeight (retainedIncidence A) J m e))
    have hS' : (∏ e : (P).Pair, S e) * (∏ a, D a) =
        retainedGraphSignEnvelope P K (markIndicator q) (fun a => !(X₀.state a).2) :=
      (retainedGraphSignEnvelope_eq_endpoint_corner_prod P K (markIndicator q)
        (fun a : (A).map.Halfedge => !(X₀.state a).2)).symm
    have hSn : 0 ≤ ∏ e : (P).Pair, S e :=
      Finset.prod_nonneg fun e _ => pairSignMass_nonneg q X₀ e
    calc
      T X₀ ≤ (∏ r, CM * G (diagramMark q r) * wM r) *
          ∏ e : (P).Pair, CE * (U (e, false) * U (e, true)) * S e * wE e := by
        apply mul_le_mul
        · exact Finset.prod_le_prod (fun r _ => weightedMarkedCorner_nonneg q hK X₀ r _) (fun r _ => hM r)
        · exact Finset.prod_le_prod (fun e _ => attachedModeCoefficient_nonneg q hK X₀ _ e _ _) (fun e _ => hE e)
        · exact Finset.prod_nonneg fun e _ => attachedModeCoefficient_nonneg q hK X₀ _ e _ _
        · exact Finset.prod_nonneg fun r _ => mul_nonneg (mul_nonneg hCM.le
            (mul_nonneg (cornerMass_nonneg q hK X₀ _) (cornerGain_nonneg q X₀ _)))
            (markedCornerLatticeWeight_nonneg _)
      _ = CM ^ s * CE ^ q.1.val * (∏ p : ((P).Pair × Bool), G p) * (∏ e : (P).Pair, S e) * W := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, he]
        have hparts := cornerProd_split q X₀
        change (∏ r, G (diagramMark q r)) * (∏ e : (P).Pair, U (e, false) * U (e, true)) =
          ∏ p : ((P).Pair × Bool), G p at hparts
        have hUprod : (∏ e : (P).Pair, U (e, false) * U (e, true)) =
            (∏ e : (P).Pair, U (e, false)) * ∏ e : (P).Pair, U (e, true) :=
          Finset.prod_mul_distrib
        rw [hUprod] at hparts
        rw [← hparts, ← hW']
        ring
      _ ≤ CM ^ s * CE ^ q.1.val * ((Real.exp 2) ^ (2 * q.1.val) * ∏ a, D a) *
          (∏ e : (P).Pair, S e) * W :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (cornerProd_bound q hK X₀) (mul_nonneg (pow_nonneg hCM.le _) (pow_nonneg hCE.le _))) hSn) hW
      _ = (CM ^ s * CE ^ q.1.val * Real.exp 2 ^ (2 * q.1.val)) * W *
          ((∏ e : (P).Pair, S e) * (∏ a, D a)) := by ring
      _ ≤ _ := by
        rw [hS']
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcPow hW)
          (retainedGraphSignEnvelope_nonneg P K _ _)
  have hreduce := sum_endpointAssignment_le_colorSum P K (markIndicator q) T
    (mul_nonneg (pow_nonneg hC₀.le _) hW) hlocal
  have hvertex := (A).summed_retainedColorEnvelope_le K
  have hdefect : q.1.val - (q.1.val - h) = h := by
    have hb := Finset.mem_Icc.mp q.1.property
    omega
  rw [hdefect] at hvertex
  change (∑ X₀, T X₀) ≤ _
  calc
    _ ≤ (C₀ ^ q.1.val * W) * (∑ _ : (P).RotationOrbit → Fin (K + 1),
        ∑ sign : (A).map.Halfedge → Bool, retainedGraphSignEnvelope P K (markIndicator q) sign) := hreduce
    _ ≤ (C₀ ^ q.1.val * W) * (4 ^ q.1.val * ((K : ℝ) + 1) ^ h) :=
      mul_le_mul_of_nonneg_left hvertex (mul_nonneg (pow_nonneg hC₀.le _) hW)
    _ = _ := by rw [mul_pow]; ring

/-- The color-summed endpoint coefficient for any regular-edge sector is
bounded by its marked-corner lattice kernel with one constant for all graphs. -/
theorem endpointSectorCoefficient_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {s h K : ℕ} (Q : RetainedMapIndex s h), 0 < K →
      ∀ (J : Finset (representative Q).map.Edge) (n : Fin s → ℕ)
        (m : LiteralSideCounts (sideDimensions (representative Q)) n),
        endpointSectorCoefficient Q K J n m ≤ C ^ Q.1.val * ((K : ℝ) + 1) ^ h *
          markedCornerGraphTerm (sideDimensions (representative Q))
            (retainedIncidence (representative Q)) J n m :=
  ⟨4 * endpointEnvelopeCore, mul_pos (by norm_num) endpointEnvelopeCore_pos,
    fun Q hK J n m => endpointSectorCoefficient_le_core Q hK J n m⟩

end
end GinibreProducts.Limits.RetainedGraphIntegral
