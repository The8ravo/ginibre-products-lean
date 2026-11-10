import GinibreProducts.Decorations.EndpointAssignmentCriticalMass
import GinibreProducts.Limits.RetainedEndpointLocalCoefficients
import GinibreProducts.Limits.RetainedGraphLatticeComparison

/-! Leading coefficients and their relative error on the retained diagram's lattice. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits
noncomputable section

variable {D : Type*}

/-- A relative error on each positive factor gives the expected product upper
bound. Zero comparison weights are allowed. -/
theorem prod_le_of_relative_error (s : Finset D) (A B : D → ℝ)
    {ε : ℝ} (_hε : 0 ≤ ε)
    (hA : ∀ i ∈ s, 0 ≤ A i) (_hB : ∀ i ∈ s, 0 ≤ B i)
    (hApprox : ∀ i ∈ s, |A i - B i| ≤ ε * B i) :
    (∏ i ∈ s, A i) ≤ (1 + ε) ^ s.card * ∏ i ∈ s, B i := by
  calc
    _ ≤ ∏ i ∈ s, (1 + ε) * B i := by
      apply Finset.prod_le_prod hA
      intro i hi
      have h := (abs_le.mp (hApprox i hi)).2
      nlinarith
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

/-- The modulus for a fixed finite product is `(1+ε)^E-1`.  In particular it
does not depend on the decoration or on the sizes of its positive weights. -/
theorem abs_prod_sub_prod_le_relative (s : Finset D) (A B : D → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ i ∈ s, 0 ≤ A i) (hB : ∀ i ∈ s, 0 ≤ B i)
    (hApprox : ∀ i ∈ s, |A i - B i| ≤ ε * B i) :
    |(∏ i ∈ s, A i) - ∏ i ∈ s, B i| ≤
      ((1 + ε) ^ s.card - 1) * ∏ i ∈ s, B i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hAs : ∀ j ∈ s, 0 ≤ A j := fun j hj => hA j (Finset.mem_insert_of_mem hj)
    have hBs : ∀ j ∈ s, 0 ≤ B j := fun j hj => hB j (Finset.mem_insert_of_mem hj)
    have hApproxs : ∀ j ∈ s, |A j - B j| ≤ ε * B j :=
      fun j hj => hApprox j (Finset.mem_insert_of_mem hj)
    have hAi := hA i (Finset.mem_insert_self i s)
    have hBi := hB i (Finset.mem_insert_self i s)
    have hErr := ih hAs hBs hApproxs
    have hUpper := prod_le_of_relative_error s A B hε hAs hBs hApproxs
    have hProdA : 0 ≤ ∏ j ∈ s, A j := Finset.prod_nonneg hAs
    have hProdB : 0 ≤ ∏ j ∈ s, B j := Finset.prod_nonneg hBs
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    have hSplit : A i * (∏ j ∈ s, A j) - B i * (∏ j ∈ s, B j) =
        (A i - B i) * (∏ j ∈ s, A j) +
          B i * ((∏ j ∈ s, A j) - ∏ j ∈ s, B j) := by ring
    rw [hSplit]
    calc
      _ ≤ |(A i - B i) * (∏ j ∈ s, A j)| +
          |B i * ((∏ j ∈ s, A j) - ∏ j ∈ s, B j)| := abs_add_le _ _
      _ = |A i - B i| * (∏ j ∈ s, A j) +
          B i * |(∏ j ∈ s, A j) - ∏ j ∈ s, B j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hProdA, abs_of_nonneg hBi]
      _ ≤ (ε * B i) * ((1 + ε) ^ s.card * ∏ j ∈ s, B j) +
          B i * (((1 + ε) ^ s.card - 1) * ∏ j ∈ s, B j) :=
        add_le_add
          (mul_le_mul (hApprox i (Finset.mem_insert_self i s)) hUpper
            hProdA (mul_nonneg hε hBi))
          (mul_le_mul_of_nonneg_left hErr hBi)
      _ = ((1 + ε) ^ (s.card + 1) - 1) * (B i * ∏ j ∈ s, B j) := by
        rw [pow_succ]
        ring

end
end GinibreProducts.Limits

namespace GinibreProducts.Limits.RetainedGraphIntegral
noncomputable section

open Ribbon ActualMapClass RetainedTracePacket EdgeSubdivisionColors Estimates
open GinibreProducts.Series.GradedFiniteProducts CornerFactors

attribute [local instance] Classical.propDecidable

variable {s h K : ℕ} (q : RetainedMapIndex s h)
local notation "A" => representative q
local notation "P" => presentation q
local notation "d" => sideDimensions (representative q)

local instance leadingHalfedgeFintype : Fintype (A).map.Halfedge :=
  (A).map.toMultigraph.dartFintype
local instance leadingActualEdgeFintype : Fintype (A).map.Edge := Fintype.ofFinite _
local instance leadingActualEdgeDecidableEq : DecidableEq (A).map.Edge := Classical.decEq _

/-- The leading expression for a lattice point in the all-singular sector. -/
def endpointLeadingCoefficient (K : ℕ) (n : Fin s → ℕ)
    (m : LiteralSideCounts d n) : ℝ :=
  ∑ X : EndpointAssignment P K,
    (∏ r, markedEndpointLeading q X r (m.val ⟨r, none⟩)) *
      ∏ e : (P).Pair, singularEndpointLeading q X e
        (endpointSideGrade q m (e, false)) (endpointSideGrade q m (e, true))

private theorem prod_marked_mul_attached (X : EndpointAssignment P K) :
    (∏ r, sideFactor K (rho K) (tau K) (retainedCorner q X (diagramMark q r))) *
      (∏ e : (P).Pair, (attachedCornerMultiplier q X e).criticalMass) =
      ∏ p : (P).Pair × Bool, sideFactor K (rho K) (tau K) (retainedCorner q X p) := by
  classical
  let C (p : (P).Pair × Bool) := sideFactor K (rho K) (tau K) (retainedCorner q X p)
  let M := Finset.univ.image (diagramMark q)
  have hM (p : (P).Pair × Bool) : p ∈ M ↔ p ∈ Set.range (diagramMark q) := by
    simp only [M, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
  have hmarked : (∏ r, C (diagramMark q r)) =
      ∏ p : (P).Pair × Bool, if p ∈ M then C p else 1 := by
    rw [Finset.prod_ite_mem_eq, Finset.prod_image (diagramMark_injective q).injOn]
  have hattached : (∏ e : (P).Pair, (attachedCornerMultiplier q X e).criticalMass) =
      ∏ p : (P).Pair × Bool, if p ∈ M then 1 else C p := by
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro e _
    rw [Fintype.prod_bool, attachedCornerMultiplier_mass]
    simp only [hM, C, mul_comm]
  change (∏ r, C (diagramMark q r)) * _ = ∏ p, C p
  rw [hmarked, hattached, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  by_cases hp : p ∈ M <;> simp [hp]

private theorem prod_endpoint_sideWeight {n : Fin s → ℕ} (m : LiteralSideCounts d n) :
    (∏ e : (P).Pair, sideWeight
      (endpointSideGrade q m (e, false) + endpointSideGrade q m (e, true))) =
      ∏ e, markedCornerEdgeWeight (retainedIncidence A) ∅ m e := by
  classical
  apply Fintype.prod_equiv (pairToActualEdge q)
  intro e
  rw [← markedCornerEdgeWeight_sideOrder (retainedIncidence A) (endpointSideIncidence q)
    (endpointSideIncidence_same_edge q)]
  have he (b : Bool) :
      endpointSideIncidence q (pairToActualEdge q e, b) = pairSideCoordinate q (e, b) := by
    change pairSideCoordinate q ((pairToActualEdge q).symm (pairToActualEdge q e), b) = _
    rw [Equiv.symm_apply_apply]
  calc
    _ = sideWeight (markedCornerFreeCount m (pairSideCoordinate q (e, false)) +
          markedCornerFreeCount m (pairSideCoordinate q (e, true))) := rfl
    _ = _ := by simp only [markedCornerEdgeWeight, Finset.notMem_empty, if_false, he]

set_option maxHeartbeats 600000 in
/-- The endpoint-color sum supplies the exact leading mass at every lattice point. -/
theorem endpointLeadingCoefficient_eq (hK : 0 < K) (htyp : q.1.val = 3 * h + s)
    (n : Fin s → ℕ) (m : LiteralSideCounts d n) :
    endpointLeadingCoefficient q K n m =
      retainedLeadingMass K q.1.val s (q.1.val - h) *
        markedCornerGraphTerm d (retainedIncidence A) ∅ n m := by
  classical
  let C (X : EndpointAssignment P K) (p : (P).Pair × Bool) :=
    sideFactor K (rho K) (tau K) (retainedCorner q X p)
  let U (X : EndpointAssignment P K) (r : Fin s) :=
    (exposed K (retainedCorner q X (diagramMark q r)) : ℝ)
  let M (X : EndpointAssignment P K) (e : (P).Pair) :=
    edgeEndpointMass K (X.state ((P).pairEndpoint e false)) *
      edgeEndpointMass K (X.state ((P).pairEndpoint e true))
  let W := bCoefficientPrefactor K ^ q.1.val * markedCornerPrefactor K ^ s *
    markedCornerGraphTerm d (retainedIncidence A) ∅ n m
  have hcard : Fintype.card (P).Pair = q.1.val := by
    simpa only [Nat.card_eq_fintype_card] using presentation_pair_natCard q
  have hMark (X : EndpointAssignment P K) :
      (∏ r, markedEndpointLeading q X r (m.val ⟨r, none⟩)) =
      (∏ r, C X (diagramMark q r)) * (∏ r, U X r) * markedCornerPrefactor K ^ s *
        ∏ r, markedCornerLatticeWeight (m.val ⟨r, none⟩) := by
    simp only [markedEndpointLeading, C, U, markedCornerLatticeWeight, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
  have hEdge (X : EndpointAssignment P K) :
      (∏ e : (P).Pair, singularEndpointLeading q X e
        (endpointSideGrade q m (e, false)) (endpointSideGrade q m (e, true))) =
      (∏ e : (P).Pair, (attachedCornerMultiplier q X e).criticalMass) *
        (∏ e : (P).Pair, M X e) * bCoefficientPrefactor K ^ q.1.val *
        ∏ e, markedCornerEdgeWeight (retainedIncidence A) ∅ m e := by
    rw [← prod_endpoint_sideWeight q m]
    simp only [singularEndpointLeading, M, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, hcard, mul_assoc]
  have hsum :
      (∑ X : EndpointAssignment P K,
        (∏ e : (P).Pair, M X e) * (∏ p : (P).Pair × Bool, C X p) * ∏ r, U X r) =
        (((K : ℝ) + 1) ^ 2 / 2) ^ (2 * h + s) := by
    have hMass (a : EdgeState K) :
        edgeEndpointMass K a = Decorations.endpointCriticalMass K a.sourceColor.val
          (Decorations.outwardSignIndex a.2) := by
      rw [edgeEndpointMass_eq_endpointCriticalMass hK]
      rcases a with ⟨i, b⟩
      cases b <;> rfl
    have hmark (r : Fin s) : (pairSideRows q (diagramMark q r)).val =
        markedPresentationMarks q r := by
      change (pairSideRows q ((pairSideRows q).symm (retainedMark q r))).val = (retainedMark q r).val
      rw [Equiv.apply_symm_apply]
    let f (I : Fintype (P).Pair) : ℝ :=
      letI : Fintype (P).Pair := I
      ∑ X : EndpointAssignment P K,
        (∏ e : (P).Pair, M X e) * (∏ p : (P).Pair × Bool, C X p) * ∏ r, U X r
    have hf : f (Fintype.ofFinite (P).Pair) = f inferInstance :=
      congrArg f (Subsingleton.elim _ _)
    change f inferInstance = _
    rw [← hf]
    simpa only [f, M, C, U, retainedCorner, hmark] using
      Decorations.retained_endpoint_critical_factors_sum hK q htyp (pairSideRows q)
        (edgeEndpointMass K) hMass
  calc
    endpointLeadingCoefficient q K n m =
        ∑ X : EndpointAssignment P K,
          ((∏ e : (P).Pair, M X e) * (∏ p : (P).Pair × Bool, C X p) * ∏ r, U X r) * W := by
      unfold endpointLeadingCoefficient
      apply Finset.sum_congr rfl
      intro X _
      rw [hMark, hEdge]
      have hC := prod_marked_mul_attached q X
      change (∏ r, C X (diagramMark q r)) *
        (∏ e : (P).Pair, (attachedCornerMultiplier q X e).criticalMass) = ∏ p, C X p at hC
      rw [← hC]
      dsimp only [W, markedCornerGraphTerm]
      ring
    _ = _ := by
      rw [← Finset.sum_mul, hsum]
      have hV : q.1.val - h = 2 * h + s := by omega
      have hpow := congrArg (fun v : ℕ => (((K : ℝ) + 1) ^ 2 / 2) ^ v) hV
      dsimp only [W, retainedLeadingMass]
      rw [hpow]
      ring


private theorem exists_product_error (D : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ (1 + ε) ^ D - 1 ≤ η := by
  let f : ℝ → ℝ := fun x => (1 + x) ^ D - 1
  have hc : ContinuousAt f 0 := by dsimp [f]; fun_prop
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hc η hη
  have hd : dist (δ / 2) (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    linarith
  have hdist := h hd
  rw [Real.dist_eq, show f 0 = 0 by simp [f], sub_zero] at hdist
  exact ⟨δ / 2, half_pos hδ, (le_abs_self _).trans hdist.le⟩

set_option maxHeartbeats 900000 in
/-- The relative error is uniform in the product length once every actual
side and every marked corner is in the interior of its face allocation. -/
theorem endpointSectorCoefficient_typical_relative (htyp : q.1.val = 3 * h + s)
    (η : ℝ) (hη : 0 < η) : ∃ L : ℕ, ∀ K : ℕ, 0 < K →
      ∀ n (m : LiteralSideCounts d n), (∀ σ, L ≤ m.val σ) →
      |endpointSectorCoefficient q K ∅ n m - retainedLeadingMass K q.1.val s (q.1.val - h) *
        markedCornerGraphTerm d (retainedIncidence A) ∅ n m| ≤
        η * (retainedLeadingMass K q.1.val s (q.1.val - h) *
          markedCornerGraphTerm d (retainedIncidence A) ∅ n m) := by
  classical
  let I := Fin s ⊕ (P).Pair
  obtain ⟨ε, hε, hmod⟩ := exists_product_error (Fintype.card I) hη
  obtain ⟨T, hT⟩ := attachedSingularCoefficient_relative q ε hε
  obtain ⟨M, hM⟩ := exists_nat_ge (81 / ε)
  refine ⟨max T (max 2 M), ?_⟩
  intro K hK n m hm
  let L := max T (max 2 M)
  let p := endpointSideGrade q m
  let F (X : EndpointAssignment P K) : I → ℝ := Sum.elim
    (fun r => weightedMarkedCorner q X r (m.val ⟨r, none⟩))
    (fun e => bivariateWeightedTerm (rho K) (attachedModeSeries q X false e)
      (p (e, false), p (e, true)))
  let G (X : EndpointAssignment P K) : I → ℝ := Sum.elim
    (fun r => markedEndpointLeading q X r (m.val ⟨r, none⟩))
    (fun e => singularEndpointLeading q X e (p (e, false)) (p (e, true)))
  have hF (X : EndpointAssignment P K) (i : I) : 0 ≤ F X i := by
    cases i with
    | inl r => exact weightedMarkedCorner_nonneg q hK X r _
    | inr e => exact attachedModeCoefficient_nonneg q hK X false e _ _
  have hG (X : EndpointAssignment P K) (i : I) : 0 ≤ G X i := by
    cases i with
    | inl r => exact (markedEndpointLeading_pos q hK X r _).le
    | inr e => exact singularEndpointLeading_nonneg q hK X e _ _
  have hrelative (X : EndpointAssignment P K) (i : I) :
      |F X i - G X i| ≤ ε * G X i := by
    cases i with
    | inl r =>
      let k := m.val ⟨r, none⟩
      have hk : L ≤ k := hm ⟨r, none⟩
      have h2 : 2 ≤ k := ((le_max_left 2 M).trans (le_max_right T _)).trans hk
      have hMk : M ≤ k := ((le_max_right 2 M).trans (le_max_right T _)).trans hk
      have hk0 : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv : 81 / (k : ℝ) ≤ ε := by
        rw [div_le_iff₀ hk0, mul_comm ε (k : ℝ)]
        exact ((div_le_iff₀ hε).mp hM).trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hMk) hε.le)
      exact (weightedMarkedCorner_relative q hK X r k h2).trans
        (mul_le_mul_of_nonneg_right hdiv (hG X (.inl r)))
    | inr e =>
      apply hT hK X e
      apply le_min
      · let i := pairSideCoordinate q (e, false)
        exact (le_max_left T _).trans (hm ⟨i.1, some i.2⟩)
      · let i := pairSideCoordinate q (e, true)
        exact (le_max_left T _).trans (hm ⟨i.1, some i.2⟩)
  have hprod (X : EndpointAssignment P K) :
      |(∏ i : I, F X i) - ∏ i : I, G X i| ≤ η * ∏ i : I, G X i := by
    exact (abs_prod_sub_prod_le_relative Finset.univ (F X) (G X) hε.le
      (fun i _ => hF X i) (fun i _ => hG X i) (fun i _ => hrelative X i)).trans
      (mul_le_mul_of_nonneg_right (by simpa only [Finset.card_univ] using hmod)
        (Finset.prod_nonneg fun i _ => hG X i))
  have hFsum : endpointSectorCoefficient q K ∅ n m = ∑ X : EndpointAssignment P K, ∏ i : I, F X i := by
    unfold endpointSectorCoefficient
    apply Finset.sum_congr rfl
    intro X _
    rw [Fintype.prod_sum_type]
    simp only [F, Finset.notMem_empty, decide_false, Sum.elim_inl, Sum.elim_inr, p]
  have hGsum : endpointLeadingCoefficient q K n m = ∑ X : EndpointAssignment P K, ∏ i : I, G X i := by
    unfold endpointLeadingCoefficient
    apply Finset.sum_congr rfl
    intro X _
    rw [Fintype.prod_sum_type]
    simp only [G, Sum.elim_inl, Sum.elim_inr, p]
  rw [← endpointLeadingCoefficient_eq q hK htyp n m, hFsum, hGsum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ => hprod X)

end
end GinibreProducts.Limits.RetainedGraphIntegral
