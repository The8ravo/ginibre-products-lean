import GinibreProducts.Ribbon.RetainedTracePacketEquiv
import GinibreProducts.Ribbon.RetainedCornerForestDecoder
import GinibreProducts.Ribbon.RetainedEndpointCorners
import GinibreProducts.Ribbon.EndpointAssignments
import GinibreProducts.Series.ChainCriticalMass
import GinibreProducts.Series.RetainedCornerAbsorption

/-! Exact endpoint-assignment expansion of the actual retained Wick fibre. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option quotPrecheck false
open scoped BigOperators

namespace GinibreProducts.Ribbon.RetainedTracePacket
noncomputable section

open ActualMapClass PowerSeries GinibreProducts.Series.GradedFiniteProducts

attribute [local instance] Classical.propDecidable

local instance endpointReconstructionHalfedgeFintype {s h : ℕ} (q : RetainedMapIndex s h) :
    Fintype (representative q).map.Halfedge :=
  (representative q).map.toMultigraph.dartFintype

local instance endpointReconstructionStartFintype (F : FiniteOrientedRibbon) :
    Fintype F.orientation.StartFlag :=
  Fintype.ofFinite _

variable {s h K : ℕ} (q : RetainedMapIndex s h)

/-- One retained corner precedes each oriented side, whether or not the side
has internal corners. Both copies use the same face label. -/
abbrev DiagramPart :=
  ((presentation q).Pair × Bool) ⊕ ((presentation q).Pair × Bool)

def partLabel : DiagramPart q → Fin s :=
  Sum.elim (sideLabel q ∘ pairSideRows q) (sideLabel q ∘ pairSideRows q)

variable (D : EdgeSubdivisionColors.Plan (presentation q) K)

abbrev DiagramRows :=
  Σ p : (presentation q).Pair × Bool, Option (Fin (D.length p.1 - 1))

def diagramPart : DiagramRows q D → DiagramPart q
  | ⟨p, none⟩ => Sum.inl p
  | ⟨p, some _⟩ => Sum.inr p

def coordinateMark (j : Fin s) : DiagramRows q D :=
  ⟨(pairSideRows q).symm (retainedMark q j), none⟩

variable (hs : 0 < s)

theorem diagramPart_label (a : DiagramRows q D) :
    (frame hs q D).label (diagramRows q D a) = partLabel q (diagramPart q D a) := by
  rcases a with ⟨p, (_ | i)⟩ <;> exact diagramRows_label q D hs p _

theorem coordinateMark_mem_range (a : DiagramRows q D) :
    a ∈ Set.range (coordinateMark q D) ↔
      diagramRows q D a ∈ Set.range (frame hs q D).mark := by
  simp only [Set.mem_range, diagramRows_mark q D hs, coordinateMark,
    Equiv.apply_eq_iff_eq]

def unpointedCornerSeries (a : (ribbon q D).orientation.StartFlag) : PowerSeries ℕ :=
  CornerFactors.sideFactor K X (fussCatalanSeries K) ((levels q D).corner a)

def coordinateSeries : DiagramRows q D → PowerSeries ℕ :=
  pointedFactors (coordinateMark q D) (unpointedCornerSeries q D ∘ diagramRows q D)

theorem coordinateSeries_eq (a : DiagramRows q D) :
    coordinateSeries q D a =
      pointedFactors (frame hs q D).mark (unpointedCornerSeries q D) (diagramRows q D a) := by
  simp only [coordinateSeries, pointedFactors, coordinateMark_mem_range q D hs a,
    Function.comp_apply]
  split_ifs <;> rfl

def planPartSeries (b : DiagramPart q) : PowerSeries ℕ :=
  ∏ a : {a : DiagramRows q D // diagramPart q D a = b}, coordinateSeries q D a.val

private def rowsByPart :
    (Σ b : DiagramPart q, b.elim (fun _ => Unit) (fun p => Fin (D.length p.1 - 1))) ≃
      DiagramRows q D where
  toFun
    | ⟨.inl p, _⟩ => ⟨p, none⟩
    | ⟨.inr p, i⟩ => ⟨p, some i⟩
  invFun
    | ⟨p, none⟩ => ⟨.inl p, ()⟩
    | ⟨p, some i⟩ => ⟨.inr p, i⟩
  left_inv := by rintro ⟨p | p, i⟩ <;> rfl
  right_inv := by rintro ⟨p, _ | i⟩ <;> rfl

private def partRowsEquiv (b : DiagramPart q) :
    b.elim (fun _ => Unit) (fun p => Fin (D.length p.1 - 1)) ≃
      {a : DiagramRows q D // diagramPart q D a = b} :=
  (Equiv.sigmaSubtype b).symm.trans
    ((rowsByPart q D).subtypeEquiv (by rintro ⟨p | p, i⟩ <;> rfl))

theorem planPartSeries_retained (p : (presentation q).Pair × Bool) :
    planPartSeries q D (Sum.inl p) = coordinateSeries q D ⟨p, none⟩ := by
  unfold planPartSeries
  rw [← Fintype.prod_equiv (show Unit ≃ _ from partRowsEquiv q D (.inl p)) (fun _ => coordinateSeries q D ⟨p, none⟩)
    (fun a => coordinateSeries q D a.val) (fun _ => rfl)]
  simp

theorem planPartSeries_internal (p : (presentation q).Pair × Bool) :
    planPartSeries q D (Sum.inr p) =
      ∏ i : Fin (D.length p.1 - 1),
        CornerFactors.sideFactor K X (fussCatalanSeries K)
          (CornerFactors.fromHeights (D.baseHeight p.1 i.val) (D.baseHeight p.1 (i.val + 1))
            (D.baseHeight p.1 (i.val + 2))) := by
  unfold planPartSeries
  symm
  apply Fintype.prod_equiv (show Fin (D.length p.1 - 1) ≃ _ from partRowsEquiv q D (.inr p))
  intro i
  change _ = coordinateSeries q D ⟨p, some i⟩
  have hm : (⟨p, some i⟩ : DiagramRows q D) ∉ Set.range (coordinateMark q D) := by
    rintro ⟨j, hj⟩
    have ht := congrArg (diagramPart q D) hj
    change (Sum.inl ((pairSideRows q).symm (retainedMark q j)) : DiagramPart q) =
      Sum.inr p at ht
    cases ht
  simp only [coordinateSeries, pointedFactors, hm, if_false, Function.comp_apply,
    unpointedCornerSeries, diagramRows_internal]

variable [NeZero K]

/-- The exact forest count for each plan is the convolution of the two
independent internal side products and the retained corner factors. -/
theorem natCard_plan_eq_parts (n : Fin s → ℕ) :
    Nat.card (RetainedCornerForestDecoder.PacketAt (frame hs q D) (levels q D) n) =
      ∑ x : FiberAllocation (partLabel q) n,
        ∏ b : DiagramPart q, coeff (x.val b) (planPartSeries q D b) := by
  let A := frame hs q D
  let e := fiberAllocationCongr (diagramRows q D) (partLabel q ∘ diagramPart q D)
    A.label (diagramPart_label q D hs) n
  unfold planPartSeries
  rw [RetainedCornerForestDecoder.natCard_packetAt,
    ← sum_fiberAllocations_group (diagramPart q D) (partLabel q) n (coordinateSeries q D)]
  apply Fintype.sum_equiv e.symm
  intro m
  refine (prod_coeff_pointedFactors A.mark (Function.LeftInverse.injective A.mark_label)
    (unpointedCornerSeries q D) m.val).symm.trans ?_
  symm
  apply Fintype.prod_equiv (diagramRows q D)
  intro a
  rw [coordinateSeries_eq q D hs]
  rfl

end

noncomputable section

open ActualMapClass PowerSeries EdgeSubdivisionColors
open GinibreProducts.Series.GradedFiniteProducts

attribute [local instance] Classical.propDecidable

local instance endpointKernelHalfedgeFintype {s h : ℕ} (q : RetainedMapIndex s h) :
    Fintype (representative q).map.Halfedge :=
  (representative q).map.toMultigraph.dartFintype

variable {s h K : ℕ} (q : RetainedMapIndex s h)

local notation "P" => presentation q

def diagramMark (j : Fin s) : (P).Pair × Bool :=
  (pairSideRows q).symm (retainedMark q j)

def retainedCorner (A : EndpointAssignment P K) (p : (P).Pair × Bool) :
    CornerFactors.Corner :=
  let a := (pairSideRows q p).val
  CornerFactors.fromOutward (A.colors ((P).dartVertex a.1)).val
    (!(A.state ((P).flagMap.r1 a).1).2) (!(A.state a.1).2)

def retainedSeries (A : EndpointAssignment P K) : (P).Pair × Bool → PowerSeries ℕ :=
  pointedFactors (diagramMark q) fun p =>
    CornerFactors.sideFactor K X (fussCatalanSeries K) (retainedCorner q A p)

def internalSeries (w : PositiveEdgeWord K) : PowerSeries ℕ :=
  ∏ i : Fin (w.1.val - 1),
    CornerFactors.sideFactor K X (fussCatalanSeries K)
      (CornerFactors.fromHeights (w.2.val.extend i.val) (w.2.val.extend (i.val + 1))
        (w.2.val.extend (i.val + 2)))

theorem planPartSeries_eq_retained (D : Plan P K) (p : (P).Pair × Bool) :
    planPartSeries q D (Sum.inl p) = retainedSeries q D.endpointAssignment p := by
  rw [planPartSeries_retained]
  have hm : ((⟨p, none⟩ : DiagramRows q D) ∈ Set.range (coordinateMark q D)) ↔
      p ∈ Set.range (diagramMark q) := by
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, congrArg Sigma.fst hj⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, rfl⟩
  simp only [coordinateSeries, retainedSeries, pointedFactors, hm, Function.comp_apply,
    unpointedCornerSeries, diagramRows_retained, Plan.outwardSign_eq_not_state,
    Plan.endpointAssignment, retainedCorner]

theorem planPartSeries_eq_internal (D : Plan P K) (p : (P).Pair × Bool) :
    planPartSeries q D (Sum.inr p) = internalSeries (D.edgeWord p.1) :=
  planPartSeries_internal q D p

private theorem map_cornerFactor (c : CornerFactors.Corner) :
    PowerSeries.map (Nat.castRingHom ℝ)
      (CornerFactors.sideFactor K X (fussCatalanSeries K) c) =
      CornerFactors.sideFactor K X (fussCatalanSeriesOver ℝ K) c := by
  simp [CornerFactors.sideFactor, fussCatalanSeriesOver]

private theorem state_up (a : EdgeState K) :
    decide (a.sourceColor.val < a.targetColor.val) = a.2 := by
  rcases a with ⟨i, b⟩
  cases b <;> simp [EdgeState.sourceColor, EdgeState.targetColor]

private theorem state_down (a : EdgeState K) :
    decide (a.targetColor.val < a.sourceColor.val) = !a.2 := by
  rcases a with ⟨i, b⟩
  cases b <;> simp [EdgeState.sourceColor, EdgeState.targetColor]

private theorem pathCorner_fromHeights {m : ℕ} {u v : EdgeState K}
    (p : EdgePath K m u v) (i : Fin m) :
    CornerFactors.fromHeights (p.word.val.extend i.val) (p.word.val.extend (i.val + 1))
      (p.word.val.extend (i.val + 2)) =
        edgeTransitionCorner (p.val i.castSucc) (p.val i.succ) := by
  change CornerFactors.fromHeights (p.colors.extend i.castSucc.castSucc.val)
    (p.colors.extend i.castSucc.succ.val) (p.colors.extend i.succ.succ.val) = _
  simp only [ColorChain.Word.extend_fin, EdgePath.colors_castSucc, EdgePath.colors_succ,
    CornerFactors.fromHeights]
  rw [state_up, p.property.2.2 i, state_down, ← p.property.2.2 i]
  rcases p.val i.castSucc with ⟨j, b⟩
  rcases p.val i.succ with ⟨k, c⟩
  cases b <;> cases c <;> rfl

def pathCoeff {u v : EdgeState K} {B : ℕ} (w : BoundedEndpointPath K B u v)
    (x y : ℕ) : ℝ :=
  ((coeff x (internalSeries w.val.val) : ℕ) : ℝ) *
    ((coeff y (internalSeries w.val.val) : ℕ) : ℝ)

private theorem pathCoeff_path {u v : EdgeState K} {B : ℕ} (x y : ℕ)
    (a : Σ m : Fin B, EdgePath K m.val u (reverseEdgeState v)) :
    pathCoeff ((boundedEndpointPathEquiv K B u v).symm a) x y =
      bivariateCoeff x y (edgePathWeight (R := ℝ) a.2) := by
  rcases a with ⟨m, p⟩
  unfold pathCoeff
  rw [boundedEndpointPathEquiv_symm_word, edgePathWeight_eq_sideFactors,
    bivariateCoeff_uMap_mul_vMap]
  have hw :
      PowerSeries.map (Nat.castRingHom ℝ)
        (internalSeries (⟨⟨m.val + 1, Nat.succ_pos _⟩, p.word⟩ : PositiveEdgeWord K)) =
        ∏ i : Fin m.val, CornerFactors.sideFactor K X (fussCatalanSeriesOver ℝ K)
          (edgeTransitionCorner (p.val i.castSucc) (p.val i.succ)) := by
    unfold internalSeries
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_cornerFactor, pathCorner_fromHeights p i]
  rw [← hw, PowerSeries.coeff_map, PowerSeries.coeff_map]; rfl

theorem sum_pathCoeff_eq_kernel (B x y : ℕ) (u v : EdgeState K)
    (hB : (K + K) * (x + 1) ≤ B) :
    (∑ w : BoundedEndpointPath K B u v, pathCoeff w x y) =
      bivariateCoeff x y (edgeKernel (R := ℝ) K u v) := by
  rw [← sum_boundedEndpointPath_eq_edgeKernel K B x y u v hB]
  apply Finset.sum_congr rfl
  intro w _
  simpa only [Equiv.symm_apply_apply] using
    pathCoeff_path x y (boundedEndpointPathEquiv K B u v w)

variable [NeZero K]
variable (hs : 0 < s) (n : Fin s → ℕ)

/-- Finite face allocation of the two chain sides and retained corners. -/
abbrev FaceAllocation := FiberAllocation (partLabel q) n

def cornerCoefficient (A : EndpointAssignment P K) (x : FaceAllocation q n) : ℝ :=
  ∏ p : (P).Pair × Bool, ((coeff (x.val (Sum.inl p)) (retainedSeries q A p) : ℕ) : ℝ)

def endpointDiagramCount : ℝ :=
  ∑ A : EndpointAssignment P K, ∑ x : FaceAllocation q n,
    cornerCoefficient q n A x *
      ∏ e : (P).Pair,
        bivariateCoeff (x.val (Sum.inr (e, false))) (x.val (Sum.inr (e, true)))
          (edgeKernel K (A.state ((P).pairEndpoint e false)) (A.state ((P).pairEndpoint e true)))

private abbrev Forests (D : Plan P K) :=
  RetainedCornerForestDecoder.PacketAt (frame hs q D) (levels q D) n

private theorem natCard_fibre_eq_bounded (hK : 0 < K) (hn : ∀ j, 0 < n j) (B : ℕ)
    (hB : ∀ Pkt : PacketAt hs q K n, ∀ e, Pkt.val.plan.length e - 1 < B) :
    Nat.card (TraceRetainedClassFibre.Fibre hs hK hn q) =
      ∑ D : Plan.BoundedPlan P K B, Nat.card (Forests q hs n D.val) := by
  letI := TraceRetainedClassFibre.finite_packetAt hs hK hn q
  let equiv : PacketAt hs q K n ≃
      Σ D : Plan.BoundedPlan P K B, Forests q hs n D.val :=
    { toFun := fun pkt => ⟨⟨pkt.val.plan, hB pkt⟩, ⟨pkt.val.forests, pkt.property⟩⟩
      invFun := fun x => ⟨⟨x.1.val, x.2.val⟩, x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr ((TraceRetainedClassFibre.fibreEquivPacketAt hs hK hn q).trans equiv),
    Nat.card_sigma]

private theorem forestCount_eq_boundedPaths (A : EndpointAssignment P K) (B : ℕ)
    (W : A.BoundedPaths B) :
    (Nat.card (Forests q hs n (Plan.ofEndpointPaths A (fun e => (W e).val))) : ℝ) =
      ∑ x : FaceAllocation q n, cornerCoefficient q n A x *
        ∏ e : (P).Pair,
          pathCoeff (W e) (x.val (Sum.inr (e, false))) (x.val (Sum.inr (e, true))) := by
  rw [natCard_plan_eq_parts, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.prod_sum_type, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
  simp only [planPartSeries_eq_retained,
    Plan.ofEndpointPaths_endpointAssignment, planPartSeries_eq_internal,
    Plan.ofEndpointPaths_edgeWord]
  apply congrArg (fun w => cornerCoefficient q n A x * w)
  rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, pathCoeff]
  apply Finset.prod_congr rfl
  intro e _
  exact mul_comm _ _

/-- The actual matching count equals the finite endpoint-assignment formula
of the manuscript. Each bivariate coefficient keeps its two side variables,
even when both sides have the same face label. -/
theorem natCard_fibre_eq_endpointDiagramCount (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    (Nat.card (TraceRetainedClassFibre.Fibre hs hK hn q) : ℝ) =
      endpointDiagramCount (K := K) q n := by
  letI := TraceRetainedClassFibre.finite_packetAt hs hK hn q
  obtain ⟨B₀, hB₀⟩ := Plan.exists_transition_bound
    (fun pkt : PacketAt hs q K n => pkt.val.plan)
  let B := B₀ + (K + K) * ((∑ j, n j) + 1)
  have hb (x : FaceAllocation q n) (e : (P).Pair) :
      (K + K) * (x.val (Sum.inr (e, false)) + 1) ≤ B := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_add_left _ _)
    apply Nat.succ_le_succ
    calc
      _ ≤ n (partLabel q (Sum.inr (e, false))) := fiberAllocation_le _ _ x _
      _ ≤ _ := Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ _)
  rw [natCard_fibre_eq_bounded q hs n hK hn B
      (fun D e => (hB₀ D e).trans_le (Nat.le_add_right _ _)), Nat.cast_sum]
  calc
    _ = ∑ A : EndpointAssignment P K, ∑ W : A.BoundedPaths B,
        (Nat.card (Forests q hs n (Plan.ofEndpointPaths A (fun e => (W e).val))) : ℝ) := by
      rw [← Fintype.sum_sigma']
      let E : Plan.BoundedPlan P K B ≃ Σ A : EndpointAssignment P K, A.BoundedPaths B :=
        Plan.equivEndpointAssignmentsBounded B
      apply Fintype.sum_equiv E
      intro D
      exact congrArg (fun D : Plan.BoundedPlan P K B => (Nat.card (Forests q hs n D.val) : ℝ))
        (E.symm_apply_apply D).symm
    _ = _ := by
      unfold endpointDiagramCount
      apply Finset.sum_congr rfl
      intro A _
      simp_rw [forestCount_eq_boundedPaths q hs n A B]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum]
      apply congrArg (fun z => cornerCoefficient q n A x * z)
      let w (e : (P).Pair) (path : BoundedEndpointPath K B
          (A.state ((P).pairEndpoint e false)) (A.state ((P).pairEndpoint e true))) : ℝ :=
        pathCoeff path (x.val (Sum.inr (e, false))) (x.val (Sum.inr (e, true)))
      calc
        _ = ∏ e : (P).Pair, ∑ path, w e path := (Fintype.prod_sum w).symm
        _ = _ := by
          apply Finset.prod_congr rfl
          intro e _
          exact sum_pathCoeff_eq_kernel B _ _ _ _ (hb x e)

include hs in
/-- The endpoint expansion counts the entire nonnegative-defect sector. -/
theorem connectedGraphDefectCount_eq_sum_endpointDiagramCounts
    (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    (GinibreProducts.Ribbon.connectedGraphDefectCount K n (h : ℤ) : ℝ) =
      ∑ q : RetainedMapIndex s h, endpointDiagramCount (K := K) q n := by
  rw [TraceRetainedClassFibre.connectedGraphDefectCount_eq_sum_classFibres hs hK hn, Nat.cast_sum]
  exact Finset.sum_congr rfl fun q _ => natCard_fibre_eq_endpointDiagramCount q hs n hK hn

end

/-! The exact endpoint diagram coefficient with every mark kept separate. -/

noncomputable section
attribute [local instance] Classical.propDecidable

open ActualMapClass EdgeSubdivisionColors PowerSeries
open GinibreProducts.Series.GradedFiniteProducts

variable {s h K : ℕ} (q : RetainedMapIndex s h)
local notation "P" => presentation q

local instance endpointAbsorbHalfedgeFintype :
    Fintype (representative q).map.Halfedge :=
  (representative q).map.toMultigraph.dartFintype

def endpointSideLabel : (P).Pair × Bool → Fin s :=
  sideLabel q ∘ pairSideRows q

@[simp] theorem endpointSideLabel_diagramMark (r : Fin s) :
    endpointSideLabel q (diagramMark q r) = r := by
  unfold endpointSideLabel diagramMark
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  exact faceLabels_mark q r

theorem diagramMark_injective : Function.Injective (diagramMark q) :=
  Function.LeftInverse.injective (endpointSideLabel_diagramMark q)

def endpointCornerSeries (A : EndpointAssignment P K) (p : (P).Pair × Bool) : PowerSeries ℝ :=
  PowerSeries.map (Nat.castRingHom ℝ) (retainedSeries q A p)

def endpointEdgeSeries (A : EndpointAssignment P K) (e : (P).Pair) : BivariateSeries ℝ :=
  edgeKernel K (A.state ((P).pairEndpoint e false)) (A.state ((P).pairEndpoint e true))

def attachedEndpointEdgeSeries (A : EndpointAssignment P K) (e : (P).Pair) : BivariateSeries ℝ :=
  absorbedEdgeKernel (diagramMark q) (endpointCornerSeries q A) (endpointEdgeSeries q A) e

variable (n : Fin s → ℕ)

/-- A face allocation has one explicit marked-corner degree and independent
degrees for each actual strip side. -/
abbrev MarkedSideAllocation :=
  FiberAllocation (Sum.elim id (endpointSideLabel q)) n

def absorbedEndpointDiagramCount : ℝ :=
  ∑ A : EndpointAssignment P K, ∑ m : MarkedSideAllocation q n,
    (∏ r, coeff (m.val (.inl r)) (endpointCornerSeries q A (diagramMark q r))) *
      ∏ e : (P).Pair, bivariateCoeff (m.val (.inr (e, false))) (m.val (.inr (e, true)))
        (attachedEndpointEdgeSeries q A e)

theorem endpointDiagramCount_eq_absorbed :
    endpointDiagramCount (K := K) q n = absorbedEndpointDiagramCount (K := K) q n := by
  classical
  unfold endpointDiagramCount absorbedEndpointDiagramCount
  apply Finset.sum_congr rfl
  intro A _
  have hlabel : retainedAllocationLabel (diagramMark q) (endpointSideLabel q) =
      Sum.elim id (endpointSideLabel q) := by
    funext p
    cases p <;> simp [retainedAllocationLabel, endpointSideLabel_diagramMark]
  have hh := sum_absorb_retainedCorners (diagramMark q) (diagramMark_injective q)
    (endpointSideLabel q) n (endpointCornerSeries q A) (endpointEdgeSeries q A)
  rw [hlabel] at hh
  simp only [partLabel, endpointSideLabel, cornerCoefficient, endpointCornerSeries,
    PowerSeries.coeff_map, Nat.coe_castRingHom, endpointEdgeSeries, attachedEndpointEdgeSeries] at hh ⊢
  convert hh using 1 <;> congr

end
end GinibreProducts.Ribbon.RetainedTracePacket
