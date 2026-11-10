import GinibreProducts.Ribbon.AnnulusEndpointCharts
import GinibreProducts.Ribbon.EndpointCornerAdmissibility

/-! Exact endpoint coefficients for the one- and two-vertex annular diagrams. -/

set_option autoImplicit false
open scoped BigOperators Matrix

namespace GinibreProducts.Ribbon.RetainedTracePacket
noncomputable section

open ActualMapClass EdgeSubdivisionColors PowerSeries CornerFactors
open GinibreProducts.Series.GradedFiniteProducts

private theorem edgeTransitionCorner_reverse {K : ℕ} {s t : EdgeState K}
    (h : s.targetColor = t.sourceColor) :
    edgeTransitionCorner (reverseEdgeState t) (reverseEdgeState s) = edgeTransitionCorner s t := by
  unfold edgeTransitionCorner
  rw [EdgeState.targetColor_reverse, ← h]
  rcases s with ⟨i, a⟩
  rcases t with ⟨j, b⟩
  cases a <;> cases b <;> rfl

private theorem reverse_twice {K : ℕ} (a : EdgeState K) :
    reverseEdgeState (reverseEdgeState a) = a := by
  rcases a with ⟨i, b⟩
  simp [reverseEdgeState]

variable {K : ℕ} (q : RetainedMapIndex 2 0)

local instance loopEndpointTraceHalfedgeFintype : Fintype (representative q).map.Halfedge :=
  (representative q).map.toMultigraph.dartFintype

local notation "P" => presentation q

set_option maxHeartbeats 900000 in
theorem loopEndpointCount_eq_trace (C : LoopEndpointChart q) (n : Fin 2 → ℕ) :
    endpointDiagramCount (K := K) q n =
      bivariateCoeff (n 0) (n 1) (Matrix.trace
        ((1 - edgeTransfer (R := ℝ) K)⁻¹ *
          matrixEulerV ((X : BivariateSeries ℝ) • matrixCoeffDerivative (edgeTransfer K)))) := by
  classical
  let M : Matrix (EdgeState K) (EdgeState K) (BivariateSeries ℝ) :=
    (1 - edgeTransfer K)⁻¹
  let U : Matrix (EdgeState K) (EdgeState K) (BivariateSeries ℝ) :=
    matrixEulerV ((X : BivariateSeries ℝ) • matrixCoeffDerivative (edgeTransfer K))
  let E : EndpointAssignment P K ≃ CycleStateJoin K :=
    (EndpointAssignment.equivStatesOn P K C.darts Bool.not C.rotation_eq).trans
      (loopCycleStateJoinEquiv K)
  let f (A : EndpointAssignment P K) (b : Bool) := A.state (C.darts.symm b)
  have hAt (A : EndpointAssignment P K) (d : (representative q).map.Halfedge) :
      A.state d = f A (C.darts d) := by simp [f]
  have hJoin (A : EndpointAssignment P K) :
      (E A).val = (reverseEdgeState (f A true), f A false) := rfl
  have hCompatible (A : EndpointAssignment P K) :
      (reverseEdgeState (f A true)).targetColor = (f A false).sourceColor :=
    (E A).property
  let e₀ : (P).Pair := C.edges.symm PUnit.unit
  letI : Subsingleton (P).Pair := C.edges.injective.subsingleton
  have hmark (p : (P).Pair × Bool) : p ∈ Set.range (diagramMark q) := by
    have hlabel : Function.Injective (endpointSideLabel q) := by
      rintro ⟨e, a⟩ ⟨e', b⟩ h
      have he : e' = e := Subsingleton.elim _ _
      subst e'
      exact Prod.ext rfl ((C.sides e).injective (finTwoEquiv.symm.injective
        (by simpa only [C.side_label] using h)))
    exact ⟨endpointSideLabel q p, hlabel (endpointSideLabel_diagramMark q _)⟩
  have hCorner (A : EndpointAssignment P K) (p : (P).Pair × Bool) :
      retainedCorner q A p = edgeTransitionCorner (E A).val.1 (E A).val.2 := by
    let a := (pairSideRows q p).val
    have hturn : retainedCorner q A p =
        edgeTransitionCorner (reverseEdgeState (A.state ((P).flagMap.r1 a).1))
          (A.state a.1) := by
      change fromOutward (A.colors ((P).dartVertex a.1)).val
        (!(A.state ((P).flagMap.r1 a).1).2) (!(A.state a.1).2) = _
      rw [edgeTransitionCorner_reverse_left, A.source_eq, (P).dartVertex_flag_r1]
    rw [hturn, hAt A _, hAt A _, C.corner_darts, hJoin]
    cases C.darts (pairSideRows q p).val.1
    · rfl
    · simpa only [reverse_twice, Bool.not_true] using edgeTransitionCorner_reverse (hCompatible A)
  have hKernel (A : EndpointAssignment P K) (e : (P).Pair) :
      endpointEdgeSeries q A e = M (E A).val.2 (E A).val.1 := by
    rw [endpointEdgeSeries, hAt A _, hAt A _, C.edge_darts, hJoin]
    cases C.darts ((P).pairEndpoint e false)
    · rfl
    · exact edgeKernel_symm K _ _
  have hUzero (s t : EdgeState K) (h : s.targetColor ≠ t.sourceColor) : U s t = 0 := by
    change matrixEulerV ((X : BivariateSeries ℝ) • matrixCoeffDerivative (edgeTransfer K)) s t = 0
    rw [edgeTransfer_eulerUV_eq, if_neg h]
  have hProduct (A : EndpointAssignment P K) :
      (∏ e : (P).Pair,
        (bivariateUMap (endpointCornerSeries q A (e, (C.sides e).symm false)) *
          bivariateVMap (endpointCornerSeries q A (e, (C.sides e).symm true))) *
            endpointEdgeSeries q A e) = M (E A).val.2 (E A).val.1 * U (E A).val.1 (E A).val.2 := by
    rw [Fintype.prod_subsingleton _ e₀, hKernel]
    simp only [endpointCornerSeries_eq_pointed_real, hmark, if_true, hCorner, U,
      edgeTransfer_eulerUV_eq, (E A).property]
    ac_rfl
  change _ = bivariateCoeff (n 0) (n 1) (M * U).trace
  rw [trace_mul_cycleStateJoin M U hUzero]
  simp only [bivariateCoeff, map_sum]
  unfold endpointDiagramCount
  apply Fintype.sum_equiv E
  intro A
  have hCoeff := sum_twoFaceCoefficients (endpointSideLabel q) finTwoEquiv.symm
    C.sides (fun p => (C.side_label p).symm) n (endpointCornerSeries q A)
      (endpointEdgeSeries q A) (fun e x y =>
        bivariateCoeff_edgeKernel_swap K x y (A.state ((P).pairEndpoint e false))
          (A.state ((P).pairEndpoint e true)))
  have hFalse : finTwoEquiv.symm false = (0 : Fin 2) := rfl
  have hTrue : finTwoEquiv.symm true = (1 : Fin 2) := rfl
  rw [hFalse, hTrue, hProduct A] at hCoeff
  simp only [partLabel, endpointSideLabel, cornerCoefficient, endpointCornerSeries,
    PowerSeries.coeff_map, Nat.coe_castRingHom, endpointEdgeSeries, bivariateCoeff] at hCoeff ⊢
  convert hCoeff using 1
  all_goals congr

end
end GinibreProducts.Ribbon.RetainedTracePacket

set_option maxHeartbeats 1000000

namespace GinibreProducts.Ribbon.RetainedTracePacket
noncomputable section

open ActualMapClass EdgeSubdivisionColors EndpointAssignment PowerSeries CornerFactors
open GinibreProducts.Series.GradedFiniteProducts
attribute [local instance] Classical.propDecidable

variable {K : ℕ} (q : RetainedMapIndex 2 0) {relative : Bool}

local instance twoVertexEndpointEvalHalfedgeFintype : Fintype (representative q).map.Halfedge :=
  (representative q).map.toMultigraph.dartFintype

local notation "P" => presentation q
local notation "S" => EdgeState K

private def annulusState (C : TwoVertexEndpointChart q relative)
    (A : EndpointAssignment (P) K) (i : Bool × Bool) : S :=
  A.state (C.darts.symm i)

private theorem annulusState_eq (C : TwoVertexEndpointChart q relative)
    (A : EndpointAssignment (P) K) (d : (representative q).map.Halfedge) (i : Bool × Bool)
    (hd : C.darts d = i) : A.state d = annulusState q C A i := by
  rw [← hd]
  simp [annulusState]

private theorem annulusState_color (C : TwoVertexEndpointChart q relative)
    (A : EndpointAssignment (P) K) (v : Bool) :
    (annulusState q C A (v, true)).sourceColor = (annulusState q C A (v, false)).sourceColor :=
  ((equivStatesOn (P) K C.darts (fun i => (i.1, !i.2)) C.rotation_eq) A).property (v, true)

private def annulusJoin (C : TwoVertexEndpointChart q relative)
    (A : EndpointAssignment (P) K) (v : Bool) : CycleStateJoin K :=
  ⟨(reverseEdgeState (annulusState q C A (v, true)), annulusState q C A (v, false)), by
    rw [EdgeState.targetColor_reverse]
    exact annulusState_color q C A v⟩

private theorem annulusCorner_eq (C : TwoVertexEndpointChart q relative)
    (A : EndpointAssignment (P) K) (e : (P).Pair) (b : Bool) :
    let v := Bool.xor (C.edges e) (b && relative)
    retainedCorner q A (e, (C.sides e).symm b) =
      edgeTransitionCorner (annulusJoin q C A v).val.1 (annulusJoin q C A v).val.2 := by
  let a := (pairSideRows q (e, (C.sides e).symm b)).val
  let v := Bool.xor (C.edges e) (b && relative)
  obtain ⟨hout, hin⟩ := C.corner_darts e b
  change fromOutward (A.colors ((P).dartVertex a.1)).val
      (!(A.state ((P).flagMap.r1 a).1).2) (!(A.state a.1).2) =
    edgeTransitionCorner (reverseEdgeState (annulusState q C A (v, true)))
      (annulusState q C A (v, false))
  rw [← A.source_eq a.1, annulusState_eq q C A _ _ hout, annulusState_eq q C A _ _ hin,
    edgeTransitionCorner_reverse_left]
  dsimp only [v]
  cases h : b && relative
  · simp only [Bool.not_false]
    rw [annulusState_color q C A (Bool.xor (C.edges e) false)]
  · simp only [Bool.not_true]
    exact fromOutward_symm _ _ _

private theorem annulusEdge_eq (C : TwoVertexEndpointChart q relative)
    (A : EndpointAssignment (P) K) (e : (P).Pair) :
    endpointEdgeSeries q A e =
      ((1 - edgeTransfer (R := ℝ) K)⁻¹ : Matrix S S (BivariateSeries ℝ))
        (annulusJoin q C A (C.edges e)).val.2 (annulusJoin q C A (!(C.edges e))).val.1 := by
  unfold endpointEdgeSeries
  rcases C.edge_darts e with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · rw [annulusState_eq q C A _ _ h₀, annulusState_eq q C A _ _ h₁]
    rfl
  · rw [edgeKernel_symm, annulusState_eq q C A _ _ h₀, annulusState_eq q C A _ _ h₁]
    rfl

private theorem annulusSide_mem_mark (C : TwoVertexEndpointChart q relative)
    (e : (P).Pair) (b : Bool) :
    (e, (C.sides e).symm b) ∈ Set.range (diagramMark q) ↔
      Bool.xor (C.edges e) (b && relative) = b := by
  let p := (e, (C.sides e).symm b)
  have hl : endpointSideLabel q p = finTwoEquiv.symm b := by
    simpa only [p, Equiv.apply_symm_apply] using C.side_label p
  have hm : p ∈ Set.range (diagramMark q) ↔ diagramMark q (finTwoEquiv.symm b) = p := by
    constructor
    · rintro ⟨r, hr⟩
      have heq : r = finTwoEquiv.symm b := by
        rw [← endpointSideLabel_diagramMark q r, hr, hl]
      rwa [heq] at hr
    · exact fun hr => ⟨_, hr⟩
  have coord_eq (i b : Bool) :
      (C.edges.symm i, (C.sides (C.edges.symm i)).symm b) = (e, (C.sides e).symm b) ↔
        i = C.edges e := by
    constructor
    · intro hp
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        congrArg (C.edges ∘ Prod.fst) hp
    · rintro rfl
      simp
  rw [show (e, (C.sides e).symm b) = p from rfl, hm]
  cases b
  · change diagramMark q 0 = (e, (C.sides e).symm false) ↔ _
    rw [C.mark_zero, coord_eq]
    cases relative <;> cases h : C.edges e <;> decide
  · change diagramMark q 1 = (e, (C.sides e).symm true) ↔ _
    rw [C.mark_one, coord_eq]
    cases relative <;> cases h : C.edges e <;> decide

/-- After orienting the side variables by face, the local product depends
on the retained vertices and edges, not on the relative face orientation. -/
private theorem annulusProduct_eq (C : TwoVertexEndpointChart q relative)
    (A : EndpointAssignment (P) K) :
    let T : Matrix S S (BivariateSeries ℝ) := edgeTransfer K
    let M := (1 - T)⁻¹
    let U := (X : BivariateSeries ℝ) • matrixCoeffDerivative T
    let V := matrixEulerV T
    let p := annulusJoin q C A false
    let r := annulusJoin q C A true
    (∏ e, (bivariateUMap (endpointCornerSeries q A (e, (C.sides e).symm false)) *
      bivariateVMap (endpointCornerSeries q A (e, (C.sides e).symm true))) *
      endpointEdgeSeries q A e) =
      M p.val.2 r.val.1 * V r.val.1 r.val.2 * M r.val.2 p.val.1 * U p.val.1 p.val.2 := by
  let T : Matrix S S (BivariateSeries ℝ) := edgeTransfer K
  let M := (1 - T)⁻¹
  let U := (X : BivariateSeries ℝ) • matrixCoeffDerivative T
  let V := matrixEulerV T
  let j := annulusJoin q C A
  let c (i : Bool) :=
    sideFactor K X (fussCatalanSeriesOver ℝ K) (edgeTransitionCorner (j i).val.1 (j i).val.2)
  let u (i : Bool) := bivariateUMap (if i = false then X * derivative ℝ (c i) else c i)
  let v (i : Bool) := bivariateVMap (if i = true then X * derivative ℝ (c i) else c i)
  let w (i : Bool) := M (j i).val.2 (j (!i)).val.1
  have hu : u false * v false = U (j false).val.1 (j false).val.2 := by
    dsimp only [U, T]
    rw [edgeTransfer_eulerU_eq, if_pos (j false).property]
    simp [u, v, c]
  have hv : u true * v true = V (j true).val.1 (j true).val.2 := by
    dsimp only [V, T]
    rw [edgeTransfer_eulerV_eq, if_pos (j true).property]
    simp [u, v, c]
  have hc (e : (P).Pair) (b : Bool) :
      endpointCornerSeries q A (e, (C.sides e).symm b) =
        let i := Bool.xor (C.edges e) (b && relative)
        if i = b then X * derivative ℝ (c i) else c i := by
    rw [endpointCornerSeries_eq_pointed_real]
    simp only [annulusSide_mem_mark q C e b, annulusCorner_eq q C A e b]
    rfl
  have hprod :
      (∏ e, (bivariateUMap (endpointCornerSeries q A (e, (C.sides e).symm false)) *
        bivariateVMap (endpointCornerSeries q A (e, (C.sides e).symm true))) *
        endpointEdgeSeries q A e) = ∏ i : Bool, (u i * v (Bool.xor i relative)) * w i := by
    apply Fintype.prod_equiv C.edges
    intro e
    rw [hc e false, hc e true, annulusEdge_eq q C A e]
    simp [u, v, w, M, T, j]
  change _ = M (j false).val.2 (j true).val.1 * V (j true).val.1 (j true).val.2 *
    M (j true).val.2 (j false).val.1 * U (j false).val.1 (j false).val.2
  rw [hprod, ← hu, ← hv]
  change _ = w false * (u true * v true) * w true * (u false * v false)
  cases relative <;> simp <;> ring

/-- The exact two-vertex annular endpoint count is a coefficient of the
transfer trace with one insertion at each retained mark. -/
theorem twoVertexEndpointCount_eq_trace (C : TwoVertexEndpointChart q relative)
    (n : Fin 2 → ℕ) :
    let T : Matrix S S (BivariateSeries ℝ) := edgeTransfer K
    let M := (1 - T)⁻¹
    endpointDiagramCount (K := K) q n =
      bivariateCoeff (n 0) (n 1)
        (M * matrixEulerV T * M * ((X : BivariateSeries ℝ) • matrixCoeffDerivative T)).trace := by
  classical
  let T : Matrix S S (BivariateSeries ℝ) := edgeTransfer K
  let M := (1 - T)⁻¹
  let U := (X : BivariateSeries ℝ) • matrixCoeffDerivative T
  let V := matrixEulerV T
  let F (A : EndpointAssignment (P) K) :=
    ∏ e, (bivariateUMap (endpointCornerSeries q A (e, (C.sides e).symm false)) *
      bivariateVMap (endpointCornerSeries q A (e, (C.sides e).symm true))) * endpointEdgeSeries q A e
  have hcoef (A : EndpointAssignment (P) K) :
      (∑ g : FaceAllocation q n, cornerCoefficient q n A g *
        ∏ e : (P).Pair,
          bivariateCoeff (g.val (.inr (e,false))) (g.val (.inr (e,true))) (endpointEdgeSeries q A e)) =
        bivariateCoeff (n 0) (n 1) (F A) := by
    have hh := sum_twoFaceCoefficients (endpointSideLabel q) finTwoEquiv.symm C.sides
      (fun p => (C.side_label p).symm) n (endpointCornerSeries q A) (endpointEdgeSeries q A)
      (fun e a b => bivariateCoeff_edgeKernel_swap K a b _ _)
    rw [show finTwoEquiv.symm false = (0 : Fin 2) from rfl,
      show finTwoEquiv.symm true = (1 : Fin 2) from rfl] at hh
    simp only [partLabel, endpointSideLabel, cornerCoefficient, endpointCornerSeries,
      PowerSeries.coeff_map, Nat.coe_castRingHom, F] at hh ⊢
    convert hh using 1
    congr
  change _ = bivariateCoeff (n 0) (n 1) (M * V * M * U).trace
  change (∑ A : EndpointAssignment (P) K, ∑ g : FaceAllocation q n, cornerCoefficient q n A g *
      ∏ e : (P).Pair, bivariateCoeff (g.val (.inr (e,false))) (g.val (.inr (e,true)))
        (endpointEdgeSeries q A e)) = _
  simp_rw [hcoef]
  have hU (s t : S) (h : s.targetColor ≠ t.sourceColor) : U s t = 0 := by
    dsimp only [U, T]
    rw [edgeTransfer_eulerU_eq, if_neg h]
  have hV (s t : S) (h : s.targetColor ≠ t.sourceColor) : V s t = 0 := by
    dsimp only [V, T]
    rw [edgeTransfer_eulerV_eq, if_neg h]
  let e := (equivStatesOn (P) K C.darts (fun i => (i.1, !i.2)) C.rotation_eq).trans
    (twoVertexCycleStateJoinEquiv K)
  let f (p r : CycleStateJoin K) :=
    M p.val.2 r.val.1 * V r.val.1 r.val.2 * M r.val.2 p.val.1 * U p.val.1 p.val.2
  have hsum : (∑ A, F A) = (M * V * M * U).trace := calc
    _ = ∑ x : CycleStateJoin K × CycleStateJoin K, f x.1 x.2 := by
      apply Fintype.sum_equiv e
      intro A
      exact annulusProduct_eq q C A
    _ = _ := (Fintype.sum_prod_type _).trans (trace_mul_cycleStateJoin_pair M U V hU hV).symm
  simp only [bivariateCoeff, ← map_sum, hsum]

end
end GinibreProducts.Ribbon.RetainedTracePacket
