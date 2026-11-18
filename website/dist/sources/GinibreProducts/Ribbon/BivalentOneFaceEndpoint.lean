import GinibreProducts.Ribbon.BivalentMarkedMaps
import GinibreProducts.Series.RetainedCornerAbsorption
import GinibreProducts.Ribbon.RetainedEndpointKernel
import GinibreProducts.Ribbon.AnnulusEndpointCharts
import GinibreProducts.Series.MarkedCycleTransfer
import GinibreProducts.Series.CycleDiagonalSpecialization


/-! Collapsing a one-face, one-edge allocation to its two side degrees. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Series.GradedFiniteProducts

noncomputable section

variable {Edge R : Type*} [Fintype Edge] [Subsingleton Edge] [CommSemiring R]

private def singleEdgeSides (e : Edge) : Bool ≃ Edge × Bool where
  toFun b := (e, b)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl

private theorem sum_singleFaceSides (e : Edge) (face : Edge × Bool → Fin 1)
    (j : Fin 1) (d : Edge × Bool → ℕ) :
    (∑ p : {p // face p = j}, d p.val) = d (e, false) + d (e, true) := by
  classical
  calc
    _ = ∑ p : Edge × Bool, d p :=
      Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _) _ _
        (fun _ => rfl)
    _ = ∑ b : Bool, d (e, b) :=
      (Fintype.sum_equiv (singleEdgeSides e) _ _ (fun _ => rfl)).symm
    _ = _ := by simp [add_comm]

private def singleFaceEdgeAllocation (e : Edge) (face : Edge × Bool → Fin 1)
    (n : Fin 1 → ℕ) :
    FiberAllocation face n ≃ ↥(Finset.antidiagonal (n 0)) where
  toFun d := ⟨(d.val (e, false), d.val (e, true)),
    Finset.mem_antidiagonal.mpr
      ((sum_singleFaceSides e face 0 d.val).symm.trans (d.property 0))⟩
  invFun p := ⟨fun a => if a.2 then p.val.2 else p.val.1, fun j => by
    have hj : j = 0 := Subsingleton.elim _ _
    rw [sum_singleFaceSides e face j (fun a => if a.2 then p.val.2 else p.val.1), hj]
    exact Finset.mem_antidiagonal.mp p.property⟩
  left_inv d := by
    apply Subtype.ext
    funext p
    obtain ⟨a, b⟩ := p
    have he : a = e := Subsingleton.elim _ _
    cases b <;> simp [he]
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl rfl

theorem sum_oneFace_oneEdge_coefficient (e : Edge) (face : Edge × Bool → Fin 1)
    (n : Fin 1 → ℕ) (kernel : Edge → BivariateSeries R) :
    (∑ g : FiberAllocation face n,
      ∏ a : Edge, bivariateCoeff (g.val (a, false)) (g.val (a, true)) (kernel a)) =
      ∑ p ∈ Finset.antidiagonal (n 0), bivariateCoeff p.1 p.2 (kernel e) := by
  classical
  calc
    _ = ∑ p : ↥(Finset.antidiagonal (n 0)), bivariateCoeff p.val.1 p.val.2 (kernel e) :=
      Fintype.sum_equiv (singleFaceEdgeAllocation e face n) _ _
        (fun _ => Fintype.prod_subsingleton _ e)
    _ = _ := Finset.sum_coe_sort (Finset.antidiagonal (n 0))
      (fun p : ℕ × ℕ => bivariateCoeff p.1 p.2 (kernel e))

end
end GinibreProducts.Series.GradedFiniteProducts

/-! The two retained corners of a one-face cycle have the same tree series. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.RetainedTracePacket

noncomputable section
attribute [local instance] Classical.propDecidable

open ActualMapClass EdgeSubdivisionColors CornerFactors PowerSeries
open GinibreProducts.Series.GradedFiniteProducts

private theorem cornerMove_dart_ne {s : ℕ} (q : RetainedMapIndex s 0)
    (f : (presentation q).Flag) : ((presentation q).flagMap.r1 f).1 ≠ f.1 := by
  let e := presentationChart q
  have h := (representative q).bivalent_degree (e.vertexEquiv.symm (Quotient.mk _ f))
  rw [e.degree_eq, Equiv.apply_symm_apply] at h
  intro hd
  apply (presentation q).flagMap.r1_ne_r2_of_degree_two f h
  refine Prod.ext hd ?_
  obtain ⟨d, b⟩ := f
  cases b <;> rfl

variable (q : RetainedMapIndex 1 0) {K : ℕ}

local notation "P" => presentation q

local instance oneFaceHalfedgeFintype : Fintype (representative q).map.Halfedge :=
  (representative q).map.toMultigraph.dartFintype

private theorem oneFace_oneEdge : q.1.val = 1 := by
  have h := Finset.mem_Icc.mp q.1.property
  omega

theorem oneFace_pair_subsingleton : Subsingleton (P).Pair := by
  exact (Nat.card_eq_one_iff_unique.mp
    ((presentation_pair_natCard q).trans (oneFace_oneEdge q))).1

private theorem oneFace_rotation_subsingleton : Subsingleton (P).RotationOrbit := by
  exact (Nat.card_eq_one_iff_unique.mp
    ((presentation_rotation_natCard q).trans (by simp [oneFace_oneEdge q]))).1

private theorem retainedCorner_edgeTransition_eq {s t : EdgeState K} :
    edgeTransitionCorner (reverseEdgeState t) s =
      fromOutward t.sourceColor.val (!t.2) (!s.2) := by
  simp only [edgeTransitionCorner, EdgeState.targetColor_reverse]
  rcases s with ⟨i, b⟩
  rcases t with ⟨j, c⟩
  cases b <;> cases c <;> rfl

private def oneFaceDartChart (e : (P).Pair) : (representative q).map.Halfedge ≃ Bool := by
  letI := oneFace_pair_subsingleton q
  letI := uniqueOfSubsingleton e
  exact (P).pairEndpointEquiv.symm.trans (Equiv.uniqueProd Bool (P).Pair)

theorem oneFace_rotation_swap (e : (P).Pair) (b : Bool) :
    (P).rotation ((P).pairEndpoint e b) = (P).pairEndpoint e (!b) := by
  let chart := oneFaceDartChart q e
  have h (c : Bool) : chart ((P).pairEndpoint e c) = c := chart.apply_symm_apply c
  apply chart.injective
  rw [h]
  exact Bool.eq_not_of_ne (fun he => cornerMove_dart_ne q ((P).pairEndpoint e b, true)
    (chart.injective (he.trans (h b).symm)))

theorem oneFace_endpointCompatible (A : EndpointAssignment P K) (e : (P).Pair) :
    (reverseEdgeState (A.state ((P).pairEndpoint e true))).targetColor =
      (A.state ((P).pairEndpoint e false)).sourceColor := by
  rw [EdgeState.targetColor_reverse, A.source_eq, A.source_eq]
  letI := oneFace_rotation_subsingleton q
  exact congrArg A.colors (Subsingleton.elim _ _)

theorem oneFace_retainedCorner_eq (A : EndpointAssignment P K) (e : (P).Pair)
    (p : (P).Pair × Bool) :
    retainedCorner q A p =
      edgeTransitionCorner
        (reverseEdgeState (A.state ((P).pairEndpoint e true)))
        (A.state ((P).pairEndpoint e false)) := by
  let f := (pairSideRows q p).val
  let d₀ := (P).pairEndpoint e false
  let d₁ := (P).pairEndpoint e true
  let chart := oneFaceDartChart q e
  obtain ⟨b, hb⟩ := chart.symm.surjective f.1
  change (P).pairEndpoint e b = f.1 at hb
  letI := oneFace_rotation_subsingleton q
  have hc : A.colors ((P).dartVertex f.1) = (A.state d₁).sourceColor :=
    (congrArg A.colors (Subsingleton.elim _ _)).trans (A.source_eq d₁).symm
  change fromOutward (A.colors ((P).dartVertex f.1)).val
      (!(A.state ((P).flagMap.r1 f).1).2) (!(A.state f.1).2) =
    edgeTransitionCorner (reverseEdgeState (A.state d₁)) (A.state d₀)
  rw [hc, retainedCorner_edgeTransition_eq]
  have hturn : ((P).flagMap.r1 f).1 = (P).pairEndpoint e (!b) := by
    rcases hf : f with ⟨d, c⟩
    rw [hf] at hb
    change (P).pairEndpoint e b = d at hb
    cases c
    · change (P).rotation.symm d = _
      apply (P).rotation.injective
      rw [Equiv.apply_symm_apply, oneFace_rotation_swap, Bool.not_not, hb]
    · change (P).rotation d = _
      rw [← hb, oneFace_rotation_swap]
  rw [hturn, ← hb]
  cases b
  · rfl
  · exact fromOutward_symm _ _ _

theorem oneFace_endpointCornerSeries (A : EndpointAssignment P K) (e : (P).Pair)
    (p : (P).Pair × Bool) :
    endpointCornerSeries q A p =
      let c := sideFactor K X (fussCatalanSeriesOver ℝ K)
        (edgeTransitionCorner
          (reverseEdgeState (A.state ((P).pairEndpoint e true)))
          (A.state ((P).pairEndpoint e false)))
      if p = diagramMark q 0 then X * derivative ℝ c else c := by
  classical
  have hrange : Set.range (diagramMark q) = {diagramMark q 0} :=
    Set.range_eq_singleton (fun j => congrArg (diagramMark q) (Subsingleton.elim j 0))
  simp only [endpointCornerSeries_eq_pointed_real q A p, oneFace_retainedCorner_eq q A e,
    hrange, Set.mem_singleton_iff]

end
end GinibreProducts.Ribbon.RetainedTracePacket

/-! The one-face endpoint diagram coefficient is a marked cyclic transfer trace. -/

set_option autoImplicit false
open scoped BigOperators Matrix

namespace GinibreProducts.Ribbon.RetainedTracePacket

noncomputable section

open ActualMapClass EdgeSubdivisionColors PowerSeries
open GinibreProducts.Series.GradedFiniteProducts

variable (q : RetainedMapIndex 1 0) {K : ℕ}

local notation "P" => presentation q

local instance oneFaceEndpointFintype : Fintype (representative q).map.Halfedge :=
  (representative q).map.toMultigraph.dartFintype

private theorem oneFace_endpointAbsorption (n : Fin 1 → ℕ) (e : (P).Pair) :
    endpointDiagramCount (K := K) q n =
      ∑ A : EndpointAssignment P K, coeff (n 0) (bivariateDiagonal
        ((bivariateUMap (endpointCornerSeries q A (e, false)) *
          bivariateVMap (endpointCornerSeries q A (e, true))) *
          endpointEdgeSeries q A e)) := by
  classical
  letI := oneFace_pair_subsingleton q
  unfold endpointDiagramCount
  apply Finset.sum_congr rfl
  intro A _
  rw [coeff_bivariateDiagonal, ← sum_oneFace_oneEdge_coefficient e (endpointSideLabel q) n
    (fun a => (bivariateUMap (endpointCornerSeries q A (a, false)) *
        bivariateVMap (endpointCornerSeries q A (a, true))) * endpointEdgeSeries q A a)]
  have h := sum_absorb_allCorners (endpointSideLabel q) n
    (endpointCornerSeries q A) (endpointEdgeSeries q A)
  simp only [partLabel, endpointSideLabel, cornerCoefficient, endpointCornerSeries,
    PowerSeries.coeff_map, Nat.coe_castRingHom, endpointEdgeSeries] at h ⊢
  convert h using 1
  congr

private theorem oneFace_endpointDiagonal (A : EndpointAssignment P K) (e : (P).Pair) :
    bivariateDiagonal ((bivariateUMap (endpointCornerSeries q A (e, false)) *
      bivariateVMap (endpointCornerSeries q A (e, true))) * endpointEdgeSeries q A e) =
      bivariateDiagonal (endpointEdgeSeries q A e *
        ((X : BivariateSeries ℝ) • matrixCoeffDerivative (edgeTransfer (R := ℝ) K))
          (reverseEdgeState (A.state ((P).pairEndpoint e true)))
          (A.state ((P).pairEndpoint e false))) := by
  classical
  letI := oneFace_pair_subsingleton q
  have hm : diagramMark q 0 = (e, (diagramMark q 0).2) :=
    Prod.ext (Subsingleton.elim _ _) rfl
  rw [edgeTransfer_eulerU_eq, if_pos (oneFace_endpointCompatible q A e)]
  simp only [oneFace_endpointCornerSeries q A e]
  cases hb : (diagramMark q 0).2 <;> simp only [hb] at hm <;> rw [hm] <;>
    simp <;> ac_rfl

private def oneFaceStateChart (e : (P).Pair) : EndpointAssignment P K ≃ CycleStateJoin K := by
  let chart := oneFaceDartChart q e
  have hrot (d : (representative q).map.Halfedge) :
      chart ((P).rotation d) = !chart d := by
    have hd : chart.symm (chart d) = d := chart.symm_apply_apply _
    change (P).pairEndpoint e (chart d) = d at hd
    rw [← hd, oneFace_rotation_swap]
    change chart (chart.symm (!chart d)) = !(chart (chart.symm (chart d)))
    simp
  exact (EndpointAssignment.equivStatesOn P K chart Bool.not hrot).trans
    (loopCycleStateJoinEquiv K)

private theorem oneFaceStateChart_apply (e : (P).Pair) (A : EndpointAssignment P K) :
    (oneFaceStateChart q e A).val =
      (reverseEdgeState (A.state ((P).pairEndpoint e true)),
        A.state ((P).pairEndpoint e false)) := rfl

theorem endpointDiagramCount_oneFace_eq_trace (n : Fin 1 → ℕ) :
    endpointDiagramCount (K := K) q n =
      coeff (n 0) (bivariateDiagonal
        (Matrix.trace ((1 - edgeTransfer (R := ℝ) K)⁻¹ *
          ((bivariateU (R := ℝ)) • matrixCoeffDerivative (edgeTransfer K))))) := by
  classical
  let e := (diagramMark q 0).1
  let M := (1 - edgeTransfer (R := ℝ) K)⁻¹
  let U := (X : BivariateSeries ℝ) • matrixCoeffDerivative (edgeTransfer (R := ℝ) K)
  have hU (s t : EdgeState K) (h : s.targetColor ≠ t.sourceColor) :
      U s t = 0 := by
    dsimp only [U]
    rw [edgeTransfer_eulerU_eq, if_neg h]
  rw [oneFace_endpointAbsorption q n e]
  simp_rw [oneFace_endpointDiagonal q]
  change _ = coeff (n 0) (bivariateDiagonal ((M * U).trace))
  rw [trace_mul_cycleStateJoin M U hU, map_sum, map_sum]
  apply Fintype.sum_equiv (oneFaceStateChart q e)
  intro A
  rw [oneFaceStateChart_apply]
  rfl

end
end GinibreProducts.Ribbon.RetainedTracePacket

namespace GinibreProducts.Ribbon.RetainedTracePacket
noncomputable section

open ActualMapClass

variable (q : RetainedMapIndex 2 0)
local notation "P" => presentation q

local instance loopChartHalfedgeFintype : Fintype (representative q).map.Halfedge :=
  (representative q).map.toMultigraph.dartFintype

set_option quotPrecheck false in
/-- A one-edge annulus has two darts and one side of each face label. -/
def loopEndpointChartOf_edge_eq_one (hE : q.1.val = 1) : LoopEndpointChart q := by
  classical
  letI : Fintype (P).Pair := Fintype.ofFinite _
  let edges : (P).Pair ≃ PUnit := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, presentation_pair_natCard q, hE]
    simp)
  let darts : (representative q).map.Halfedge ≃ Bool := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, (representative q).halfedgeCount, hE]
    decide)
  let sides (e : (P).Pair) : Bool ≃ Bool := Equiv.ofBijective
    (fun b => finTwoEquiv (endpointSideLabel q (e, b))) (by
      apply (Fintype.bijective_iff_surjective_and_card _).mpr
      refine ⟨?_, rfl⟩
      intro b
      let p := diagramMark q (finTwoEquiv.symm b)
      refine ⟨p.2, ?_⟩
      have hp : (e, p.2) = p := Prod.ext (edges.injective (Subsingleton.elim _ _)) rfl
      change finTwoEquiv (endpointSideLabel q (e, p.2)) = b
      rw [hp]
      simp [p])
  refine ⟨edges, darts, sides, ?_, ?_, ?_, ?_⟩
  · intro d
    apply Bool.eq_not_of_ne
    intro he
    exact cornerMove_dart_ne q (d, true) (darts.injective he)
  · intro p
    exact (finTwoEquiv.symm_apply_apply (endpointSideLabel q p)).symm
  · intro e
    apply Bool.eq_not_of_ne
    intro he
    have hd : (P).pairEndpointEquiv (e, true) = (P).pairEndpointEquiv (e, false) := by
      simpa only [(P).pairEndpointEquiv_apply] using darts.injective he
    exact (by decide : true ≠ false) (congrArg Prod.snd ((P).pairEndpointEquiv.injective hd))
  · intro p
    let a := (pairSideRows q p).val
    apply Bool.eq_not_of_ne
    intro he
    exact cornerMove_dart_ne q a (darts.injective he)

end
end GinibreProducts.Ribbon.RetainedTracePacket
