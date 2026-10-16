import GinibreProducts.Probability.LayerCornerKernel

/-! # Original Wick vertices and adjacent layer components -/
set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Probability.LayerMatchings
noncomputable section
open TraceExpansion

section Presentation
variable {L C : Type*}

/-- A relation generated on a surjective presentation can be reflected by
lifting its individual generators and checking the presentation's fibers. -/
theorem generated_reflect (q : Setoid L) (r : C → C → Prop) (F : L → C)
    (hsurj : Function.Surjective F)
    (hkernel : ∀ u v, F u = F v → q.r u v)
    (hlift : ∀ x y, r x y → ∃ u v, F u = x ∧ F v = y ∧ q.r u v)
    {x y : C} (hxy : Relation.EqvGen r x y) :
    ∀ u v, F u = x → F v = y → q.r u v := by
  induction hxy with
  | rel x y h =>
      obtain ⟨u₀, v₀, hu₀, hv₀, huv₀⟩ := hlift x y h
      intro u v hu hv
      exact q.trans (hkernel u u₀ (hu.trans hu₀.symm))
        (q.trans huv₀ (hkernel v₀ v (hv₀.trans hv.symm)))
  | refl x =>
      intro u v hu hv
      exact hkernel u v (hu.trans hv.symm)
  | symm x y _ ih =>
      intro u v hu hv
      exact q.symm (ih v u hv hu)
  | trans x y z _ _ ih₁ ih₂ =>
      intro u v hu hv
      obtain ⟨w, hw⟩ := hsurj y
      exact q.trans (ih₁ u w hu hw) (ih₂ w v hw hv)

def presentationQuotientEquiv (q : Setoid L) (r : C → C → Prop) (F : L → C)
    (hmap : ∀ u v, q.r u v → Relation.EqvGen r (F u) (F v))
    (hsurj : Function.Surjective F)
    (hkernel : ∀ u v, F u = F v → q.r u v)
    (hlift : ∀ x y, r x y → ∃ u v, F u = x ∧ F v = y ∧ q.r u v) :
    Quotient q ≃ Quotient (Relation.EqvGen.setoid r) := by
  let f : Quotient q → Quotient (Relation.EqvGen.setoid r) :=
    Quotient.lift (fun u => Quotient.mk _ (F u))
      (fun u v h => Quotient.sound (hmap u v h))
  apply Equiv.ofBijective f
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | _ u =>
        induction b using Quotient.inductionOn with
        | _ v =>
            intro h
            apply Quotient.sound
            exact generated_reflect q r F hsurj hkernel hlift
              (Quotient.exact h) u v rfl rfl
  · intro c
    induction c using Quotient.inductionOn with
    | _ x =>
        obtain ⟨u, hu⟩ := hsurj x
        refine ⟨Quotient.mk _ u, ?_⟩
        change Quotient.mk _ (F u) = Quotient.mk _ x
        rw [hu]

end Presentation

variable {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
  (M : {M : PerfectMatching (MixedTraceSlots K n) // WickQuotient.traceColorCompatible K n M})

private abbrev TraceRelated := (WickQuotient.traceEndpointSetoid K n M.val).r

theorem row_layer_edge_maps (a : Fin K) (h : TraceFactors n × Bool) :
    TraceRelated K n M (layerCorner K n (a.castSucc, h))
      (layerCorner K n (a.castSucc, (actualLayerMatchingsEquiv K n M a).partner h)) := by
  let t := (traceSlotLayersEquiv K n).symm (a, h)
  have hgen : TraceRelated K n M (rowCorner K n t) (rowCorner K n (M.val.partner t)) :=
    Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨t, rfl, rfl⟩))
  dsimp [t] at hgen
  rw [actualLayerMatching_partner, rowCorner_traceSlotLayersEquiv_symm_general,
    rowCorner_traceSlotLayersEquiv_symm_general] at hgen
  exact hgen

theorem col_layer_edge_maps (a : Fin K) (h : TraceFactors n × Bool) :
    TraceRelated K n M (layerCorner K n (a.succ, h))
      (layerCorner K n (a.succ, (actualLayerMatchingsEquiv K n M a).partner h)) := by
  let t := (traceSlotLayersEquiv K n).symm (a, h)
  have hgen : TraceRelated K n M (colCorner K n t) (colCorner K n (M.val.partner t)) :=
    Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨t, rfl, rfl⟩))
  dsimp [t] at hgen
  rw [actualLayerMatching_partner, colCorner_traceSlotLayersEquiv_symm_general,
    colCorner_traceSlotLayersEquiv_symm_general] at hgen
  exact hgen

theorem lower_boundary_edge_maps (h : TraceFactors n × Bool) :
    TraceRelated K n M (layerCorner K n (0, h))
      (layerCorner K n (0, (lowerBoundaryMatching (factorNext n)).partner h)) := by
  rcases h with ⟨t, b⟩
  cases b
  · have hturn := layerCorner_lower_turn K n M.val ((factorNext n).symm t)
    have hs : TraceRelated K n M
        (layerCorner K n (0, (factorNext n ((factorNext n).symm t), false)))
        (layerCorner K n (0, ((factorNext n).symm t, true))) :=
      (WickQuotient.traceEndpointSetoid K n M.val).symm hturn
    simpa only [lowerBoundaryMatching, Bool.false_eq_true, if_false,
      Equiv.apply_symm_apply] using hs
  · exact layerCorner_lower_turn K n M.val t

theorem upper_boundary_edge_maps (h : TraceFactors n × Bool) :
    TraceRelated K n M (layerCorner K n (Fin.last K, h))
      (layerCorner K n (Fin.last K,
        (upperBoundaryMatching : PerfectMatching (TraceFactors n × Bool)).partner h)) := by
  rcases h with ⟨t, b⟩
  cases b
  · rw [upperBoundaryMatching_plus, layerCorner_upper_turn]
  · change TraceRelated K n M (layerCorner K n (Fin.last K, (t, true)))
      (layerCorner K n (Fin.last K, (t, false)))
    rw [layerCorner_upper_turn]

theorem chain_left_edge_maps (a : Fin (K + 1)) (h : TraceFactors n × Bool) :
    TraceRelated K n M (layerCorner K n (a, h))
      (layerCorner K n (a, (actualMatchingChain K n M a.castSucc).partner h)) := by
  refine Fin.cases ?_ (fun i => ?_) a
  · simpa only [actualMatchingChain, Fin.castSucc_zero, matchingChain_zero] using
      lower_boundary_edge_maps K n M h
  · simpa only [actualMatchingChain, matchingChain_middle] using col_layer_edge_maps K n M i h

theorem chain_right_edge_maps (a : Fin (K + 1)) (h : TraceFactors n × Bool) :
    TraceRelated K n M (layerCorner K n (a, h))
      (layerCorner K n (a, (actualMatchingChain K n M a.succ).partner h)) := by
  refine Fin.lastCases ?_ (fun i => ?_) a
  · simpa only [actualMatchingChain, Fin.succ_last, matchingChain_last] using
      upper_boundary_edge_maps K n M h
  · simpa only [actualMatchingChain, Fin.succ_castSucc, matchingChain_middle] using
      row_layer_edge_maps K n M i h

theorem layer_step_maps (u v : Fin (K + 1) × (TraceFactors n × Bool))
    (h : LayerQuotient.Step (actualMatchingChain K n M) u v) :
    TraceRelated K n M (layerCorner K n u) (layerCorner K n v) := by
  rcases u with ⟨a, x⟩
  rcases v with ⟨b, y⟩
  obtain ⟨hab, hxy⟩ := h
  cases hab
  rcases hxy with hxy | hxy
  · change (actualMatchingChain K n M a.castSucc).partner x = y at hxy
    rw [← hxy]
    exact chain_left_edge_maps K n M a x
  · change (actualMatchingChain K n M a.succ).partner x = y at hxy
    rw [← hxy]
    exact chain_right_edge_maps K n M a x

theorem layer_related_maps (u v : Fin (K + 1) × (TraceFactors n × Bool))
    (h : (LayerQuotient.endpointSetoid (actualMatchingChain K n M)).r u v) :
    TraceRelated K n M (layerCorner K n u) (layerCorner K n v) := by
  induction h with
  | rel u v h => exact layer_step_maps K n M u v h
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem internal_row_layer_related (a : Fin K) (h : TraceFactors n × Bool) :
    (LayerQuotient.endpointSetoid (actualMatchingChain K n M)).r
      (a.castSucc, h) (a.castSucc, (actualLayerMatchingsEquiv K n M a).partner h) := by
  refine Relation.EqvGen.rel _ _ ⟨rfl, Or.inr ?_⟩
  change (actualMatchingChain K n M a.succ.castSucc).partner h = _
  rw [actualMatchingChain, matchingChain_middle]

theorem internal_col_layer_related (a : Fin K) (h : TraceFactors n × Bool) :
    (LayerQuotient.endpointSetoid (actualMatchingChain K n M)).r
      (a.succ, h) (a.succ, (actualLayerMatchingsEquiv K n M a).partner h) := by
  refine Relation.EqvGen.rel _ _ ⟨rfl, Or.inl ?_⟩
  change (actualMatchingChain K n M a.succ.castSucc).partner h = _
  rw [actualMatchingChain, matchingChain_middle]

/-- Every original vertex-identification generator lifts to a path in the
layered endpoint relation. -/
theorem trace_generator_lifts (hn : ∀ j, 0 < n j)
    (x y : ExtendedTraceCorners K n)
    (hxy : WickQuotient.endpointRelation (finalCorner K n) (startCorner K n)
      (rowCorner K n) (colCorner K n) M.val x y) :
    ∃ u v, layerCorner K n u = x ∧ layerCorner K n v = y ∧
      (LayerQuotient.endpointSetoid (actualMatchingChain K n M)).r u v := by
  rcases hxy with ⟨j, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
  · let q : Fin (n j) := ⟨n j - 1, Nat.sub_lt (hn j) (by decide : 0 < (1 : ℕ))⟩
    let t₁ : TraceFactors n := ⟨j, q⟩
    let t₂ : TraceFactors n := ⟨j, ⟨0, hn j⟩⟩
    have hlast : q.val + 1 = n j := by
      dsimp [q]
      exact Nat.sub_add_cancel (hn j)
    have hnext : factorNext n t₁ = t₂ := by
      apply Sigma.ext
      · rfl
      · apply heq_of_eq
        apply Fin.ext
        change (finRotate (n j) q).val = 0
        rw [finRotate_val_general, if_pos hlast]
    refine ⟨(0, (t₁, true)), (0, (t₂, false)),
      layerCorner_final_of_last K n j q hlast, layerCorner_initial K n j (hn j), ?_⟩
    have hr := layerCornerFiber_lower_related K (factorNext n)
      (actualLayerMatchingsEquiv K n M) t₁
    rw [hnext] at hr
    exact hr
  · let a := (traceSlotLayersEquiv K n t).1
    let h := (traceSlotLayersEquiv K n t).2
    refine ⟨(a.castSucc, h), (a.castSucc, (actualLayerMatchingsEquiv K n M a).partner h),
      ?_, ?_, internal_row_layer_related K n M a h⟩
    · rw [← rowCorner_traceSlotLayersEquiv_symm_general]
      simp only [a, h, Prod.mk.eta, Equiv.symm_apply_apply]
    · rw [← rowCorner_traceSlotLayersEquiv_symm_general, ← actualLayerMatching_partner]
      simp only [a, h, Prod.mk.eta, Equiv.symm_apply_apply]
  · let a := (traceSlotLayersEquiv K n t).1
    let h := (traceSlotLayersEquiv K n t).2
    refine ⟨(a.succ, h), (a.succ, (actualLayerMatchingsEquiv K n M a).partner h),
      ?_, ?_, internal_col_layer_related K n M a h⟩
    · rw [← colCorner_traceSlotLayersEquiv_symm_general]
      simp only [a, h, Prod.mk.eta, Equiv.symm_apply_apply]
    · rw [← colCorner_traceSlotLayersEquiv_symm_general, ← actualLayerMatching_partner]
      simp only [a, h, Prod.mk.eta, Equiv.symm_apply_apply]

/-- The original vertex quotient is obtained from the adjacent-layer
alternating-component quotient by a proved equivalence of presentations. -/
def actualLayerVertexEquiv (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    LayerQuotient.Vertex (actualMatchingChain K n M) ≃
      Quotient (WickQuotient.traceEndpointSetoid K n M.val) :=
  presentationQuotientEquiv
    (LayerQuotient.endpointSetoid (actualMatchingChain K n M))
    (WickQuotient.endpointRelation (finalCorner K n) (startCorner K n)
      (rowCorner K n) (colCorner K n) M.val)
    (layerCorner K n) (layer_related_maps K n M)
    (layerCorner_surjective K n hn) (layerCorner_kernel_related K hK n M)
    (trace_generator_lifts K n M hn)

/-- The color-index vertices of the actual Wick gluing are exactly the
alternating components of successive independent layer matchings. -/
theorem traceVertexCount_eq_alternating_sum (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    WickQuotient.traceVertexCount K n M.val =
      ∑ a : Fin (K + 1), Tails.alternatingCycleCount
        (actualMatchingChain K n M a.castSucc) (actualMatchingChain K n M a.succ) := by
  calc
    _ = Nat.card (Quotient (WickQuotient.traceEndpointSetoid K n M.val)) :=
      (Nat.card_eq_fintype_card).symm
    _ = Nat.card (LayerQuotient.Vertex (actualMatchingChain K n M)) :=
      (Nat.card_congr (actualLayerVertexEquiv K n M hK hn)).symm
    _ = _ := LayerQuotient.vertexCount_eq _

/-- The matching-distance identity for the actual Ginibre trace polygons.
Its right side is `p + h`, with `h = E - V` and the actual edge count `E=Kp`. -/
theorem actual_sum_distance_eq_defect (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    (∑ a : Fin (K + 1),
      (((∑ j, n j) - Tails.alternatingCycleCount
        (actualMatchingChain K n M a.castSucc)
        (actualMatchingChain K n M a.succ) : ℕ) : ℤ)) =
      (∑ j, n j : ℕ) +
        ((K * ∑ j, n j : ℕ) - (WickQuotient.traceVertexCount K n M.val : ℤ)) := by
  have hcard : Fintype.card (TraceFactors n × Bool) = 2 * ∑ j, n j := by
    simp only [Fintype.card_prod, card_traceFactors, Fintype.card_bool]
    exact Nat.mul_comm _ _
  have hd := LayerQuotient.sum_distance_eq_defect (actualMatchingChain K n M)
    (∑ j, n j) hcard
  rw [LayerQuotient.vertexCount_eq,
    ← traceVertexCount_eq_alternating_sum K n M hK hn] at hd
  exact hd

theorem traceVertexCount_eq_finite_alternating_sum (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    WickQuotient.traceVertexCount K n M.val =
      ∑ a : Fin (K + 1), Tails.alternatingCycleCount
        (actualFiniteMatchingChain K n M a.castSucc)
        (actualFiniteMatchingChain K n M a.succ) := by
  simpa only [actualFiniteMatchingChain, Tails.alternatingCycleCount_congr] using
    traceVertexCount_eq_alternating_sum K n M hK hn

theorem actual_finite_sum_distance_eq_defect (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    (∑ a : Fin (K + 1),
      (((∑ j, n j) - Tails.alternatingCycleCount
        (actualFiniteMatchingChain K n M a.castSucc)
        (actualFiniteMatchingChain K n M a.succ) : ℕ) : ℤ)) =
      (∑ j, n j : ℕ) +
        ((K * ∑ j, n j : ℕ) - (WickQuotient.traceVertexCount K n M.val : ℤ)) := by
  simpa only [actualFiniteMatchingChain, Tails.alternatingCycleCount_congr] using
    actual_sum_distance_eq_defect K n M hK hn

/-- Natural-valued form used when the defect is restricted to the
nonnegative range in the tail estimate. -/
theorem actual_finite_sum_distance_eq_add (hK : 0 < K) (hn : ∀ j, 0 < n j)
    (h : ℕ) (hdefect : ((K * ∑ j, n j : ℕ) : ℤ) -
      (WickQuotient.traceVertexCount K n M.val : ℤ) = (h : ℤ)) :
    (∑ a : Fin (K + 1), ((∑ j, n j) - Tails.alternatingCycleCount
      (actualFiniteMatchingChain K n M a.castSucc)
      (actualFiniteMatchingChain K n M a.succ))) = (∑ j, n j) + h := by
  have hd := actual_finite_sum_distance_eq_defect K n M hK hn
  rw [hdefect] at hd
  exact_mod_cast hd

end
end GinibreProducts.Probability.LayerMatchings
