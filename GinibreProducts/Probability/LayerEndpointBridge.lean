import GinibreProducts.Probability.LayerCorners
import Mathlib.Data.Setoid.Basic

/-! # Original Wick vertices and adjacent layer components -/
set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Probability.LayerMatchings
noncomputable section
open TraceExpansion

/-- Map the presentation relation to the image, then use that every generator lifts. -/
private def presentationQuotientEquiv {L C : Type*}
    (q : Setoid L) (r : C → C → Prop) (F : L → C)
    (hmap : ∀ u v, q.r u v → Relation.EqvGen r (F u) (F v))
    (hsurj : Function.Surjective F)
    (hkernel : ∀ u v, F u = F v → q.r u v)
    (hlift : ∀ x y, r x y → ∃ u v, F u = x ∧ F v = y ∧ q.r u v) :
    Quotient q ≃ Quotient (Relation.EqvGen.setoid r) := by
  let p := q.mapOfSurjective F (fun _ _ h => hkernel _ _ h) hsurj
  letI : IsEquiv C p.r := p.iseqv.isEquiv
  have hgen : ∀ ⦃x y⦄, r x y → p.r x y := by
    intro x y h
    obtain ⟨u, v, hu, hv, huv⟩ := hlift x y h
    exact ⟨u, v, huv, hu, hv⟩
  let f : Quotient q → Quotient (Relation.EqvGen.setoid r) :=
    Quotient.map F (fun {u v} h => hmap u v h)
  refine Equiv.ofBijective f ⟨?_, Quotient.map_surjective (fun {u v} h => hmap u v h) hsurj⟩
  intro a b
  refine Quotient.inductionOn₂ a b fun u v h => ?_
  have hr : Relation.EqvGen r (F u) (F v) := Quotient.exact h
  have hrel : p.r (F u) (F v) := Relation.EqvGen.eqvGen_le (r' := p.r)
    (fun {x y} h => hgen (x := x) (y := y) h) hr
  obtain ⟨u₀, v₀, huv, hu, hv⟩ := hrel
  exact Quotient.sound (q.trans (hkernel _ _ hu.symm) (q.trans huv (hkernel _ _ hv)))

private theorem layerCornerFiber_same_indices {B q r a b : ℕ}
    (hB : 0 < B) (ha : a < B) (hb : b < B)
    (h : B * q + a = B * r + b) : q = r ∧ a = b := by
  have hrem := congrArg (fun x : ℕ => x % B) h
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hrem
  rw [hrem] at h
  exact ⟨Nat.eq_of_mul_eq_mul_left hB (Nat.add_right_cancel h), hrem⟩

private theorem layerCornerFiber_opposite_indices
    {K q r a b : ℕ} (hK : 0 < K) (ha : a ≤ K) (hb : b ≤ K)
    (h : 2 * K * q + a = 2 * K * r + (2 * K - b)) :
    (q = r ∧ a = K ∧ b = K) ∨ (q = r + 1 ∧ a = 0 ∧ b = 0) := by
  by_cases hz : b = 0
  · subst b
    have he : 2 * K * q + a = 2 * K * (r + 1) + 0 := by simpa [Nat.mul_add] using h
    obtain ⟨hqr, ha₀⟩ := layerCornerFiber_same_indices (by omega) (by omega) (by omega) he
    exact Or.inr ⟨hqr, ha₀, rfl⟩
  · obtain ⟨hqr, hab⟩ := layerCornerFiber_same_indices (by omega) (by omega) (by omega) h
    exact Or.inl ⟨hqr, by omega, by omega⟩

private theorem layerCornerFiber_upper_related {H : Type*} (K : ℕ) (γ : Equiv.Perm H)
    (η : Fin K → PerfectMatching (H × Bool)) (t : H) :
    (LayerQuotient.endpointSetoid (matchingChain γ η)).r
      (Fin.last K, (t, false)) (Fin.last K, (t, true)) := by
  refine Relation.EqvGen.rel _ _ ⟨rfl, Or.inr ?_⟩
  change (matchingChain γ η (Fin.last (K + 1))).partner (t, false) = (t, true)
  simpa only [matchingChain_last] using (upperBoundaryMatching_plus t)

private theorem layerCornerFiber_lower_related {H : Type*} (K : ℕ) (γ : Equiv.Perm H)
    (η : Fin K → PerfectMatching (H × Bool)) (t : H) :
    (LayerQuotient.endpointSetoid (matchingChain γ η)).r
      (0, (t, true)) (0, (γ t, false)) := by
  refine Relation.EqvGen.rel _ _ ⟨rfl, Or.inl ?_⟩
  change (lowerBoundaryMatching γ).partner (t, true) = (γ t, false)
  rfl

private theorem factorNext_eq_of_val_succ {s : ℕ} (n : Fin s → ℕ)
    (j : Fin s) (q r : Fin (n j)) (hqr : q.val = r.val + 1) :
    factorNext n ⟨j, r⟩ = ⟨j, q⟩ := by
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    apply Fin.ext
    change (finRotate (n j) r).val = q.val
    rw [finRotate_val_general]
    have hlast : r.val + 1 ≠ n j := by
      have hq := q.isLt
      omega
    rw [if_neg hlast]
    exact hqr.symm


private theorem layerCornerFiber_opposite_related {s : ℕ} (K : ℕ)
    (n : Fin s → ℕ) (η : Fin K → PerfectMatching (TraceFactors n × Bool))
    (j : Fin s) (q r : Fin (n j)) (a b : Fin (K + 1))
    (h : (q.val = r.val ∧ a.val = K ∧ b.val = K) ∨
      (q.val = r.val + 1 ∧ a.val = 0 ∧ b.val = 0)) :
    (LayerQuotient.endpointSetoid (matchingChain (factorNext n) η)).r
      (a, (⟨j, q⟩, false)) (b, (⟨j, r⟩, true)) := by
  rcases h with ⟨hqr, ha, hb⟩ | ⟨hqr, ha, hb⟩
  · rw [show q = r from Fin.ext hqr, show a = Fin.last K from Fin.ext ha,
      show b = Fin.last K from Fin.ext hb]
    exact layerCornerFiber_upper_related K (factorNext n) η ⟨j, r⟩
  · rw [show a = 0 from Fin.ext ha, show b = 0 from Fin.ext hb]
    have hrel := layerCornerFiber_lower_related K (factorNext n) η ⟨j, r⟩
    rw [factorNext_eq_of_val_succ n j q r hqr] at hrel
    exact Relation.EqvGen.symm _ _ hrel

/-- The two representations of a turn lie in the same endpoint class. -/
private theorem layerCorner_fiber_related {s : ℕ} (K : ℕ) (hK : 0 < K)
    (n : Fin s → ℕ) (η : Fin K → PerfectMatching (TraceFactors n × Bool))
    (u v : Fin (K + 1) × (TraceFactors n × Bool))
    (huv : layerCorner K n u = layerCorner K n v) :
    (LayerQuotient.endpointSetoid (matchingChain (factorNext n) η)).r u v := by
  rcases u with ⟨a, ⟨⟨j, q⟩, b⟩⟩
  rcases v with ⟨c, ⟨⟨k, r⟩, d⟩⟩
  have hface := congrArg (fun x : ExtendedTraceCorners K n => x.1) huv
  cases hface
  have hval := congrArg (fun x : ExtendedTraceCorners K n => x.2.val) huv
  change 2 * K * q.val + (if b then 2 * K - a.val else a.val) =
    2 * K * r.val + (if d then 2 * K - c.val else c.val) at hval
  have ha : a.val ≤ K := Nat.le_of_lt_succ a.isLt
  have hc : c.val ≤ K := Nat.le_of_lt_succ c.isLt
  cases b <;> cases d
  · change 2 * K * q.val + a.val = 2 * K * r.val + c.val at hval
    obtain ⟨hqr, hac⟩ := layerCornerFiber_same_indices (by omega) (by omega) (by omega) hval
    rw [show q = r from Fin.ext hqr, show a = c from Fin.ext hac]
  · exact layerCornerFiber_opposite_related K n η j q r a c
      (layerCornerFiber_opposite_indices hK ha hc hval)
  · exact Relation.EqvGen.symm _ _ (layerCornerFiber_opposite_related K n η j r q c a
      (layerCornerFiber_opposite_indices hK hc ha hval.symm))
  · have h' : 2 * K * q.val + c.val = 2 * K * r.val + a.val := by
      change 2 * K * q.val + (2 * K - a.val) = 2 * K * r.val + (2 * K - c.val) at hval
      omega
    obtain ⟨hqr, hca⟩ := layerCornerFiber_same_indices (by omega) (by omega) (by omega) h'
    rw [show q = r from Fin.ext hqr, show c = a from Fin.ext hca]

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
  let p := Setoid.comap (layerCorner K n) (WickQuotient.traceEndpointSetoid K n M.val)
  letI : IsEquiv _ p.r := p.iseqv.isEquiv
  exact Relation.EqvGen.eqvGen_le (r' := p.r) (fun {u v} h => layer_step_maps K n M u v h) h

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
    (layerCorner_surjective K n hn)
    (layerCorner_fiber_related K hK n (actualLayerMatchingsEquiv K n M))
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
