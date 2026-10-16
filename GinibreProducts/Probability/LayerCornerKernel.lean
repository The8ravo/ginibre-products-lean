import GinibreProducts.Probability.LayerCorners

/-! # Fibers of the explicit map from layered endpoints to trace corners

The only multiple representations of a literal polygon corner are the
upper turn of a Gram factor and the lower turn between successive factors.
Both are already edges of the prescribed boundary matchings.
-/

set_option autoImplicit false

namespace GinibreProducts.Probability.LayerMatchings
noncomputable section
open TraceExpansion

theorem layerCornerFiber_forward_indices
    {K q r a b : ℕ} (hK : 0 < K) (ha : a ≤ K) (hb : b ≤ K)
    (h : 2 * K * q + a = 2 * K * r + b) :
    q = r ∧ a = b := by
  rcases lt_trichotomy q r with hqr | hqr | hqr
  · have hgap : q + 1 ≤ r := by omega
    have hmul := Nat.mul_le_mul_left (2 * K) hgap
    simp only [Nat.mul_add, Nat.mul_one] at hmul
    omega
  · subst r
    exact ⟨rfl, Nat.add_left_cancel h⟩
  · have hgap : r + 1 ≤ q := by omega
    have hmul := Nat.mul_le_mul_left (2 * K) hgap
    simp only [Nat.mul_add, Nat.mul_one] at hmul
    omega

theorem layerCornerFiber_reverse_indices
    {K q r a b : ℕ} (hK : 0 < K) (ha : a ≤ K) (hb : b ≤ K)
    (h : 2 * K * q + (2 * K - a) = 2 * K * r + (2 * K - b)) :
    q = r ∧ a = b := by
  have ha2 : a ≤ 2 * K := by omega
  have hb2 : b ≤ 2 * K := by omega
  have hsuba : 2 * K - a + a = 2 * K := Nat.sub_add_cancel ha2
  have hsubb : 2 * K - b + b = 2 * K := Nat.sub_add_cancel hb2
  have hforward : 2 * K * q + b = 2 * K * r + a := by omega
  obtain ⟨hqr, hba⟩ := layerCornerFiber_forward_indices hK hb ha hforward
  exact ⟨hqr, hba.symm⟩

theorem layerCornerFiber_opposite_indices
    {K q r a b : ℕ} (hK : 0 < K) (ha : a ≤ K) (hb : b ≤ K)
    (h : 2 * K * q + a = 2 * K * r + (2 * K - b)) :
    (q = r ∧ a = K ∧ b = K) ∨ (q = r + 1 ∧ a = 0 ∧ b = 0) := by
  have hb2 : b ≤ 2 * K := by omega
  have hsub : 2 * K - b + b = 2 * K := Nat.sub_add_cancel hb2
  rcases lt_trichotomy q r with hqr | hqr | hqr
  · have hgap : q + 1 ≤ r := by omega
    have hmul := Nat.mul_le_mul_left (2 * K) hgap
    simp only [Nat.mul_add, Nat.mul_one] at hmul
    omega
  · subst r
    left
    exact ⟨rfl, by omega, by omega⟩
  · have hsucc : q = r + 1 := by
      by_contra hneq
      have hgap : r + 1 + 1 ≤ q := by omega
      have hmul := Nat.mul_le_mul_left (2 * K) hgap
      simp only [Nat.mul_add, Nat.mul_one] at hmul
      omega
    subst q
    simp only [Nat.mul_add, Nat.mul_one] at h
    right
    exact ⟨rfl, by omega, by omega⟩

theorem layerCornerFiber_upper_related {H : Type*} (K : ℕ) (γ : Equiv.Perm H)
    (η : Fin K → PerfectMatching (H × Bool)) (t : H) :
    (LayerQuotient.endpointSetoid (matchingChain γ η)).r
      (Fin.last K, (t, false)) (Fin.last K, (t, true)) := by
  refine Relation.EqvGen.rel _ _ ⟨rfl, Or.inr ?_⟩
  change (matchingChain γ η (Fin.last (K + 1))).partner (t, false) = (t, true)
  simpa only [matchingChain_last] using (upperBoundaryMatching_plus t)

theorem layerCornerFiber_lower_related {H : Type*} (K : ℕ) (γ : Equiv.Perm H)
    (η : Fin K → PerfectMatching (H × Bool)) (t : H) :
    (LayerQuotient.endpointSetoid (matchingChain γ η)).r
      (0, (t, true)) (0, (γ t, false)) := by
  refine Relation.EqvGen.rel _ _ ⟨rfl, Or.inl ?_⟩
  change (lowerBoundaryMatching γ).partner (t, true) = (γ t, false)
  rfl

theorem factorNext_eq_of_val_succ {s : ℕ} (n : Fin s → ℕ)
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

/-- Any two signed factor endpoints representing the same literal trace
corner already lie in the same layered endpoint class. -/
theorem layerCorner_fiber_related {s : ℕ} (K : ℕ) (hK : 0 < K)
    (n : Fin s → ℕ)
    (η : Fin K → PerfectMatching (TraceFactors n × Bool))
    (u v : Fin (K + 1) × (TraceFactors n × Bool))
    (huv : layerCorner K n u = layerCorner K n v) :
    (LayerQuotient.endpointSetoid (matchingChain (factorNext n) η)).r u v := by
  rcases u with ⟨a, ⟨⟨j, q⟩, b⟩⟩
  rcases v with ⟨c, ⟨⟨k, r⟩, d⟩⟩
  have hface : j = k :=
    congrArg (fun x : ExtendedTraceCorners K n => x.1) huv
  cases hface
  have hval := congrArg (fun x : ExtendedTraceCorners K n => x.2.val) huv
  change 2 * K * q.val + (if b then 2 * K - a.val else a.val) =
    2 * K * r.val + (if d then 2 * K - c.val else c.val) at hval
  have ha : a.val ≤ K := Nat.le_of_lt_succ a.isLt
  have hc : c.val ≤ K := Nat.le_of_lt_succ c.isLt
  cases b with
  | false =>
      cases d with
      | false =>
          obtain ⟨hqr, hac⟩ := layerCornerFiber_forward_indices hK ha hc hval
          have hq : q = r := Fin.ext hqr
          have hlevel : a = c := Fin.ext hac
          rw [← hq, ← hlevel]
      | true =>
          rcases layerCornerFiber_opposite_indices hK ha hc hval with
            ⟨hqr, haK, hcK⟩ | ⟨hqr, ha0, hc0⟩
          · have hq : q = r := Fin.ext hqr
            have hA : a = Fin.last K := Fin.ext haK
            have hC : c = Fin.last K := Fin.ext hcK
            rw [← hq, hA, hC]
            exact layerCornerFiber_upper_related K (factorNext n) η ⟨j, q⟩
          · have hA : a = 0 := Fin.ext ha0
            have hC : c = 0 := Fin.ext hc0
            rw [hA, hC]
            have hnext := factorNext_eq_of_val_succ n j q r hqr
            have hrel := layerCornerFiber_lower_related K (factorNext n) η ⟨j, r⟩
            rw [hnext] at hrel
            exact Relation.EqvGen.symm _ _ hrel
  | true =>
      cases d with
      | false =>
          rcases layerCornerFiber_opposite_indices hK hc ha hval.symm with
            ⟨hrq, hcK, haK⟩ | ⟨hrq, hc0, ha0⟩
          · have hq : r = q := Fin.ext hrq
            have hA : a = Fin.last K := Fin.ext haK
            have hC : c = Fin.last K := Fin.ext hcK
            rw [hq, hA, hC]
            exact Relation.EqvGen.symm _ _
              (layerCornerFiber_upper_related K (factorNext n) η ⟨j, q⟩)
          · have hA : a = 0 := Fin.ext ha0
            have hC : c = 0 := Fin.ext hc0
            rw [hA, hC]
            have hnext := factorNext_eq_of_val_succ n j r q hrq
            have hrel := layerCornerFiber_lower_related K (factorNext n) η ⟨j, q⟩
            rw [hnext] at hrel
            exact hrel
      | true =>
          obtain ⟨hqr, hac⟩ := layerCornerFiber_reverse_indices hK ha hc hval
          have hq : q = r := Fin.ext hqr
          have hlevel : a = c := Fin.ext hac
          rw [← hq, ← hlevel]

/-- The corner map has trivial fibers after passing to the endpoint
quotient of the actual independent layer matchings. -/
theorem layerCorner_kernel_related {s : ℕ} (K : ℕ) (hK : 0 < K)
    (n : Fin s → ℕ)
    (M : {M : PerfectMatching (MixedTraceSlots K n) //
      WickQuotient.traceColorCompatible K n M})
    (u v : Fin (K + 1) × (TraceFactors n × Bool))
    (huv : layerCorner K n u = layerCorner K n v) :
    (LayerQuotient.endpointSetoid (actualMatchingChain K n M)).r u v :=
  layerCorner_fiber_related K hK n (actualLayerMatchingsEquiv K n M) u v huv

end
end GinibreProducts.Probability.LayerMatchings
