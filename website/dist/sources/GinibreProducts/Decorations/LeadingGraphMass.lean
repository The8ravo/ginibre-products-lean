import GinibreProducts.Decorations.GraphCoefficientEnvelope
import GinibreProducts.Decorations.SignPushforward
import GinibreProducts.Decorations.TrivalentMass

/-!
# Exact leading mass of the literal all-block graph

The finite singular multiplier restores the two terminal endpoint masses
of every pair of literal ends.  After summing the original end records,
its graph amplitude is therefore exactly the retained graph mass.

An arbitrary corner-owner equivalence assigns the actual retained-corner
occurrences to the two sides of the actual edges.  Only this bijection is
used to regroup their product.  In particular, no endpoint ownership or
orientation of the ribbon graph is assumed.  The result concerns the
literal finite data; an identity with an original decorated scheme still
requires its forest and path reconstruction.
-/

set_option autoImplicit false
open scoped BigOperators
universe u v w

namespace GinibreProducts.Decorations

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem leading_dependent_product_fiber_indicator
    {Slot : Type u} {A : Slot → Type v} {B : Type w}
    [Fintype Slot] [DecidableEq B]
    (φ : (d : Slot) → A d → B) (weight : (d : Slot) → A d → ℝ)
    (x : (d : Slot) → A d) (s : Slot → B) :
    (∏ d : Slot, if φ d (x d) = s d then weight d (x d) else 0) =
      if (fun d => φ d (x d)) = s then ∏ d : Slot, weight d (x d) else 0 := by
  classical
  by_cases h : (fun d => φ d (x d)) = s
  · rw [if_pos h]
    apply Finset.prod_congr rfl
    intro d _
    exact if_pos (congrFun h d)
  · rw [if_neg h]
    obtain ⟨d, hd⟩ : ∃ d, φ d (x d) ≠ s d := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ d) (if_neg hd)

/-- Weighted pushforward commutes with finite independent products for a
dependent family of actual choices.  Empty fibers are included. -/
theorem finiteDependentFunction_weighted_pushforward
    {Slot : Type u} {A : Slot → Type v} {B : Type w}
    [Fintype Slot] [∀ d, Fintype (A d)] [Fintype B] [DecidableEq B]
    (φ : (d : Slot) → A d → B) (weight : (d : Slot) → A d → ℝ)
    (mass : Slot → B → ℝ)
    (hm : ∀ d b, (∑ a : A d, if φ d a = b then weight d a else 0) = mass d b)
    (F : (Slot → B) → ℝ) :
    (∑ x : (d : Slot) → A d,
      (∏ d : Slot, weight d (x d)) * F (fun d => φ d (x d))) =
        ∑ s : Slot → B, (∏ d : Slot, mass d (s d)) * F s := by
  classical
  symm
  calc
    _ = ∑ s : Slot → B,
        (∑ x : (d : Slot) → A d,
          ∏ d : Slot, if φ d (x d) = s d then weight d (x d) else 0) * F s := by
      apply Finset.sum_congr rfl
      intro s _
      congr 1
      rw [← Fintype.prod_sum (ι := Slot) (κ := A)
        (fun (d : Slot) (a : A d) => if φ d a = s d then weight d a else 0)]
      apply Finset.prod_congr rfl
      intro d _
      exact (hm d (s d)).symm
    _ = ∑ s : Slot → B, ∑ x : (d : Slot) → A d,
        (∏ d : Slot, if φ d (x d) = s d then weight d (x d) else 0) * F s := by
      simp_rw [Finset.sum_mul]
    _ = ∑ x : (d : Slot) → A d, ∑ s : Slot → B,
        (∏ d : Slot, if φ d (x d) = s d then weight d (x d) else 0) * F s :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      simp_rw [leading_dependent_product_fiber_indicator]
      simp [ite_mul]

private theorem leading_directionEndMass_eq_sum_subtype (K c : ℕ) (a : Bool) :
    directionEndMass K c a =
      ∑ e : DirectionalEndData K c a, endChainWeight K c e.val := by
  rw [directionEndMass_eq_sum]
  symm
  calc
    _ = ∑ e ∈ Finset.univ.filter (fun e : EndChainData K c => endChainIsDecreasing e = a),
        endChainWeight K c e :=
      (Finset.sum_subtype _ (fun _ => by simp) _).symm
    _ = _ := by rw [Finset.sum_filter]

private theorem leading_endChainWeight_eq_raw_reversed_endpoint {K c : ℕ}
    (hc : c ≤ K) (e : EndChainData K c) :
    endChainWeight K c e = rawEndWeight K c e *
      endpointMass K (lowerColorChainEquiv K (endChainTerminalFin hc e)) :=
  endChainWeight_eq_reversed_endpoint hc e

namespace LiteralBlockEdgeData

/-- The actual finite multiplier supplies the two terminal endpoint
factors that distinguish `endChainWeight` from its raw corner product. -/
theorem multiplierAmplitude_eq_endChainWeights {K : ℕ} (d : LiteralBlockEdgeData K) :
    d.multiplierAmplitude =
      endChainWeight K d.leftColor.val d.leftEnd *
        endChainWeight K d.rightColor.val d.rightEnd *
          d.corner0.criticalMass * d.corner1.criticalMass := by
  rw [leading_endChainWeight_eq_raw_reversed_endpoint
      (Nat.le_of_lt_succ d.leftColor.isLt) d.leftEnd,
    leading_endChainWeight_eq_raw_reversed_endpoint
      (Nat.le_of_lt_succ d.rightColor.isLt) d.rightEnd]
  unfold multiplierAmplitude rawCornerMass multiplierMassMatrix leftIndex rightIndex
  ring

end LiteralBlockEdgeData

private theorem leading_sum_block_endWeights (K : ℕ)
    (x y : Fin (K + 1)) (a b : Bool) :
    (∑ q : BlockData K x y a b,
      endChainWeight K x.val q.1.val * endChainWeight K y.val q.2.val) =
        directionEndMass K x.val a * directionEndMass K y.val b := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [← leading_directionEndMass_eq_sum_subtype,
    ← leading_directionEndMass_eq_sum_subtype]

section ActualGraph

variable {Dart : Type} [Fintype Dart]
    (P : Ribbon.VertexPresentation.Data Dart)
    [Fintype P.RotationOrbit] [Fintype P.Pair] [Fintype (P.flagMap).Corner]
    (cornerOwner : P.Pair × Bool ≃ Dart)

local instance leadingGraphDartsFintype (v : P.RotationOrbit) :
    Fintype (P.DartsAt v) := Subtype.fintype _

/-- The genuine finite all-block singular-multiplier amplitude sum. -/
def leadingGraphMass (K : ℕ) : ℝ :=
  ∑ δ : MixedGraphDecoration P K (fun _ => false),
    ∏ e : P.Pair,
      (graphLiteralBlock P cornerOwner δ.1 δ.2.1 e (δ.2.2 e)).multiplierAmplitude

/-- The common color/sign expression, after summing actual end records. -/
def leadingColorSignTerm (K : ℕ) (colors : P.RotationOrbit → Fin (K + 1))
    (sign : Dart → Bool) : ℝ :=
  (∏ d : Dart, directionEndMass K (colors (P.dartVertex d)).val (sign d)) *
    mixedGraphCornerProduct P colors sign

omit [Fintype P.RotationOrbit] in

private theorem leading_prod_owned_corners {K : ℕ}
    (colors : P.RotationOrbit → Fin (K + 1)) (sign : Dart → Bool) :
    (∏ e : P.Pair,
      (graphLiteralCorner P colors sign (cornerOwner (e, false))).criticalMass *
        (graphLiteralCorner P colors sign (cornerOwner (e, true))).criticalMass) =
          mixedGraphCornerProduct P colors sign := by
  calc
    _ = ∏ p : P.Pair × Bool,
        (graphLiteralCorner P colors sign (cornerOwner p)).criticalMass := by
      rw [Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro e _
      rw [Fintype.prod_bool, mul_comm]
    _ = ∏ d : Dart, (graphLiteralCorner P colors sign d).criticalMass :=
      cornerOwner.prod_comp (fun d : Dart =>
        (graphLiteralCorner P colors sign d).criticalMass)
    _ = _ := by
      rw [mixedGraphCornerProduct_eq_dart_product] ; rfl
omit [Fintype Dart] [Fintype P.RotationOrbit] [Fintype P.Pair] [Fintype P.flagMap.Corner] in

private theorem leading_sum_graphLiteralBlock_amplitudes {K : ℕ}
    (colors : P.RotationOrbit → Fin (K + 1)) (sign : Dart → Bool) (e : P.Pair) :
    (∑ q : BlockData K (mixedGraphEndpointColor P colors e false)
        (mixedGraphEndpointColor P colors e true)
        (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)),
      (graphLiteralBlock P cornerOwner colors sign e q).multiplierAmplitude) =
      directionEndMass K (mixedGraphEndpointColor P colors e false).val
        (sign (P.pairEndpoint e false)) *
      directionEndMass K (mixedGraphEndpointColor P colors e true).val
        (sign (P.pairEndpoint e true)) *
      (graphLiteralCorner P colors sign (cornerOwner (e, false))).criticalMass *
      (graphLiteralCorner P colors sign (cornerOwner (e, true))).criticalMass := by
  calc
    _ = ∑ q : BlockData K (mixedGraphEndpointColor P colors e false)
        (mixedGraphEndpointColor P colors e true)
        (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)),
        endChainWeight K (mixedGraphEndpointColor P colors e false).val q.1.val *
          endChainWeight K (mixedGraphEndpointColor P colors e true).val q.2.val *
          (graphLiteralCorner P colors sign (cornerOwner (e, false))).criticalMass *
          (graphLiteralCorner P colors sign (cornerOwner (e, true))).criticalMass := by
      apply Finset.sum_congr rfl
      intro q _
      exact (graphLiteralBlock P cornerOwner colors sign e q).multiplierAmplitude_eq_endChainWeights
    _ = (∑ q : BlockData K (mixedGraphEndpointColor P colors e false)
        (mixedGraphEndpointColor P colors e true)
        (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)),
        endChainWeight K (mixedGraphEndpointColor P colors e false).val q.1.val *
          endChainWeight K (mixedGraphEndpointColor P colors e true).val q.2.val) *
          (graphLiteralCorner P colors sign (cornerOwner (e, false))).criticalMass *
          (graphLiteralCorner P colors sign (cornerOwner (e, true))).criticalMass := by
      rw [Finset.sum_mul, Finset.sum_mul]
    _ = _ := by rw [leading_sum_block_endWeights]

omit [Fintype P.RotationOrbit] in

private theorem leading_edgeChoices_sum {K : ℕ}
    (colors : P.RotationOrbit → Fin (K + 1)) (sign : Dart → Bool) :
    (∑ choices : MixedGraphEdgeData P K (fun _ => false) colors sign,
      ∏ e : P.Pair,
        (graphLiteralBlock P cornerOwner colors sign e (choices e)).multiplierAmplitude) =
          leadingColorSignTerm P K colors sign := by
  calc
    _ = ∏ e : P.Pair,
        ∑ q : BlockData K (mixedGraphEndpointColor P colors e false)
          (mixedGraphEndpointColor P colors e true)
          (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)),
            (graphLiteralBlock P cornerOwner colors sign e q).multiplierAmplitude :=
      (Fintype.prod_sum (ι := P.Pair) (R := ℝ)
        (κ := fun e : P.Pair => BlockData K (mixedGraphEndpointColor P colors e false)
          (mixedGraphEndpointColor P colors e true)
          (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)))
        (fun e q => (graphLiteralBlock P cornerOwner colors sign e q).multiplierAmplitude)).symm
    _ = ∏ e : P.Pair,
        directionEndMass K (mixedGraphEndpointColor P colors e false).val
          (sign (P.pairEndpoint e false)) *
        directionEndMass K (mixedGraphEndpointColor P colors e true).val
          (sign (P.pairEndpoint e true)) *
        (graphLiteralCorner P colors sign (cornerOwner (e, false))).criticalMass *
        (graphLiteralCorner P colors sign (cornerOwner (e, true))).criticalMass := by
      apply Finset.prod_congr rfl
      intro e _
      exact leading_sum_graphLiteralBlock_amplitudes P cornerOwner colors sign e
    _ = (∏ e : P.Pair,
        directionEndMass K (mixedGraphEndpointColor P colors e false).val
          (sign (P.pairEndpoint e false)) *
        directionEndMass K (mixedGraphEndpointColor P colors e true).val
          (sign (P.pairEndpoint e true))) *
      ∏ e : P.Pair,
        (graphLiteralCorner P colors sign (cornerOwner (e, false))).criticalMass *
          (graphLiteralCorner P colors sign (cornerOwner (e, true))).criticalMass := by
      simp only [Finset.prod_mul_distrib]
      ring
    _ = _ := by
      simp only [mixedGraphEndpointColor]
      rw [← P.prod_darts_eq_prod_pair_endpoints (fun d : Dart =>
        directionEndMass K (colors (P.dartVertex d)).val (sign d)),
        leading_prod_owned_corners P cornerOwner colors sign] ; rfl

theorem leadingGraphMass_eq_color_sign_sum (K : ℕ) :
    leadingGraphMass P cornerOwner K =
      ∑ colors : P.RotationOrbit → Fin (K + 1),
        ∑ sign : Dart → Bool, leadingColorSignTerm P K colors sign := by
  unfold leadingGraphMass
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro colors _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro sign _
  exact leading_edgeChoices_sum P cornerOwner colors sign

omit [Fintype P.Pair] in

/-- The dependent pushforward applies to actual dart end records, whose
color-dependent types vary from one retained vertex to another. -/
theorem retainedGraphMass_eq_leadingColorSign_sum (K : ℕ) :
    retainedGraphMass P K =
      ∑ colors : P.RotationOrbit → Fin (K + 1),
        ∑ sign : Dart → Bool, leadingColorSignTerm P K colors sign := by
  unfold retainedGraphMass
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro colors _
  change (∑ ends : ∀ d : Dart, EndChainData K (colors (P.dartVertex d)).val,
      retainedGraphWeight P ⟨colors, ends⟩) =
    ∑ sign : Dart → Bool, leadingColorSignTerm P K colors sign
  calc
    _ = ∑ ends : ∀ d : Dart, EndChainData K (colors (P.dartVertex d)).val,
        (∏ d : Dart, endChainWeight K (colors (P.dartVertex d)).val (ends d)) *
          mixedGraphCornerProduct P colors (fun d => endChainIsDecreasing (ends d)) := by
      apply Finset.sum_congr rfl
      intro ends _
      rw [retainedGraphWeight_eq_dart_products,
        mixedGraphCornerProduct_eq_dart_product] ; rfl
    _ = _ :=
      finiteDependentFunction_weighted_pushforward
        (A := fun d : Dart => EndChainData K (colors (P.dartVertex d)).val)
        (fun _ e => endChainIsDecreasing e)
        (fun d e => endChainWeight K (colors (P.dartVertex d)).val e)
        (fun d b => directionEndMass K (colors (P.dartVertex d)).val b)
        (fun d b => (directionEndMass_eq_sum K (colors (P.dartVertex d)).val b).symm)
        (fun sign => mixedGraphCornerProduct P colors sign)

/-- The leading finite multiplier mass closes to the actual retained
graph mass, for every bijective ownership of the retained corners. -/
theorem leadingGraphMass_eq_retainedGraphMass (K : ℕ) :
    leadingGraphMass P cornerOwner K = retainedGraphMass P K := by
  rw [leadingGraphMass_eq_color_sign_sum, retainedGraphMass_eq_leadingColorSign_sum]

theorem leadingGraphMass_cornerOwner_independent
    (otherOwner : P.Pair × Bool ≃ Dart) (K : ℕ) :
    leadingGraphMass P cornerOwner K = leadingGraphMass P otherOwner K := by
  rw [leadingGraphMass_eq_retainedGraphMass, leadingGraphMass_eq_retainedGraphMass]
omit [Fintype P.flagMap.Corner] in

theorem leadingGraphMass_nonneg {K : ℕ} (hK : 0 < K) :
    0 ≤ leadingGraphMass P cornerOwner K := by
  exact Finset.sum_nonneg fun δ _ => Finset.prod_nonneg fun e _ =>
    (graphLiteralBlock P cornerOwner δ.1 δ.2.1 e (δ.2.2 e)).multiplierAmplitude_nonneg hK

/-- The exact trivalent leading constant follows from the proved literal
retained-vertex masses, rather than from a supplied vertex mass. -/
theorem leadingGraphMass_trivalent {K : ℕ} (hK : 0 < K)
    (hcard : ∀ v : P.RotationOrbit, Fintype.card (P.DartsAt v) = 3)
    (hrot : ∀ d : Dart, P.rotation d ≠ d ∧ P.rotation (P.rotation d) ≠ d) :
    leadingGraphMass P cornerOwner K =
      (((K : ℝ) + 1) ^ 2 / 2) ^ Fintype.card P.RotationOrbit := by
  rw [leadingGraphMass_eq_retainedGraphMass]
  exact retainedGraphMass_trivalent P hK hcard hrot

end ActualGraph
end
end GinibreProducts.Decorations
