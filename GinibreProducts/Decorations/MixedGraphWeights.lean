import GinibreProducts.Decorations.MixedEdgeWeights
import GinibreProducts.Decorations.PairEndpoints
import GinibreProducts.Decorations.RetainedCornerBounds
import GinibreProducts.Decorations.MixedColorEnvelope
import GinibreProducts.Decorations.VertexDegrees
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Finite mixed-edge weights on the actual retained graph

Colors belong to actual rotation orbits, first-step signs to original
darts, edge choices to partner orbits, and corner factors to actual corner
orbits of the signed flag map.  The finite product-of-sums identity is
proved for these data.  The final bound concerns these literal mixed
edge choices and does not assert a reconstruction equivalence with a
different class of decorated maps.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations

noncomputable section
attribute [local instance] Classical.propDecidable

variable {Dart : Type} [Fintype Dart]
    (P : Ribbon.VertexPresentation.Data Dart)
    [Fintype P.RotationOrbit] [Fintype P.Pair] [Fintype (P.flagMap).Corner]

local instance mixedGraphDartsFintype (v : P.RotationOrbit) :
    Fintype (P.DartsAt v) := Subtype.fintype _

/-- Color at the specified actual incidence of a partner-orbit edge. -/
def mixedGraphEndpointColor {K : ℕ} (colors : P.RotationOrbit → Fin (K + 1))
    (e : P.Pair) (b : Bool) : Fin (K + 1) :=
  colors (P.dartVertex (P.pairEndpoint e b))

/-- Independent literal edge choices, after all actual vertex colors and
outward dart signs are fixed.  `mode e = true` selects a direct word. -/
abbrev MixedGraphEdgeData (K : ℕ) (mode : P.Pair → Bool)
    (colors : P.RotationOrbit → Fin (K + 1)) (sign : Dart → Bool) :=
  ∀ e : P.Pair, MixedEdgeData K (mixedGraphEndpointColor P colors e false)
    (mixedGraphEndpointColor P colors e true)
    (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)) (mode e)

/-- All finite mixed retained data on the given actual vertex presentation. -/
abbrev MixedGraphDecoration (K : ℕ) (mode : P.Pair → Bool) :=
  Σ colors : P.RotationOrbit → Fin (K + 1),
    Σ sign : Dart → Bool, MixedGraphEdgeData P K mode colors sign

/-- The retained corner at its actual signed-map corner orbit. -/
def mixedGraphCornerFactor {K : ℕ} (colors : P.RotationOrbit → Fin (K + 1))
    (sign : Dart → Bool) (q : (P.flagMap).Corner) : ℝ :=
  let d := P.cornerEquiv q
  retainedCornerFactor K (colors (P.dartVertex d)).val (sign d) (sign (P.rotation d))

def mixedGraphCornerProduct {K : ℕ} (colors : P.RotationOrbit → Fin (K + 1))
    (sign : Dart → Bool) : ℝ :=
  ∏ q : (P.flagMap).Corner, mixedGraphCornerFactor P colors sign q

def mixedGraphWeight {K : ℕ} (mode : P.Pair → Bool)
    (δ : MixedGraphDecoration P K mode) : ℝ :=
  (∏ e : P.Pair, mixedEdgeWeight K
    (mixedGraphEndpointColor P δ.1 e false) (mixedGraphEndpointColor P δ.1 e true)
    (δ.2.1 (P.pairEndpoint e false)) (δ.2.1 (P.pairEndpoint e true))
    (mode e) (δ.2.2 e)) * mixedGraphCornerProduct P δ.1 δ.2.1

def mixedGraphMass (K : ℕ) (mode : P.Pair → Bool) : ℝ :=
  ∑ δ : MixedGraphDecoration P K mode, mixedGraphWeight P mode δ

/-- The exact edge masses at fixed actual vertex colors and dart signs. -/
def mixedGraphEdgeMassProduct {K : ℕ} (mode : P.Pair → Bool)
    (colors : P.RotationOrbit → Fin (K + 1)) (sign : Dart → Bool) : ℝ :=
  ∏ e : P.Pair, mixedEdgeMass K (mixedGraphEndpointColor P colors e false)
    (mixedGraphEndpointColor P colors e true)
    (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)) (mode e)

def mixedGraphColorSignTerm {K : ℕ} (mode : P.Pair → Bool)
    (colors : P.RotationOrbit → Fin (K + 1)) (sign : Dart → Bool) : ℝ :=
  mixedGraphEdgeMassProduct P mode colors sign * mixedGraphCornerProduct P colors sign
omit [Fintype Dart] [Fintype P.RotationOrbit] [Fintype P.Pair] in

theorem mixedGraphCornerProduct_nonneg {K : ℕ} (hK : 0 < K)
    (colors : P.RotationOrbit → Fin (K + 1)) (sign : Dart → Bool) :
    0 ≤ mixedGraphCornerProduct P colors sign := by
  exact Finset.prod_nonneg fun q _ => retainedCornerFactor_nonneg hK _ _
omit [Fintype Dart] [Fintype P.RotationOrbit] [Fintype P.flagMap.Corner] in

theorem mixedGraphEdgeMassProduct_nonneg {K : ℕ} (hK : 0 < K)
    (mode : P.Pair → Bool) (colors : P.RotationOrbit → Fin (K + 1))
    (sign : Dart → Bool) : 0 ≤ mixedGraphEdgeMassProduct P mode colors sign := by
  exact Finset.prod_nonneg fun e _ => mixedEdgeMass_nonneg hK _ _ _ _ _

omit [Fintype Dart] [Fintype P.RotationOrbit] in

theorem mixedGraphWeight_nonneg {K : ℕ} (hK : 0 < K) (mode : P.Pair → Bool)
    (δ : MixedGraphDecoration P K mode) : 0 ≤ mixedGraphWeight P mode δ := by
  apply mul_nonneg
  · exact Finset.prod_nonneg fun e _ => mixedEdgeWeight_nonneg hK _ _ _ _ _ (δ.2.2 e)
  · exact mixedGraphCornerProduct_nonneg P hK δ.1 δ.2.1

theorem mixedGraphMass_nonneg {K : ℕ} (hK : 0 < K) (mode : P.Pair → Bool) :
    0 ≤ mixedGraphMass P K mode :=
  Finset.sum_nonneg fun δ _ => mixedGraphWeight_nonneg P hK mode δ

omit [Fintype Dart] [Fintype P.RotationOrbit] in

theorem mixedGraphColorSignTerm_nonneg {K : ℕ} (hK : 0 < K)
    (mode : P.Pair → Bool) (colors : P.RotationOrbit → Fin (K + 1))
    (sign : Dart → Bool) : 0 ≤ mixedGraphColorSignTerm P mode colors sign :=
  mul_nonneg (mixedGraphEdgeMassProduct_nonneg P hK mode colors sign)
    (mixedGraphCornerProduct_nonneg P hK colors sign)

/-- Finite edge choices really factor after fixing colors and signs.
The equality is the finite product-of-sums theorem on the actual Pair type. -/
theorem mixedGraphMass_eq_color_sign_sum (K : ℕ) (mode : P.Pair → Bool) :
    mixedGraphMass P K mode =
      ∑ colors : P.RotationOrbit → Fin (K + 1),
        ∑ sign : Dart → Bool, mixedGraphColorSignTerm P mode colors sign := by
  unfold mixedGraphMass
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro colors _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro sign _
  change (∑ choices : MixedGraphEdgeData P K mode colors sign,
    (∏ e : P.Pair, mixedEdgeWeight K
      (mixedGraphEndpointColor P colors e false) (mixedGraphEndpointColor P colors e true)
      (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true))
      (mode e) (choices e)) * mixedGraphCornerProduct P colors sign) = _
  rw [← Finset.sum_mul, ← Fintype.prod_sum]
  rfl

omit [Fintype P.RotationOrbit] [Fintype P.Pair] in
/-- Corner orbits are reindexed by their genuine dart occurrences. -/
theorem mixedGraphCornerProduct_eq_dart_product {K : ℕ}
    (colors : P.RotationOrbit → Fin (K + 1)) (sign : Dart → Bool) :
    mixedGraphCornerProduct P colors sign =
      ∏ d : Dart, retainedCornerFactor K (colors (P.dartVertex d)).val
        (sign d) (sign (P.rotation d)) := by
  unfold mixedGraphCornerProduct mixedGraphCornerFactor
  exact Equiv.prod_comp P.cornerEquiv
    (fun d : Dart => retainedCornerFactor K (colors (P.dartVertex d)).val
      (sign d) (sign (P.rotation d)))

def mixedGraphCornerDampingProduct (K : ℕ) (sign : Dart → Bool) : ℝ :=
  ∏ d : Dart, cornerSignDamping K (sign d) (sign (P.rotation d))

omit [Fintype P.RotationOrbit] [Fintype P.Pair] in

theorem mixedGraphCornerProduct_bound {K : ℕ} (hK : 0 < K)
    (colors : P.RotationOrbit → Fin (K + 1)) (sign : Dart → Bool) :
    mixedGraphCornerProduct P colors sign ≤
      Real.exp 2 ^ Fintype.card Dart * mixedGraphCornerDampingProduct P K sign := by
  rw [mixedGraphCornerProduct_eq_dart_product]
  calc
    _ ≤ ∏ d : Dart, Real.exp 2 * cornerSignDamping K (sign d) (sign (P.rotation d)) := by
      apply Finset.prod_le_prod
      · intro d _
        exact retainedCornerFactor_nonneg hK _ _
      · intro d _
        exact retainedCornerFactor_le_signDamping hK
          (Nat.le_of_lt_succ (colors (P.dartVertex d)).isLt) _ _
    _ = _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        mixedGraphCornerDampingProduct]

def mixedGraphEdgeEnvelopeProduct (K : ℕ) (sign : Dart → Bool) : ℝ :=
  ∏ e : P.Pair, mixedEdgeColorConstant * (((K : ℝ) + 1)⁻¹ *
    (if sign (P.pairEndpoint e false) then (K : ℝ) + 1 else 1) *
    (if sign (P.pairEndpoint e true) then (K : ℝ) + 1 else 1))
omit [Fintype Dart] [Fintype P.RotationOrbit] [Fintype P.flagMap.Corner] in

theorem mixedGraphEdgeEnvelopeProduct_nonneg (K : ℕ) (sign : Dart → Bool) :
    0 ≤ mixedGraphEdgeEnvelopeProduct P K sign := by
  have hr (d : Dart) : 0 ≤ (if sign d then (K : ℝ) + 1 else 1) := by
    split_ifs <;> positivity
  exact Finset.prod_nonneg fun e _ =>
    mul_nonneg mixedEdgeColorConstant_nonneg
      (mul_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity)) (hr _)) (hr _))
omit [Fintype Dart] [Fintype P.RotationOrbit] [Fintype P.flagMap.Corner] in

theorem mixedGraphEdgeMassProduct_bound {K : ℕ} (hK : 0 < K)
    (mode : P.Pair → Bool) (colors : P.RotationOrbit → Fin (K + 1))
    (sign : Dart → Bool) :
    mixedGraphEdgeMassProduct P mode colors sign ≤ mixedGraphEdgeEnvelopeProduct P K sign := by
  apply Finset.prod_le_prod
  · intro e _
    exact mixedEdgeMass_nonneg hK _ _ _ _ _
  · intro e _
    exact mixedEdgeMass_bound hK _ _ _ _ _

omit [Fintype P.RotationOrbit] [Fintype P.flagMap.Corner] in
/-- Endpoint and corner products give exactly the actual graph sign
envelope.  Both incidences of each edge are retained, also for loops. -/
theorem mixedGraphEnvelope_product_identity (K : ℕ) (sign : Dart → Bool) :
    mixedGraphEdgeEnvelopeProduct P K sign *
      (Real.exp 2 ^ Fintype.card Dart * mixedGraphCornerDampingProduct P K sign) =
      (mixedEdgeColorConstant * (Real.exp 2) ^ 2) ^ Nat.card P.Pair *
        graphSignEnvelope P K sign := by
  have hend := P.prod_darts_eq_prod_pair_endpoints
    (fun d : Dart => if sign d then (K : ℝ) + 1 else 1)
  unfold mixedGraphEdgeEnvelopeProduct mixedGraphCornerDampingProduct graphSignEnvelope
  rw [hend]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [card_dart_eq_two_mul_pair_card P]
  simp only [Fintype.card_eq_nat_card, cornerSignDamping, pow_mul, mul_pow,
    zpow_neg, zpow_natCast, inv_pow]
  ring

omit [Fintype P.RotationOrbit] in

theorem mixedGraphColorSignTerm_bound {K : ℕ} (hK : 0 < K)
    (mode : P.Pair → Bool) (colors : P.RotationOrbit → Fin (K + 1))
    (sign : Dart → Bool) :
    mixedGraphColorSignTerm P mode colors sign ≤
      (mixedEdgeColorConstant * (Real.exp 2) ^ 2) ^ Nat.card P.Pair *
        graphSignEnvelope P K sign := by
  exact (mul_le_mul (mixedGraphEdgeMassProduct_bound P hK mode colors sign)
    (mixedGraphCornerProduct_bound P hK colors sign)
    (mixedGraphCornerProduct_nonneg P hK colors sign)
    (mixedGraphEdgeEnvelopeProduct_nonneg P K sign)).trans_eq
      (mixedGraphEnvelope_product_identity P K sign)

/-- Summing the actual finite mixed data costs at most one remaining
color power per edge minus vertex.  All sign choices are included. -/
theorem mixedGraphMass_bound {K : ℕ} (hK : 0 < K) (mode : P.Pair → Bool)
    (hdeg : ∀ v : P.RotationOrbit, 3 ≤ Fintype.card (P.DartsAt v)) :
    mixedGraphMass P K mode ≤
      (4 * mixedEdgeColorConstant * (Real.exp 2) ^ 2) ^ Nat.card P.Pair *
        ((K : ℝ) + 1) ^ (Nat.card P.Pair - Fintype.card P.RotationOrbit) := by
  have hC : 0 ≤ (mixedEdgeColorConstant * (Real.exp 2) ^ 2) ^ Nat.card P.Pair :=
    pow_nonneg (mul_nonneg mixedEdgeColorConstant_nonneg (sq_nonneg _)) _
  rw [mixedGraphMass_eq_color_sign_sum]
  calc
    _ ≤ ∑ _colors : P.RotationOrbit → Fin (K + 1),
        ∑ sign : Dart → Bool,
          (mixedEdgeColorConstant * (Real.exp 2) ^ 2) ^ Nat.card P.Pair *
            graphSignEnvelope P K sign := by
      apply Finset.sum_le_sum
      intro colors _
      apply Finset.sum_le_sum
      intro sign _
      exact mixedGraphColorSignTerm_bound P hK mode colors sign
    _ = (mixedEdgeColorConstant * (Real.exp 2) ^ 2) ^ Nat.card P.Pair *
        graphColorSignEnvelopeMass P K := by
      unfold graphColorSignEnvelopeMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro colors _
      rw [Finset.mul_sum]
    _ ≤ (mixedEdgeColorConstant * (Real.exp 2) ^ 2) ^ Nat.card P.Pair *
        ((4 : ℝ) ^ Nat.card P.Pair *
          ((K : ℝ) + 1) ^ (Nat.card P.Pair - Fintype.card P.RotationOrbit)) :=
      mul_le_mul_of_nonneg_left (summed_graphSignEnvelope_le_pow P K hdeg) hC
    _ = _ := by simp only [mul_pow]; ring

/-- The degree hypothesis can be stated in the original actual flag
multigraph; the incidence-fiber degrees are a proved equality. -/
theorem mixedGraphMass_bound_of_minDegree {K : ℕ} (hK : 0 < K)
    (mode : P.Pair → Bool)
    (hdeg : ∀ v, 3 ≤ (P.flagMap).toMultigraph.degree v) :
    mixedGraphMass P K mode ≤
      (4 * mixedEdgeColorConstant * (Real.exp 2) ^ 2) ^ Nat.card P.Pair *
        ((K : ℝ) + 1) ^ (Nat.card P.Pair - Fintype.card P.RotationOrbit) :=
  mixedGraphMass_bound P hK mode (P.minDegreeThree_dartsAt hdeg)

end

end GinibreProducts.Decorations
