import GinibreProducts.Decorations.MixedGraphWeights
import GinibreProducts.Decorations.LiteralSingularCoefficient

/-!
# The finite coefficient envelope on the actual retained graph

The colors, signs, partner-orbit edges, literal direct words, and literal
block ends are those of `MixedGraphWeights`.  An explicit equivalence assigns
one actual retained corner to each side.  The normalized coefficient array is a
finite sum of products of the corresponding genuine edge series.

The final estimate has no coefficient-bound hypothesis.  Identifying this
array with the coefficient of an original decorated scheme still requires
the weight-preserving forest and path reconstruction.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations
noncomputable section
attribute [local instance] Classical.propDecidable

variable {Dart : Type} [Fintype Dart]
    (P : Ribbon.VertexPresentation.Data Dart)
    [Fintype P.RotationOrbit] [Fintype P.Pair] [Fintype (P.flagMap).Corner]
    (cornerOwner : P.Pair × Bool ≃ Dart)

local instance graphCoefficientDartsFintype (v : P.RotationOrbit) :
    Fintype (P.DartsAt v) := Subtype.fintype _

/-- The one actual retained-corner occurrence following this dart. -/
def graphLiteralCorner {K : ℕ} (colors : P.RotationOrbit → Fin (K + 1))
    (sign : Dart → Bool) (d : Dart) : LiteralRetainedCorner K where
  color := colors (P.dartVertex d)
  first := sign d
  second := sign (P.rotation d)

def graphLiteralBlock {K : ℕ} (colors : P.RotationOrbit → Fin (K + 1))
    (sign : Dart → Bool) (e : P.Pair)
    (q : BlockData K (mixedGraphEndpointColor P colors e false)
      (mixedGraphEndpointColor P colors e true)
      (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true))) :
    LiteralBlockEdgeData K where
  leftColor := mixedGraphEndpointColor P colors e false
  rightColor := mixedGraphEndpointColor P colors e true
  leftEnd := q.1.val
  rightEnd := q.2.val
  corner0 := graphLiteralCorner P colors sign (cornerOwner (e, false))
  corner1 := graphLiteralCorner P colors sign (cornerOwner (e, true))

def graphLiteralDirect {K : ℕ} (colors : P.RotationOrbit → Fin (K + 1))
    (sign : Dart → Bool) (e : P.Pair)
    (q : DirectChainData K (mixedGraphEndpointColor P colors e false)
      (mixedGraphEndpointColor P colors e true)
      (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true))) :
    LiteralDirectEdgeData K where
  word := q.val
  corner0 := graphLiteralCorner P colors sign (cornerOwner (e, false))
  corner1 := graphLiteralCorner P colors sign (cornerOwner (e, true))

/-- This is exactly an actual mixed edge weight times its two separate
retained-corner factors, including both incidences of a loop. -/
def graphLiteralEdgeMass {K : ℕ} (colors : P.RotationOrbit → Fin (K + 1))
    (sign : Dart → Bool) (e : P.Pair) (direct : Bool)
    (q : MixedEdgeData K (mixedGraphEndpointColor P colors e false)
      (mixedGraphEndpointColor P colors e true)
      (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)) direct) : ℝ :=
  mixedEdgeWeight K (mixedGraphEndpointColor P colors e false)
    (mixedGraphEndpointColor P colors e true)
    (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)) direct q *
      (graphLiteralCorner P colors sign (cornerOwner (e, false))).criticalMass *
      (graphLiteralCorner P colors sign (cornerOwner (e, true))).criticalMass
omit [Fintype Dart] [Fintype P.RotationOrbit] [Fintype P.Pair] [Fintype P.flagMap.Corner] in

theorem graphLiteralEdgeMass_nonneg {K : ℕ} (hK : 0 < K)
    (colors : P.RotationOrbit → Fin (K + 1)) (sign : Dart → Bool)
    (e : P.Pair) (direct : Bool)
    (q : MixedEdgeData K (mixedGraphEndpointColor P colors e false)
      (mixedGraphEndpointColor P colors e true)
      (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)) direct) :
    0 ≤ graphLiteralEdgeMass P cornerOwner colors sign e direct q :=
  mul_nonneg (mul_nonneg (mixedEdgeWeight_nonneg hK _ _ _ _ direct q)
    (LiteralRetainedCorner.criticalMass_nonneg hK _))
      (LiteralRetainedCorner.criticalMass_nonneg hK _)
omit [Fintype Dart] [Fintype P.RotationOrbit] [Fintype P.Pair] [Fintype P.flagMap.Corner] in

theorem graphLiteralBlock_mass {K : ℕ}
    (colors : P.RotationOrbit → Fin (K + 1)) (sign : Dart → Bool) (e : P.Pair)
    (q : BlockData K (mixedGraphEndpointColor P colors e false)
      (mixedGraphEndpointColor P colors e true)
      (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true))) :
    (graphLiteralBlock P cornerOwner colors sign e q).rawCornerMass / ((K : ℝ) + 1) =
      graphLiteralEdgeMass P cornerOwner colors sign e false q := by
  unfold graphLiteralBlock LiteralBlockEdgeData.rawCornerMass
    graphLiteralEdgeMass mixedEdgeWeight
  ring
omit [Fintype Dart] [Fintype P.RotationOrbit] [Fintype P.Pair] [Fintype P.flagMap.Corner] in

theorem graphLiteralDirect_mass {K : ℕ}
    (colors : P.RotationOrbit → Fin (K + 1)) (sign : Dart → Bool) (e : P.Pair)
    (q : DirectChainData K (mixedGraphEndpointColor P colors e false)
      (mixedGraphEndpointColor P colors e true)
      (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true))) :
    (graphLiteralDirect P cornerOwner colors sign e q).amplitude =
      graphLiteralEdgeMass P cornerOwner colors sign e true q := rfl

/-- `regular = true` selects a regular chain entry.  The direct branch
will only be admitted on regular edges. -/
def graphLiteralEdgeSeries {K : ℕ} (colors : P.RotationOrbit → Fin (K + 1))
    (sign : Dart → Bool) (e : P.Pair) (regular : Bool) :
    (direct : Bool) → MixedEdgeData K (mixedGraphEndpointColor P colors e false)
      (mixedGraphEndpointColor P colors e true)
      (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)) direct →
        BivariateSeries ℝ
  | false, q => if regular then (graphLiteralBlock P cornerOwner colors sign e q).regularSeries
      else (graphLiteralBlock P cornerOwner colors sign e q).singularSeries
  | true, q => (graphLiteralDirect P cornerOwner colors sign e q).series

def graphLiteralEdgeKernel (regular : Bool) (x y : ℕ) : ℝ :=
  if regular then sideWeight x * sideWeight y else sideWeight (x + y)

theorem graphLiteralEdgeKernel_nonneg (regular : Bool) (x y : ℕ) :
    0 ≤ graphLiteralEdgeKernel regular x y := by
  cases regular
  · exact sideWeight_nonneg _
  · exact mul_nonneg (sideWeight_nonneg _) (sideWeight_nonneg _)
omit [Fintype Dart] [Fintype P.RotationOrbit] [Fintype P.Pair] [Fintype P.flagMap.Corner] in

theorem graphLiteralEdgeSeries_weightedTerm_nonneg {K : ℕ} (hK : 0 < K)
    (colors : P.RotationOrbit → Fin (K + 1)) (sign : Dart → Bool)
    (e : P.Pair) (regular direct : Bool)
    (q : MixedEdgeData K (mixedGraphEndpointColor P colors e false)
      (mixedGraphEndpointColor P colors e true)
      (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)) direct)
    (x y : ℕ) :
    0 ≤ bivariateWeightedTerm (rho K)
      (graphLiteralEdgeSeries P cornerOwner colors sign e regular direct q) (x, y) := by
  cases direct
  · cases regular
    · exact (graphLiteralBlock P cornerOwner colors sign e q).singularSeries_weightedTerm_nonneg hK x y
    · exact (graphLiteralBlock P cornerOwner colors sign e q).regularSeries_weightedTerm_nonneg hK x y
  · exact (graphLiteralDirect P cornerOwner colors sign e q).series_weightedTerm_nonneg hK x y

omit [Fintype Dart] [Fintype P.RotationOrbit] [Fintype P.Pair] [Fintype P.flagMap.Corner] in
/-- All three literal branches have the same actual edge amplitude and
the appropriate regular or singular coefficient kernel. -/
theorem graphLiteralEdgeSeries_weightedCoefficient_bound {K : ℕ} (hK : 0 < K)
    (colors : P.RotationOrbit → Fin (K + 1)) (sign : Dart → Bool)
    (e : P.Pair) (regular direct : Bool)
    (hmode : direct = true → regular = true)
    (q : MixedEdgeData K (mixedGraphEndpointColor P colors e false)
      (mixedGraphEndpointColor P colors e true)
      (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)) direct)
    (x y : ℕ) :
    bivariateWeightedTerm (rho K)
      (graphLiteralEdgeSeries P cornerOwner colors sign e regular direct q) (x, y) ≤
        literalEdgeCoefficientConstant * graphLiteralEdgeMass P cornerOwner colors sign e direct q *
          graphLiteralEdgeKernel regular x y := by
  cases direct
  · cases regular
    · have h := (graphLiteralBlock P cornerOwner colors sign e q).singularSeries_weightedCoefficient_raw_bound hK x y
      rw [graphLiteralBlock_mass P cornerOwner colors sign e q] at h
      exact h
    · have h := (graphLiteralBlock P cornerOwner colors sign e q).regularSeries_weightedCoefficient_inverse_bound hK x y
      rw [graphLiteralBlock_mass P cornerOwner colors sign e q] at h
      change _ ≤ literalEdgeCoefficientConstant *
        graphLiteralEdgeMass P cornerOwner colors sign e false q * (sideWeight x * sideWeight y)
      calc
        _ ≤ sideFiniteCoefficientConstant ^ 2 *
            graphLiteralEdgeMass P cornerOwner colors sign e false q * sideWeight x * sideWeight y := h
        _ ≤ _ := by
          simp only [mul_assoc]
          exact mul_le_mul_of_nonneg_right
            sideFiniteCoefficientConstant_sq_le_literalEdgeCoefficientConstant
            (mul_nonneg (graphLiteralEdgeMass_nonneg P cornerOwner hK colors sign e false q)
              (mul_nonneg (sideWeight_nonneg _) (sideWeight_nonneg _)))
  · have hr : regular = true := hmode rfl
    subst regular
    have h := (graphLiteralDirect P cornerOwner colors sign e q).series_weightedCoefficient_bound hK x y
    rw [graphLiteralDirect_mass P cornerOwner colors sign e q] at h
    change _ ≤ literalEdgeCoefficientConstant *
      graphLiteralEdgeMass P cornerOwner colors sign e true q * (sideWeight x * sideWeight y)
    calc
      _ ≤ sideFiniteCoefficientConstant ^ 2 *
          graphLiteralEdgeMass P cornerOwner colors sign e true q * sideWeight x * sideWeight y := h
      _ ≤ _ := by
        simp only [mul_assoc]
        exact mul_le_mul_of_nonneg_right
          sideFiniteCoefficientConstant_sq_le_literalEdgeCoefficientConstant
          (mul_nonneg (graphLiteralEdgeMass_nonneg P cornerOwner hK colors sign e true q)
            (mul_nonneg (sideWeight_nonneg _) (sideWeight_nonneg _)))

omit [Fintype P.RotationOrbit] in
/-- Regrouping the retained-corner product by actual edge incidences gives
the original mixed graph weight, with no extra corner factor. -/
theorem prod_graphLiteralEdgeMass {K : ℕ} (mode : P.Pair → Bool)
    (δ : MixedGraphDecoration P K mode) :
    (∏ e : P.Pair, graphLiteralEdgeMass P cornerOwner δ.1 δ.2.1 e (mode e) (δ.2.2 e)) =
      mixedGraphWeight P mode δ := by
  have hc : (∏ d : Dart, (graphLiteralCorner P δ.1 δ.2.1 d).criticalMass) =
      ∏ e : P.Pair,
        (graphLiteralCorner P δ.1 δ.2.1 (cornerOwner (e, false))).criticalMass *
          (graphLiteralCorner P δ.1 δ.2.1 (cornerOwner (e, true))).criticalMass := by
    calc
      _ = ∏ p : P.Pair × Bool,
          (graphLiteralCorner P δ.1 δ.2.1 (cornerOwner p)).criticalMass :=
        (cornerOwner.prod_comp _).symm
      _ = _ := by
        rw [Fintype.prod_prod_type]
        apply Finset.prod_congr rfl
        intro e he
        rw [Fintype.prod_bool, mul_comm]
  have hcorner : (∏ d : Dart, (graphLiteralCorner P δ.1 δ.2.1 d).criticalMass) =
      mixedGraphCornerProduct P δ.1 δ.2.1 := by
    rw [mixedGraphCornerProduct_eq_dart_product]
    rfl
  unfold graphLiteralEdgeMass mixedGraphWeight
  calc
    _ = (∏ e : P.Pair, mixedEdgeWeight K
        (mixedGraphEndpointColor P δ.1 e false) (mixedGraphEndpointColor P δ.1 e true)
        (δ.2.1 (P.pairEndpoint e false)) (δ.2.1 (P.pairEndpoint e true))
        (mode e) (δ.2.2 e)) *
      ∏ e : P.Pair,
        ((graphLiteralCorner P δ.1 δ.2.1 (cornerOwner (e, false))).criticalMass *
          (graphLiteralCorner P δ.1 δ.2.1 (cornerOwner (e, true))).criticalMass) := by
      simp only [Finset.prod_mul_distrib]
      ring
    _ = _ := by rw [← hc, hcorner]

/-- The concrete normalized coefficient array for one fixed direct-edge
mode.  Side counts are indexed by the two distinct incidences of each edge. -/
def literalMixedGraphCoefficient (K : ℕ) (regular mode : P.Pair → Bool)
    (m : P.Pair × Bool → ℕ) : ℝ :=
  ∑ δ : MixedGraphDecoration P K mode,
    ∏ e : P.Pair, bivariateWeightedTerm (rho K)
      (graphLiteralEdgeSeries P cornerOwner δ.1 δ.2.1 e (regular e) (mode e) (δ.2.2 e))
        (m (e, false), m (e, true))

omit [Fintype P.flagMap.Corner] in

theorem literalMixedGraphCoefficient_nonneg {K : ℕ} (hK : 0 < K)
    (regular mode : P.Pair → Bool) (m : P.Pair × Bool → ℕ) :
    0 ≤ literalMixedGraphCoefficient P cornerOwner K regular mode m := by
  exact Finset.sum_nonneg fun δ _ => Finset.prod_nonneg fun e _ =>
    graphLiteralEdgeSeries_weightedTerm_nonneg P cornerOwner hK δ.1 δ.2.1 e _ _ _ _ _

/-- Before the color sum, the coefficient envelope keeps the exact mixed
graph mass.  Every bound on a local coefficient is proved above. -/
theorem literalMixedGraphCoefficient_le_mass {K : ℕ} (hK : 0 < K)
    (regular mode : P.Pair → Bool)
    (hmode : ∀ e, mode e = true → regular e = true)
    (m : P.Pair × Bool → ℕ) :
    literalMixedGraphCoefficient P cornerOwner K regular mode m ≤
      literalEdgeCoefficientConstant ^ Nat.card P.Pair * mixedGraphMass P K mode *
        ∏ e : P.Pair, graphLiteralEdgeKernel (regular e) (m (e, false)) (m (e, true)) := by
  unfold literalMixedGraphCoefficient mixedGraphMass
  calc
    _ ≤ ∑ δ : MixedGraphDecoration P K mode,
        ∏ e : P.Pair, literalEdgeCoefficientConstant *
          graphLiteralEdgeMass P cornerOwner δ.1 δ.2.1 e (mode e) (δ.2.2 e) *
            graphLiteralEdgeKernel (regular e) (m (e, false)) (m (e, true)) := by
      apply Finset.sum_le_sum
      intro δ hδ
      apply Finset.prod_le_prod
      · intro e he
        exact graphLiteralEdgeSeries_weightedTerm_nonneg P cornerOwner hK δ.1 δ.2.1 e _ _ _ _ _
      · intro e he
        exact graphLiteralEdgeSeries_weightedCoefficient_bound P cornerOwner hK δ.1 δ.2.1 e
          (regular e) (mode e) (hmode e) (δ.2.2 e) _ _
    _ = ∑ δ : MixedGraphDecoration P K mode,
        literalEdgeCoefficientConstant ^ Nat.card P.Pair * mixedGraphWeight P mode δ *
          ∏ e : P.Pair, graphLiteralEdgeKernel (regular e) (m (e, false)) (m (e, true)) := by
      apply Finset.sum_congr rfl
      intro δ hδ
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card,
        prod_graphLiteralEdgeMass]
    _ = _ := by simp only [Finset.sum_mul, Finset.mul_sum]

def literalGraphCoefficientConstant : ℝ :=
  literalEdgeCoefficientConstant * (4 * mixedEdgeColorConstant * (Real.exp 2) ^ 2)

theorem literalGraphCoefficientConstant_pos : 0 < literalGraphCoefficientConstant := by
  unfold literalGraphCoefficientConstant
  exact mul_pos literalEdgeCoefficientConstant_pos
    (mul_pos (mul_pos (by norm_num) mixedEdgeColorConstant_pos) (sq_pos_of_pos (Real.exp_pos _)))

/-- The finite color and sign sum supplies the required exponent E-V. -/
theorem literalMixedGraphCoefficient_bound {K : ℕ} (hK : 0 < K)
    (regular mode : P.Pair → Bool)
    (hmode : ∀ e, mode e = true → regular e = true)
    (hdeg : ∀ v : P.RotationOrbit, 3 ≤ Fintype.card (P.DartsAt v))
    (m : P.Pair × Bool → ℕ) :
    literalMixedGraphCoefficient P cornerOwner K regular mode m ≤
      literalGraphCoefficientConstant ^ Nat.card P.Pair *
        ((K : ℝ) + 1) ^ (Nat.card P.Pair - Fintype.card P.RotationOrbit) *
          ∏ e : P.Pair, graphLiteralEdgeKernel (regular e) (m (e, false)) (m (e, true)) := by
  have hkernel : 0 ≤ ∏ e : P.Pair,
      graphLiteralEdgeKernel (regular e) (m (e, false)) (m (e, true)) :=
    Finset.prod_nonneg fun e _ => graphLiteralEdgeKernel_nonneg _ _ _
  calc
    _ ≤ literalEdgeCoefficientConstant ^ Nat.card P.Pair * mixedGraphMass P K mode *
        ∏ e : P.Pair, graphLiteralEdgeKernel (regular e) (m (e, false)) (m (e, true)) :=
      literalMixedGraphCoefficient_le_mass P cornerOwner hK regular mode hmode m
    _ ≤ literalEdgeCoefficientConstant ^ Nat.card P.Pair *
        ((4 * mixedEdgeColorConstant * (Real.exp 2) ^ 2) ^ Nat.card P.Pair *
          ((K : ℝ) + 1) ^ (Nat.card P.Pair - Fintype.card P.RotationOrbit)) *
        ∏ e : P.Pair, graphLiteralEdgeKernel (regular e) (m (e, false)) (m (e, true)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mixedGraphMass_bound P hK mode hdeg)
          (pow_nonneg literalEdgeCoefficientConstant_pos.le _)) hkernel
    _ = _ := by unfold literalGraphCoefficientConstant; rw [mul_pow]; ring

/-- A direct word may replace only a regular edge, as in the fixed-J split. -/
abbrev RegularDirectMode (regular : P.Pair → Bool) :=
  {mode : P.Pair → Bool // ∀ e, mode e = true → regular e = true}

def literalFixedRegularCoefficient (K : ℕ) (regular : P.Pair → Bool)
    (m : P.Pair × Bool → ℕ) : ℝ :=
  ∑ mode : RegularDirectMode P regular,
    literalMixedGraphCoefficient P cornerOwner K regular mode.val m

omit [Fintype P.flagMap.Corner] in

theorem literalFixedRegularCoefficient_nonneg {K : ℕ} (hK : 0 < K)
    (regular : P.Pair → Bool) (m : P.Pair × Bool → ℕ) :
    0 ≤ literalFixedRegularCoefficient P cornerOwner K regular m := by
  exact Finset.sum_nonneg fun mode hmode =>
    literalMixedGraphCoefficient_nonneg P cornerOwner hK regular mode.val m

/-- With no regular edge, the only admissible direct mode is all block. -/
def regularFalseDirectMode : RegularDirectMode P (fun _ => false) :=
  ⟨fun _ => false, by intro e he; simp at he⟩
omit [Fintype Dart] [Fintype P.RotationOrbit] [Fintype P.Pair] [Fintype P.flagMap.Corner] in

theorem regularFalseDirectMode_unique
    (mode : RegularDirectMode P (fun _ => false)) :
    mode = regularFalseDirectMode P := by
  apply Subtype.ext
  funext e
  cases he : mode.val e
  · rfl
  · have h := mode.property e he
    simp at h

omit [Fintype P.flagMap.Corner] in
/-- The zero-regular-set array is exactly the product of the genuine
singular block series, after the unique all-block mode has been selected. -/
theorem literalFixedRegularCoefficient_zero_regular (K : ℕ)
    (m : P.Pair × Bool → ℕ) :
    literalFixedRegularCoefficient P cornerOwner K (fun _ => false) m =
      ∑ δ : MixedGraphDecoration P K (fun _ => false),
        ∏ e : P.Pair, bivariateWeightedTerm (rho K)
          ((graphLiteralBlock P cornerOwner δ.1 δ.2.1 e (δ.2.2 e)).multiplierSeries *
            bivariateFussPsi K) (m (e, false), m (e, true)) := by
  unfold literalFixedRegularCoefficient
  rw [Finset.sum_eq_single (regularFalseDirectMode P)]
  · rfl
  · intro mode hmode hne
    exact False.elim (hne (regularFalseDirectMode_unique P mode))
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))
omit [Fintype Dart] [Fintype P.RotationOrbit] [Fintype P.flagMap.Corner] in

theorem card_regularDirectMode_le (regular : P.Pair → Bool) :
    Fintype.card (RegularDirectMode P regular) ≤ 2 ^ Nat.card P.Pair := by
  calc
    _ ≤ Fintype.card (P.Pair → Bool) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    _ = _ := by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_eq_nat_card]

/-- The full fixed-regular-set envelope for the explicit finite edge
coefficient array.  Its constant is independent of every color and side count. -/
theorem literalFixedRegularCoefficient_bound {K : ℕ} (hK : 0 < K)
    (regular : P.Pair → Bool)
    (hdeg : ∀ v : P.RotationOrbit, 3 ≤ Fintype.card (P.DartsAt v))
    (m : P.Pair × Bool → ℕ) :
    literalFixedRegularCoefficient P cornerOwner K regular m ≤
      (2 * literalGraphCoefficientConstant) ^ Nat.card P.Pair *
        ((K : ℝ) + 1) ^ (Nat.card P.Pair - Fintype.card P.RotationOrbit) *
          ∏ e : P.Pair, graphLiteralEdgeKernel (regular e) (m (e, false)) (m (e, true)) := by
  have htarget : 0 ≤ literalGraphCoefficientConstant ^ Nat.card P.Pair *
      ((K : ℝ) + 1) ^ (Nat.card P.Pair - Fintype.card P.RotationOrbit) *
        ∏ e : P.Pair, graphLiteralEdgeKernel (regular e) (m (e, false)) (m (e, true)) := by
    exact mul_nonneg
      (mul_nonneg (pow_nonneg literalGraphCoefficientConstant_pos.le _) (by positivity))
      (Finset.prod_nonneg fun e _ => graphLiteralEdgeKernel_nonneg _ _ _)
  unfold literalFixedRegularCoefficient
  calc
    _ ≤ ∑ _mode : RegularDirectMode P regular,
        literalGraphCoefficientConstant ^ Nat.card P.Pair *
          ((K : ℝ) + 1) ^ (Nat.card P.Pair - Fintype.card P.RotationOrbit) *
            ∏ e : P.Pair, graphLiteralEdgeKernel (regular e) (m (e, false)) (m (e, true)) := by
      apply Finset.sum_le_sum
      intro mode hmode
      exact literalMixedGraphCoefficient_bound P cornerOwner hK regular mode.val mode.property hdeg m
    _ = (Fintype.card (RegularDirectMode P regular) : ℝ) *
        (literalGraphCoefficientConstant ^ Nat.card P.Pair *
          ((K : ℝ) + 1) ^ (Nat.card P.Pair - Fintype.card P.RotationOrbit) *
            ∏ e : P.Pair, graphLiteralEdgeKernel (regular e) (m (e, false)) (m (e, true))) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ Nat.card P.Pair *
        (literalGraphCoefficientConstant ^ Nat.card P.Pair *
          ((K : ℝ) + 1) ^ (Nat.card P.Pair - Fintype.card P.RotationOrbit) *
            ∏ e : P.Pair, graphLiteralEdgeKernel (regular e) (m (e, false)) (m (e, true))) := by
      apply mul_le_mul_of_nonneg_right _ htarget
      exact_mod_cast card_regularDirectMode_le P regular
    _ = _ := by rw [mul_pow]; ring

end
end GinibreProducts.Decorations
