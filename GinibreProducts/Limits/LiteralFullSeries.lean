import GinibreProducts.Limits.LiteralFullGraphSector
import GinibreProducts.Limits.FiniteModeExpansion
import GinibreProducts.Limits.GraphCriticalReweighting

/-!
# The exact unsplit series behind the full literal graph sector

The finite regular-edge expansion is exactly the coefficient product using
the genuine unsplit bivariate chain on every block edge. Its common critical
power is the literal trace normalization. These algebraic identities require
no asymptotic estimate or original-matching reconstruction assumption.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations.LiteralBlockEdgeData
noncomputable section

variable {K : ℕ} (d : Decorations.LiteralBlockEdgeData K)

/-- Both actual finite side prefixes followed by the full chain series. -/
def fullSeries : BivariateSeries ℝ :=
  d.withKernel (bivariateFussChain K d.leftIndex d.rightIndex)

theorem fullSeries_split : d.fullSeries = d.regularSeries + d.singularSeries := by
  unfold fullSeries regularSeries singularSeries multiplierSeries withKernel
  rw [bivariateFussChain_split, mul_add]
  ring

end
end GinibreProducts.Decorations.LiteralBlockEdgeData

namespace GinibreProducts.Decorations
noncomputable section
attribute [local instance] Classical.propDecidable

open Limits

variable {Dart : Type} [Fintype Dart]
  (P : Ribbon.VertexPresentation.Data Dart)
  [Fintype P.RotationOrbit] [Fintype P.Pair] [DecidableEq P.Pair]
  [Fintype (P.flagMap).Corner] (cornerOwner : P.Pair × Bool ≃ Dart)

/-- The full chain at a literal block, or the literal finite direct word. -/
def graphLiteralFullEdgeSeries {K : ℕ}
    (colors : P.RotationOrbit → Fin (K + 1)) (sign : Dart → Bool) (e : P.Pair) :
    (direct : Bool) → MixedEdgeData K (mixedGraphEndpointColor P colors e false)
      (mixedGraphEndpointColor P colors e true)
      (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)) direct →
        BivariateSeries ℝ
  | false, q => (graphLiteralBlock P cornerOwner colors sign e q).fullSeries
  | true, q => (graphLiteralDirect P cornerOwner colors sign e q).series

omit [Fintype Dart] [Fintype P.RotationOrbit] [Fintype P.Pair] [DecidableEq P.Pair] [Fintype P.flagMap.Corner] in
/-- The local exact split treats a direct word only as a regular edge. -/
theorem graphLiteralFullEdgeSeries_weightedTerm {K : ℕ}
    (colors : P.RotationOrbit → Fin (K + 1)) (sign : Dart → Bool)
    (e : P.Pair) (direct : Bool)
    (q : MixedEdgeData K (mixedGraphEndpointColor P colors e false)
      (mixedGraphEndpointColor P colors e true)
      (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)) direct)
    (p : ℕ × ℕ) :
    bivariateWeightedTerm (rho K)
      (graphLiteralFullEdgeSeries P cornerOwner colors sign e direct q) p =
      bivariateWeightedTerm (rho K)
        (graphLiteralEdgeSeries P cornerOwner colors sign e true direct q) p +
      if direct then 0 else bivariateWeightedTerm (rho K)
        (graphLiteralEdgeSeries P cornerOwner colors sign e false direct q) p := by
  cases direct
  · change bivariateWeightedTerm (rho K)
        (graphLiteralBlock P cornerOwner colors sign e q).fullSeries p =
      bivariateWeightedTerm (rho K)
        (graphLiteralBlock P cornerOwner colors sign e q).regularSeries p +
      bivariateWeightedTerm (rho K)
        (graphLiteralBlock P cornerOwner colors sign e q).singularSeries p
    rw [LiteralBlockEdgeData.fullSeries_split]
    simp only [bivariateWeightedTerm, bivariateCoeff, map_add, add_mul]
  · simp [graphLiteralFullEdgeSeries, graphLiteralEdgeSeries]

/-- The exact color, sign, direct-word, and block-end coefficient array
before splitting the actual block chains. -/
def literalUnsplitGraphCoefficient (K : ℕ) (m : P.Pair × Bool → ℕ) : ℝ :=
  ∑ mode : P.Pair → Bool, ∑ δ : MixedGraphDecoration P K mode,
    ∏ e : P.Pair, bivariateWeightedTerm (rho K)
      (graphLiteralFullEdgeSeries P cornerOwner δ.1 δ.2.1 e (mode e) (δ.2.2 e))
      (m (e, false), m (e, true))

omit [Fintype P.flagMap.Corner] in

/-- Summing every fixed regular-edge set recovers precisely the full
unsplit chain coefficient, with no symmetry or multiplicity correction. -/
theorem sum_literalFixedRegularCoefficient_eq_fullSeries (K : ℕ)
    (m : P.Pair × Bool → ℕ) :
    (∑ J : Finset P.Pair,
      literalFixedRegularCoefficient P cornerOwner K (regularModeOfFinset P J) m) =
        literalUnsplitGraphCoefficient P cornerOwner K m := by
  classical
  let a : ∀ mode : P.Pair → Bool, MixedGraphDecoration P K mode → P.Pair → Bool → ℝ :=
    fun mode δ e regular => bivariateWeightedTerm (rho K)
      (graphLiteralEdgeSeries P cornerOwner δ.1 δ.2.1 e regular (mode e) (δ.2.2 e))
      (m (e, false), m (e, true))
  have h := sum_admissible_regular_subsets (MixedGraphDecoration P K) a
  have hleft : (∑ J : Finset P.Pair,
      literalFixedRegularCoefficient P cornerOwner K (regularModeOfFinset P J) m) =
      ∑ J : Finset P.Pair,
        ∑ mode : {mode : P.Pair → Bool //
            ∀ e, mode e = true → decide (e ∈ J) = true},
          ∑ δ : MixedGraphDecoration P K mode.val,
            ∏ e, a mode.val δ e (decide (e ∈ J)) := by
    apply Finset.sum_congr rfl
    intro J _
    unfold literalFixedRegularCoefficient regularModeOfFinset
    apply Finset.sum_congr
    · ext mode
      simp only [Finset.mem_univ]
    · intro mode _
      unfold literalMixedGraphCoefficient
      apply Finset.sum_congr
      · ext δ
        simp only [Finset.mem_univ]
      · intro δ _
        apply Finset.prod_congr rfl
        intro e _
        rfl
  refine hleft.trans (h.trans ?_)
  unfold literalUnsplitGraphCoefficient
  apply Finset.sum_congr rfl
  intro mode _
  apply Finset.sum_congr rfl
  intro δ _
  apply Finset.prod_congr rfl
  intro e _
  exact (graphLiteralFullEdgeSeries_weightedTerm P cornerOwner δ.1 δ.2.1 e
    (mode e) (δ.2.2 e) (m (e, false), m (e, true))).symm

end
end GinibreProducts.Decorations

namespace GinibreProducts.Limits
noncomputable section
attribute [local instance] Classical.propDecidable

open Estimates Decorations

variable {Dart Face : Type} [Fintype Dart] [Fintype Face] [DecidableEq Face]
  (P : Ribbon.VertexPresentation.Data Dart)
  [Fintype P.RotationOrbit] [Fintype P.Pair] [DecidableEq P.Pair]
  [Fintype (P.flagMap).Corner] (cornerOwner : P.Pair × Bool ≃ Dart)

def literalRegularGraphCount (K : ℕ) (d n : Face → ℕ)
    (S : SideIncidence (Edge := P.Pair) d) (J : Finset P.Pair) : ℝ :=
  ∑ m : LiteralSideCounts d n, (∏ f, (m.val ⟨f, none⟩ : ℝ)) *
    ∑ mode : RegularDirectMode P (regularModeOfFinset P J),
      ∑ δ : MixedGraphDecoration P K mode.val,
        ∏ e, bivariateCoeff (m.val (S.sides (e, false))) (m.val (S.sides (e, true)))
          (graphLiteralEdgeSeries P cornerOwner δ.1 δ.2.1 e
            (regularModeOfFinset P J e) (mode.val e) (δ.2.2 e))

omit [Fintype P.flagMap.Corner] in
/-- Each individual regular-edge sector, before taking its bound, has the
same exact critical normalization as the original trace coefficient. -/
theorem literalMarkedGraphSector_eq_lambda_normalized_count (K : ℕ) (d n : Face → ℕ)
    (S : SideIncidence (Edge := P.Pair) d) (J : Finset P.Pair) :
    literalMarkedGraphSector P cornerOwner K d n S J =
      (lambda K)⁻¹ ^ (∑ f, n f) * literalRegularGraphCount P cornerOwner K d n S J := by
  unfold literalMarkedGraphSector markedGraphCoefficientSum literalRegularGraphCount
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  have hFace : literalFaceCoefficient P cornerOwner K d n S J m =
      rho K ^ (∑ f, n f) *
        ∑ mode : RegularDirectMode P (regularModeOfFinset P J),
          ∑ δ : MixedGraphDecoration P K mode.val,
            ∏ e, bivariateCoeff (m.val (S.sides (e, false)))
              (m.val (S.sides (e, true)))
              (graphLiteralEdgeSeries P cornerOwner δ.1 δ.2.1 e
                (regularModeOfFinset P J e) (mode.val e) (δ.2.2 e)) := by
    unfold literalFaceCoefficient literalFixedRegularCoefficient
    rw [Finset.mul_sum]
    apply Finset.sum_congr
    · ext mode
      simp only [Finset.mem_univ]
    · intro mode _
      unfold literalMixedGraphCoefficient
      rw [Finset.mul_sum]
      apply Finset.sum_congr
      · ext δ
        simp only [Finset.mem_univ]
      · intro δ _
        exact prod_bivariateWeightedTerm_eq_total d n S m (rho K)
          (fun e => graphLiteralEdgeSeries P cornerOwner δ.1 δ.2.1 e
            (regularModeOfFinset P J e) (mode.val e) (δ.2.2 e))
  rw [hFace]
  change _ * ((lambda K)⁻¹ ^ (∑ f, n f) * _) = _
  ring

omit [Fintype P.flagMap.Corner] in

theorem literalFullGraphSector_eq_fullSeries (K : ℕ) (d n : Face → ℕ)
    (S : SideIncidence (Edge := P.Pair) d) :
    literalFullGraphSector P cornerOwner K d n S =
      ∑ m : LiteralSideCounts d n, (∏ f, (m.val ⟨f, none⟩ : ℝ)) *
        literalUnsplitGraphCoefficient P cornerOwner K (fun p => m.val (S.sides p)) := by
  classical
  unfold literalFullGraphSector literalMarkedGraphSector markedGraphCoefficientSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.mul_sum]
  congr 1
  exact sum_literalFixedRegularCoefficient_eq_fullSeries P cornerOwner K _

/-- The unweighted marked coefficient array of all literal decorations,
with the genuine unsplit bivariate block chains. -/
def literalUnsplitGraphCount (K : ℕ) (d n : Face → ℕ)
    (S : SideIncidence (Edge := P.Pair) d) : ℝ :=
  ∑ m : LiteralSideCounts d n, (∏ f, (m.val ⟨f, none⟩ : ℝ)) *
    ∑ mode : P.Pair → Bool, ∑ δ : MixedGraphDecoration P K mode,
      ∏ e, bivariateCoeff (m.val (S.sides (e, false))) (m.val (S.sides (e, true)))
        (graphLiteralFullEdgeSeries P cornerOwner δ.1 δ.2.1 e (mode e) (δ.2.2 e))

omit [Fintype P.flagMap.Corner] in

/-- The full literal graph array has exactly the original trace's critical
normalization. All finite mode expansion and side-count reweighting have
been proved; matching enumeration remains a separate combinatorial theorem. -/
theorem literalFullGraphSector_eq_lambda_normalized_count (K : ℕ) (d n : Face → ℕ)
    (S : SideIncidence (Edge := P.Pair) d) :
    literalFullGraphSector P cornerOwner K d n S =
      (lambda K)⁻¹ ^ (∑ f, n f) * literalUnsplitGraphCount P cornerOwner K d n S := by
  rw [literalFullGraphSector_eq_fullSeries]
  unfold literalUnsplitGraphCoefficient literalUnsplitGraphCount
  simp_rw [prod_bivariateWeightedTerm_eq_total d n S]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro mode _
  apply Finset.sum_congr rfl
  intro δ _
  change (∏ f, (m.val ⟨f, none⟩ : ℝ)) *
      (rho K ^ (∑ f, n f) * _) =
    (lambda K)⁻¹ ^ (∑ f, n f) * ((∏ f, (m.val ⟨f, none⟩ : ℝ)) * _)
  change _ * ((lambda K)⁻¹ ^ (∑ f, n f) * _) = _
  ring

end
end GinibreProducts.Limits
