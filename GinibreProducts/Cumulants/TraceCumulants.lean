import GinibreProducts.Probability.TraceWick
import GinibreProducts.Cumulants.MatchingDecorations

/-!
# Actual Gaussian trace cumulants are connected decorated matching sums

The moments in this file are integrals of products of the actual normalized
Ginibre traces.  Their finite decorated-matching expansion is proved from the
ordered trace expansion and the real Gaussian Wick theorem.  The connected
cumulant formula then follows from the constructed matching-component
decomposition, with no supplied moment-to-diagram hypothesis.
-/

set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace GinibreProducts.Cumulants

open GinibreProducts.Probability GinibreProducts.TraceExpansion
open PairingComponents

noncomputable section

/-- The slots belonging to one ordered trace word. -/
abbrev TraceFaceSlots {s : ℕ} (K : ℕ) (n : Fin s → ℕ) (j : Fin s) :=
  Fin (traceLetters K (n j)).length

/-- Independent vertex labels for one trace, including the initial vertex. -/
abbrev TraceFaceLabels {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) (j : Fin s) :=
  TraceLabels N K (n j)

/-- Use the same lexicographic ambient slot order on every subset of faces. -/
private abbrev traceAmbientOrder {s : ℕ} (K : ℕ) (n : Fin s → ℕ) :
    LinearOrder (Sigma (TraceFaceSlots K n)) :=
  inferInstanceAs (LinearOrder (Lex (Sigma (TraceFaceSlots K n))))

local instance {s : ℕ} (K : ℕ) (n : Fin s → ℕ) :
    LinearOrder (Sigma (TraceFaceSlots K n)) := traceAmbientOrder K n

local instance {s : ℕ} (K : ℕ) (n : Fin s → ℕ) (t : Finset (Fin s)) :
    LinearOrder (FaceSlots (TraceFaceSlots K n) t) :=
  LinearOrder.lift' totalSlot totalSlot_injective

/-- Moment of the selected actual normalized matrix traces. -/
def traceSubsetMoment {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (t : Finset (Fin s)) : ℝ :=
  ∫ ω : Sample N K, ∏ j : t, normalizedTrace N K (n j.1) ω ∂gaussianMeasure N K

/-- Each face contributes its normalization and its path-closing constraint. -/
def traceFaceWeight {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (j : Fin s) (labels : TraceFaceLabels N K n j) : ℝ :=
  ((lambda K)⁻¹ ^ n j * (Real.sqrt (N : ℝ))⁻¹ ^ (2 * K * n j)) *
    traceClosingDelta N K (n j) labels

/-- Real Gaussian entry covariance, retaining the layers and transpose flags. -/
def traceEdgeWeight {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (x y : Sigma (fun j => TraceFaceLabels N K n j × TraceFaceSlots K n j)) : ℝ :=
  if traceCoordinates N K (n x.1) x.2.1 x.2.2 =
      traceCoordinates N K (n y.1) y.2.1 y.2.2 then 1 else 0

/-- Coordinate attached to a selected trace slot and its independent face labels. -/
def traceSubsetCoordinates {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    {t : Finset (Fin s)} (labels : FaceLabels (TraceFaceLabels N K n) t)
    (x : FaceSlots (TraceFaceSlots K n) t) : Coordinate N K :=
  traceCoordinates N K (n x.1.1) (labels x.1) x.2

/-- The explicit decorated moment, with all vertex labels and real pairings. -/
def traceDecoratedMoment {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (t : Finset (Fin s)) : ℝ :=
  weightedDecoratedMatchingMoment (traceFaceWeight N K n) (traceEdgeWeight N K n) t

/-- The same explicit decorated weights, restricted to connected face graphs. -/
def traceConnectedSum {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (t : Finset (Fin s)) : ℝ :=
  weightedConnectedDecoratedMatchingSum
    (traceFaceWeight N K n) (traceEdgeWeight N K n) t

/-- A single actual trace is a finite sum of labelled coordinate monomials. -/
theorem normalizedTrace_eq_sum_faceLabels {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (j : Fin s) (ω : Sample N K) :
    normalizedTrace N K (n j) ω =
      ∑ labels : TraceFaceLabels N K n j,
        traceFaceWeight N K n j labels *
          ∏ a : TraceFaceSlots K n j, ω (traceCoordinates N K (n j) labels a) := by
  rw [normalizedTrace_eq_coordinateWordSum, Finset.mul_sum]
  apply Fintype.sum_congr
  intro labels
  rw [coordinateWordWeight_eq_coordinateProduct]
  simp only [traceFaceWeight, mul_assoc]

/-- Products of traces expand using independent labels, preserving cross-face slots. -/
theorem traceSubsetIntegrand_eq_sum_faceLabels {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (t : Finset (Fin s)) (ω : Sample N K) :
    (∏ j : t, normalizedTrace N K (n j.1) ω) =
      ∑ labels : FaceLabels (TraceFaceLabels N K n) t,
        faceLabelWeight (traceFaceWeight N K n) labels *
          ∏ x : FaceSlots (TraceFaceSlots K n) t,
            ω (traceSubsetCoordinates N K n labels x) := by
  classical
  have hlabels :
      (faceLabelsFintype (L := TraceFaceLabels N K n) (t := t) :
        Fintype (FaceLabels (TraceFaceLabels N K n) t)) =
      @Pi.instFintype t (fun j : t => TraceFaceLabels N K n j.1)
        inferInstance inferInstance inferInstance := Subsingleton.elim _ _
  rw [hlabels]
  simp_rw [normalizedTrace_eq_sum_faceLabels N K n]
  rw [Fintype.prod_sum]
  apply Fintype.sum_congr
  intro labels
  rw [Finset.prod_mul_distrib]
  congr 1
  exact (Fintype.prod_sigma (fun x : FaceSlots (TraceFaceSlots K n) t =>
    ω (traceSubsetCoordinates N K n labels x))).symm

/-- The selected order gives exactly one real covariance factor per matching edge. -/
theorem decoratedMatchingWeight_traceEdgeWeight {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (t : Finset (Fin s)) (M : PerfectMatching (FaceSlots (TraceFaceSlots K n) t))
    (labels : FaceLabels (TraceFaceLabels N K n) t) :
    decoratedMatchingWeight (traceEdgeWeight N K n) (M, labels) =
      realCoordinateMatchingWeight (traceSubsetCoordinates N K n labels) M := by
  rfl

/-- Every labelled summand is integrable on the actual Gaussian sample space. -/
theorem integrable_traceSubset_labelledTerm {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (t : Finset (Fin s)) (labels : FaceLabels (TraceFaceLabels N K n) t) :
    Integrable (fun ω : Sample N K =>
      faceLabelWeight (traceFaceWeight N K n) labels *
        ∏ x : FaceSlots (TraceFaceSlots K n) t,
          ω (traceSubsetCoordinates N K n labels x)) (gaussianMeasure N K) := by
  exact (integrable_model_coordinateProduct N K
    (traceSubsetCoordinates N K n labels)).const_mul _

/-- Products of any selected actual traces are integrable, including the empty product. -/
theorem integrable_traceSubsetIntegrand {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (t : Finset (Fin s)) :
    Integrable (fun ω : Sample N K => ∏ j : t, normalizedTrace N K (n j.1) ω)
      (gaussianMeasure N K) := by
  simp_rw [traceSubsetIntegrand_eq_sum_faceLabels]
  exact integrable_finsetSum _ (fun labels _ =>
    integrable_traceSubset_labelledTerm N K n t labels)

/-- The actual trace expectation equals the explicit finite decorated matching sum. -/
theorem traceSubsetMoment_eq_traceDecoratedMoment {s : ℕ} (N K : ℕ)
    (n : Fin s → ℕ) (t : Finset (Fin s)) :
    traceSubsetMoment N K n t = traceDecoratedMoment N K n t := by
  unfold traceSubsetMoment traceDecoratedMoment
  simp_rw [traceSubsetIntegrand_eq_sum_faceLabels]
  rw [integral_finsetSum]
  · rw [weightedDecoratedMatchingMoment_eq_sum_labels_matchings]
    apply Fintype.sum_congr
    intro labels
    rw [integral_const_mul, integral_model_coordinateProduct_eq_sum_matchings]
    rfl
  · intro labels _
    exact integrable_traceSubset_labelledTerm N K n t labels

/-- The moment partition relation for actual Gaussian normalized matrix traces. -/
theorem traceSubsetMoment_eq_partitionSum {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (t : Finset (Fin s)) :
    traceSubsetMoment N K n t = partitionSum (traceConnectedSum N K n) t := by
  rw [traceSubsetMoment_eq_traceDecoratedMoment]
  exact weightedDecoratedMatchingMoment_eq_partitionSum
    (traceFaceWeight N K n) (traceEdgeWeight N K n) t

/-- The empty selected moment has the probability-space normalization. -/
@[simp] theorem traceSubsetMoment_empty {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) :
    traceSubsetMoment N K n ∅ = 1 :=
  (traceSubsetMoment_eq_partitionSum N K n ∅).trans (partitionSum_empty _)

theorem traceSubsetMoment_satisfies_relation {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) :
    SatisfiesMomentCumulantRelation (traceSubsetMoment N K n) (traceConnectedSum N K n) :=
  traceSubsetMoment_eq_partitionSum N K n

/-- Actual trace cumulants are precisely the actual connected decorated Wick sums. -/
theorem jointCumulant_traceSubsetMoment_eq_connectedSum {s : ℕ} (N K : ℕ)
    (n : Fin s → ℕ) (t : Finset (Fin s)) (ht : t.Nonempty) :
    jointCumulant (traceSubsetMoment N K n) t = traceConnectedSum N K n t := by
  exact jointCumulant_eq_connectedWeight (traceSubsetMoment_eq_partitionSum N K n) t ht

/-- Selecting every face recovers the original mixed trace moment in the model. -/
theorem traceSubsetMoment_univ_eq_mixedTraceMoment {s : ℕ} (N K : ℕ)
    (n : Fin s → ℕ) :
    traceSubsetMoment N K n Finset.univ = mixedTraceMoment N K n := by
  unfold traceSubsetMoment mixedTraceMoment mixedTraceIntegrand
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω => by
    exact Finset.prod_coe_sort Finset.univ (fun j => normalizedTrace N K (n j) ω)

end
end GinibreProducts.Cumulants
