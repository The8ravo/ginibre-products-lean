import GinibreProducts.Cumulants.TraceCumulants
import GinibreProducts.Probability.WickQuotient
import Mathlib.Tactic.Positivity

/-!
# Actual trace cumulants counted by connected endpoint quotients

The left-hand side is the recursively defined cumulant of actual Gaussian
trace integrals. The matching component decomposition and all label sums have
been proved independently. Each color-compatible matching contributes one
unrestricted numerical label per actual endpoint equivalence class.

Different endpoint classes may receive the same numerical label. The count is
therefore a power of the matrix dimension, with no injectivity requirement.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Cumulants

open GinibreProducts.Probability GinibreProducts.Probability.WickMatching
open GinibreProducts.TraceExpansion
open PairingComponents WickQuotient

noncomputable section

abbrev FullTraceFaceSlots {s : ℕ} (K : ℕ) (n : Fin s → ℕ) :=
  FaceSlots (TraceFaceSlots K n) (Finset.univ : Finset (Fin s))

local instance {s : ℕ} (K : ℕ) (n : Fin s → ℕ) :
    LinearOrder (Sigma (TraceFaceSlots K n)) :=
  inferInstanceAs (LinearOrder (Lex (Sigma (TraceFaceSlots K n))))

local instance {s : ℕ} (K : ℕ) (n : Fin s → ℕ) :
    LinearOrder (FullTraceFaceSlots K n) :=
  LinearOrder.lift' totalSlot totalSlot_injective

/-- Remove the redundant proof that a trace face lies in the full face set. -/
def fullTraceSlotEquiv {s : ℕ} (K : ℕ) (n : Fin s → ℕ) :
    FullTraceFaceSlots K n ≃ MixedTraceSlots K n where
  toFun := totalSlot
  invFun x := ⟨⟨x.1, Finset.mem_univ _⟩, x.2⟩
  left_inv x := by
    rcases x with ⟨⟨j, hj⟩, x⟩
    rfl
  right_inv _ := rfl

/-- Connectivity of an original trace matching means connectivity of its
actual matching-edge relation on the marked faces. -/
def TraceMatchingConnected {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : PerfectMatching (MixedTraceSlots K n)) : Prop :=
  Connected (transportMatching (fullTraceSlotEquiv K n).symm M)

/-- Original trace-slot matchings with a connected face graph. -/
def TraceConnectedMatching {s : ℕ} (K : ℕ) (n : Fin s → ℕ) :=
  {M : PerfectMatching (MixedTraceSlots K n) // TraceMatchingConnected K n M}

instance traceConnectedMatchingFintype {s : ℕ} (K : ℕ) (n : Fin s → ℕ) :
    Fintype (TraceConnectedMatching K n) :=
  Fintype.ofFinite
    {M : PerfectMatching (MixedTraceSlots K n) // TraceMatchingConnected K n M}

/-- Connectedness is preserved by the full-face slot equivalence, with both
inverse partner-map identities supplied by actual matching transport. -/
def fullTraceConnectedMatchingEquiv {s : ℕ} (K : ℕ) (n : Fin s → ℕ) :
    ConnectedMatching (TraceFaceSlots K n) (Finset.univ : Finset (Fin s)) ≃
      TraceConnectedMatching K n where
  toFun M := ⟨transportMatching (fullTraceSlotEquiv K n) M.1, by
    unfold TraceMatchingConnected
    rw [transportMatching_symm_transport]
    exact M.2⟩
  invFun M := ⟨transportMatching (fullTraceSlotEquiv K n).symm M.1, M.2⟩
  left_inv M := Subtype.ext (transportMatching_symm_transport (fullTraceSlotEquiv K n) M.1)
  right_inv M := Subtype.ext (transportMatching_transport_symm (fullTraceSlotEquiv K n) M.1)

/-- The same proof-removal operation for independently chosen path labels. -/
private def fullTraceLabelsEquiv {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) :
    FaceLabels (TraceFaceLabels N K n) (Finset.univ : Finset (Fin s)) ≃
      MixedTraceLabels N K n where
  toFun labels j := labels ⟨j, Finset.mem_univ _⟩
  invFun labels j := labels j.1
  left_inv labels := by
    funext j
    rfl
  right_inv labels := by
    funext j
    rfl

/-- The full-face product of normalization and closing factors is the original
normalization product times the original path-closing delta. -/
private theorem faceLabelWeight_traceFaceWeight_univ {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (labels : FaceLabels (TraceFaceLabels N K n) (Finset.univ : Finset (Fin s))) :
    faceLabelWeight (traceFaceWeight N K n) labels =
      (∏ j : Fin s, ((lambda K)⁻¹ ^ n j *
        (Real.sqrt (N : ℝ))⁻¹ ^ (2 * K * n j))) *
      mixedTraceClosingDelta N K n (fullTraceLabelsEquiv N K n labels) := by
  unfold faceLabelWeight traceFaceWeight mixedTraceClosingDelta
  rw [Finset.prod_mul_distrib]
  congr 1
  · exact Finset.prod_coe_sort Finset.univ
      (fun j : Fin s => (lambda K)⁻¹ ^ n j *
        (Real.sqrt (N : ℝ))⁻¹ ^ (2 * K * n j))
  · exact Finset.prod_coe_sort Finset.univ
      (fun j : Fin s => traceClosingDelta N K (n j)
        (fullTraceLabelsEquiv N K n labels j))

/-- One covariance factor per actual pair is preserved exactly. The orders in
both presentations come from the same ambient lexicographic slot order. -/
private theorem decoratedMatchingWeight_traceFullTransport {s : ℕ}
    (N K : ℕ) (n : Fin s → ℕ)
    (M : PerfectMatching (FullTraceFaceSlots K n))
    (labels : FaceLabels (TraceFaceLabels N K n) (Finset.univ : Finset (Fin s))) :
    decoratedMatchingWeight (traceEdgeWeight N K n) (M, labels) =
      realCoordinateMatchingWeight
        (mixedTraceCoordinates N K n (fullTraceLabelsEquiv N K n labels))
        (transportMatching (fullTraceSlotEquiv K n) M) := by
  change realCoordinateMatchingWeight (traceSubsetCoordinates N K n labels) M = _
  unfold realCoordinateMatchingWeight
  apply Fintype.prod_equiv (fullTraceSlotEquiv K n)
  intro x
  rw [transportMatching_apply_image]
  rfl

/-- Connected real matchings which also preserve the independent matrix-factor
label. Their endpoint quotient, rather than an imposed diagram weight, defines
the number of free vertex labels in the following exact sum. -/
def CompatibleTraceConnectedMatching {s : ℕ} (K : ℕ) (n : Fin s → ℕ) :=
  {M : TraceConnectedMatching K n // traceColorCompatible K n M.1}

instance compatibleTraceConnectedMatchingFintype
    {s : ℕ} (K : ℕ) (n : Fin s → ℕ) :
    Fintype (CompatibleTraceConnectedMatching K n) :=
  Fintype.ofFinite {M : TraceConnectedMatching K n // traceColorCompatible K n M.1}

/-- Evaluate the connected Wick sum by quotienting the endpoint identifications. -/
theorem jointCumulant_traceSubsetMoment_univ_eq_compatible_connected_quotient_sum
    {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) (hs : 0 < s) :
    jointCumulant (traceSubsetMoment N K n) Finset.univ =
      ((lambda K)⁻¹ ^ (∑ j, n j) * (N : ℝ)⁻¹ ^ (K * ∑ j, n j)) *
        ∑ M : CompatibleTraceConnectedMatching K n,
          (N : ℝ) ^ traceVertexCount K n M.1.1 := by
  classical
  have ht : (Finset.univ : Finset (Fin s)).Nonempty :=
    ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  rw [jointCumulant_traceSubsetMoment_eq_connectedSum N K n Finset.univ ht,
    ← traceNormalization_eq N K n]
  let labels := fullTraceLabelsEquiv N K n
  let matchings := fullTraceConnectedMatchingEquiv K n
  let norm := ∏ j : Fin s, ((lambda K)⁻¹ ^ n j *
    (Real.sqrt (N : ℝ))⁻¹ ^ (2 * K * n j))
  let weight (M : TraceConnectedMatching K n) (l : MixedTraceLabels N K n) :=
    mixedTraceClosingDelta N K n l *
      realCoordinateMatchingWeight (mixedTraceCoordinates N K n l) M.1
  unfold traceConnectedSum weightedConnectedDecoratedMatchingSum
  calc
    _ = ∑ D : TraceConnectedMatching K n × MixedTraceLabels N K n,
          norm * weight D.1 D.2 := by
      apply Fintype.sum_equiv (Equiv.prodCongr matchings labels)
      intro D
      change faceLabelWeight (traceFaceWeight N K n) D.2 *
          decoratedMatchingWeight (traceEdgeWeight N K n) (D.1.1, D.2) =
        norm * (mixedTraceClosingDelta N K n (labels D.2) *
          realCoordinateMatchingWeight (mixedTraceCoordinates N K n (labels D.2))
            (transportMatching (fullTraceSlotEquiv K n) D.1.1))
      rw [faceLabelWeight_traceFaceWeight_univ,
        decoratedMatchingWeight_traceFullTransport N K n D.1.1 D.2]
      exact mul_assoc _ _ _
    _ = norm * ∑ M : TraceConnectedMatching K n,
          if traceColorCompatible K n M.1 then (N : ℝ) ^ traceVertexCount K n M.1 else 0 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      simp only [weight, sum_traceLabels_matchingWeight]
    _ = _ := by
      congr 1
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (fun M => by simp) _

end

end GinibreProducts.Cumulants
