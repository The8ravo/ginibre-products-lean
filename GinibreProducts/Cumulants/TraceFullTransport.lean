import GinibreProducts.Cumulants.TraceCumulants

/-!
# Full-face trace transport

Selecting every face introduces only a redundant membership proof. The
equivalences below remove that proof from slots and vertex labels, transport
the actual matchings, and preserve the exact Wick weights and face factors.
No component or Gaussian expansion identity is assumed.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Cumulants

open GinibreProducts.Probability GinibreProducts.Probability.WickMatching
open GinibreProducts.TraceExpansion PairingComponents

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

/-- The same proof-removal operation for independently chosen path labels. -/
def fullTraceLabelsEquiv {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) :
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

@[simp]
theorem fullTraceLabelsEquiv_apply {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (labels : FaceLabels (TraceFaceLabels N K n) (Finset.univ : Finset (Fin s)))
    (j : Fin s) :
    fullTraceLabelsEquiv N K n labels j = labels ⟨j, Finset.mem_univ _⟩ := rfl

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

/-- Connected original matchings and original vertex labels encode exactly the
same decorated objects as the full-face presentation. -/
def fullTraceConnectedDecorationEquiv {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) :
    ConnectedDecoratedMatching (TraceFaceSlots K n) (TraceFaceLabels N K n)
      (Finset.univ : Finset (Fin s)) ≃
      TraceConnectedMatching K n × MixedTraceLabels N K n :=
  Equiv.prodCongr (fullTraceConnectedMatchingEquiv K n) (fullTraceLabelsEquiv N K n)

/-- Coordinate labels, including transposes and matrix layers, survive removal
of the redundant full-face membership proof. -/
theorem traceSubsetCoordinates_univ_eq {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (labels : FaceLabels (TraceFaceLabels N K n) (Finset.univ : Finset (Fin s)))
    (x : FullTraceFaceSlots K n) :
    traceSubsetCoordinates N K n labels x =
      mixedTraceCoordinates N K n (fullTraceLabelsEquiv N K n labels)
        (fullTraceSlotEquiv K n x) := rfl

/-- The full-face product of normalization and closing factors is the original
normalization product times the original path-closing delta. -/
theorem faceLabelWeight_traceFaceWeight_univ {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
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
theorem decoratedMatchingWeight_traceFullTransport {s : ℕ}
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

/-- Combine the explicit edge product with the independently proved face-factor
transport. -/
theorem weightedDecoratedMatchingWeight_traceFullTransport {s : ℕ}
    (N K : ℕ) (n : Fin s → ℕ)
    (D : ConnectedDecoratedMatching (TraceFaceSlots K n) (TraceFaceLabels N K n)
      (Finset.univ : Finset (Fin s))) :
    weightedDecoratedMatchingWeight (traceFaceWeight N K n) (traceEdgeWeight N K n)
      (forgetConnectedDecoration D) =
      (∏ j : Fin s, ((lambda K)⁻¹ ^ n j *
        (Real.sqrt (N : ℝ))⁻¹ ^ (2 * K * n j))) *
        (mixedTraceClosingDelta N K n (fullTraceLabelsEquiv N K n D.2) *
          realCoordinateMatchingWeight
            (mixedTraceCoordinates N K n (fullTraceLabelsEquiv N K n D.2))
            (transportMatching (fullTraceSlotEquiv K n) D.1.1)) := by
  unfold weightedDecoratedMatchingWeight forgetConnectedDecoration
  rw [faceLabelWeight_traceFaceWeight_univ, decoratedMatchingWeight_traceFullTransport]
  exact mul_assoc _ _ _

/-- The connected decorated Wick sum, now expressed with the literal original
trace labels and connected original trace-slot matchings. -/
theorem traceConnectedSum_univ_eq_sum_traceLabels {s : ℕ}
    (N K : ℕ) (n : Fin s → ℕ) :
    traceConnectedSum N K n Finset.univ =
      (∏ j : Fin s, ((lambda K)⁻¹ ^ n j *
        (Real.sqrt (N : ℝ))⁻¹ ^ (2 * K * n j))) *
        ∑ M : TraceConnectedMatching K n,
          ∑ labels : MixedTraceLabels N K n,
            mixedTraceClosingDelta N K n labels *
              realCoordinateMatchingWeight (mixedTraceCoordinates N K n labels) M.1 := by
  classical
  unfold traceConnectedSum weightedConnectedDecoratedMatchingSum
  calc
    (∑ D : ConnectedDecoratedMatching (TraceFaceSlots K n) (TraceFaceLabels N K n)
        (Finset.univ : Finset (Fin s)),
      weightedDecoratedMatchingWeight (traceFaceWeight N K n) (traceEdgeWeight N K n)
        (forgetConnectedDecoration D)) =
      ∑ D : TraceConnectedMatching K n × MixedTraceLabels N K n,
        (∏ j : Fin s, ((lambda K)⁻¹ ^ n j *
          (Real.sqrt (N : ℝ))⁻¹ ^ (2 * K * n j))) *
          (mixedTraceClosingDelta N K n D.2 *
            realCoordinateMatchingWeight (mixedTraceCoordinates N K n D.2) D.1.1) := by
      apply Fintype.sum_equiv (fullTraceConnectedDecorationEquiv N K n)
      intro D
      exact weightedDecoratedMatchingWeight_traceFullTransport N K n D
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.mul_sum]

end

end GinibreProducts.Cumulants
