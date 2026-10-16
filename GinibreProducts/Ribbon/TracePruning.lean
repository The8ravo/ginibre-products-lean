import GinibreProducts.Ribbon.PruningCorners
import GinibreProducts.Ribbon.TracePeakCorners

/-!
# Trace levels and eligible marks on an actual pruned ribbon

The vertex levels restrict through the surviving-flag quotient inclusion.
Face marks are original level-`K` corner occurrences.  Restricting the actual
corner ownership map to those occurrences makes the side totals sum to the
original trace powers, rather than to the full polygon perimeters.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon

noncomputable section
attribute [local instance] Classical.propDecidable
open TraceExpansion

def traceFiniteOrientedRibbon {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) : FiniteOrientedRibbon :=
  FiniteOrientedRibbon.ofMap (traceFlagMap K n M)
    ((traceSignedPairing K n M).faceOrientation (traceNext K n))

namespace RibbonPruningTransport

variable {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}
    {H : FiniteOrientedRibbon}
    (t : RibbonPruningTransport (traceFiniteOrientedRibbon K n M) H)

def traceVertexLevel (h : WickQuotient.traceColorCompatible K n M)
    (v : H.map.Vertex) : Fin (K + 1) :=
  GinibreProducts.Ribbon.traceVertexLevel K n M h (t.vertexEmbedding v)

@[simp] theorem traceVertexLevel_mk
    (h : WickQuotient.traceColorCompatible K n M) (f : H.Flag) :
    t.traceVertexLevel h (Quotient.mk H.map.vertexSetoid f) =
      traceFlagLevel K n M (t.inclusion f) := rfl

theorem traceVertexLevel_side_unit_step
    (h : WickQuotient.traceColorCompatible K n M) (f : H.Flag) :
    (t.traceVertexLevel h (Quotient.mk H.map.vertexSetoid f)).val + 1 =
        (t.traceVertexLevel h (Quotient.mk H.map.vertexSetoid (H.map.r0 f))).val ∨
      (t.traceVertexLevel h (Quotient.mk H.map.vertexSetoid (H.map.r0 f))).val + 1 =
        (t.traceVertexLevel h (Quotient.mk H.map.vertexSetoid f)).val := by
  rw [t.traceVertexLevel_mk, t.traceVertexLevel_mk, t.along]
  change traceFlagLevelNat K n M (t.inclusion f) + 1 =
      traceFlagLevelNat K n M ((traceFlagMap K n M).r0 (t.inclusion f)) ∨
    traceFlagLevelNat K n M ((traceFlagMap K n M).r0 (t.inclusion f)) + 1 =
      traceFlagLevelNat K n M (t.inclusion f)
  cases hflag : t.inclusion f with
  | mk slot b =>
      cases b with
      | false =>
          simpa only [traceFlagMap_r0, SignedPairing.along_apply, Bool.not_false] using
            traceSideLevel_unit_step K n M slot
      | true =>
          simpa only [traceFlagMap_r0, SignedPairing.along_apply, Bool.not_true] using
            (traceSideLevel_unit_step K n M slot).symm

/-- The original trace label of a preserved pruned face. -/
def traceFaceLabel (r : H.map.Face) : Fin s :=
  traceFlagFaceLabel K n M (t.faces.symm r)

/-- Eligible original marks retain visits to level `K` with multiplicity. -/
abbrev TracePeakCorners
    (_t : RibbonPruningTransport (traceFiniteOrientedRibbon K n M) H)
    (h : WickQuotient.traceColorCompatible K n M) :=
  {c : (traceFlagMap K n M).Corner // traceCornerLevelNat K n M h c = K}

def tracePeakOwner (h : WickQuotient.traceColorCompatible K n M)
    (c : t.TracePeakCorners h) : H.map.Side :=
  t.assignedEligibleSide (fun c => traceCornerLevelNat K n M h c = K) c

theorem tracePeakOwner_face (h : WickQuotient.traceColorCompatible K n M)
    (c : t.TracePeakCorners h) :
    t.traceFaceLabel (H.map.sideFace (t.tracePeakOwner h c)) =
      traceFlagFaceLabel K n M ((traceFlagMap K n M).cornerFace c.val) := by
  change traceFlagFaceLabel K n M
      (t.faces.symm (H.map.sideFace (t.assignedSide c.val))) = _
  rw [t.assignedSide_face, t.faces.symm_apply_apply]
  rfl

def tracePeakFaceFiberEquiv (h : WickQuotient.traceColorCompatible K n M)
    (j : Fin s) :
    {c : t.TracePeakCorners h //
      traceFlagFaceLabel K n M ((traceFlagMap K n M).cornerFace c.val) = j} ≃
      TraceLevelKCorner K n M h j where
  toFun c := ⟨c.val.val,
    (isTraceLevelKCorner_iff_faceLevel K n M h j _).mpr
      ⟨c.property, c.val.property⟩⟩
  invFun c :=
    let hc := (isTraceLevelKCorner_iff_faceLevel K n M h j c.val).mp c.property
    ⟨⟨c.val, hc.2⟩, hc.1⟩
  left_inv _c := Subtype.ext (Subtype.ext rfl)
  right_inv _c := Subtype.ext rfl

local instance traceOriginalCornerFintype : Fintype (traceFlagMap K n M).Corner :=
  Quotient.fintype (traceFlagMap K n M).cornerSetoid

local instance traceSurvivingSideFintype : Fintype H.map.Side :=
  Quotient.fintype H.map.sideSetoid

local instance traceLevelKCornerFintype
    (h : WickQuotient.traceColorCompatible K n M) (j : Fin s) :
    Fintype (TraceLevelKCorner K n M h j) := by
  change Fintype {c : (traceFlagMap K n M).Corner // IsTraceLevelKCorner K n M h j c}
  exact inferInstance

/-- The exact trace-power constraint for actual eligible ownership fibres. -/
theorem sum_tracePeakOwner_count (h : WickQuotient.traceColorCompatible K n M)
    (hK : 0 < K) (j : Fin s) :
    (∑ u : {u : H.map.Side // t.traceFaceLabel (H.map.sideFace u) = j},
      CornerAssignment.cornerCount (t.tracePeakOwner h) u.val) = n j := by
  have hpartition := CornerAssignment.sum_cornerCount_on_face (t.tracePeakOwner h)
    (fun c => traceFlagFaceLabel K n M ((traceFlagMap K n M).cornerFace c.val))
    (fun u => t.traceFaceLabel (H.map.sideFace u)) (t.tracePeakOwner_face h) j
  simp only [← Nat.card_eq_fintype_card] at hpartition ⊢
  calc
    _ = Nat.card {c : t.TracePeakCorners h //
        traceFlagFaceLabel K n M ((traceFlagMap K n M).cornerFace c.val) = j} := by
      refine Eq.trans ?_ hpartition
      apply Finset.sum_congr
      · ext u
        simp only [Finset.mem_univ]
      · intro u hu
        rfl
    _ = Nat.card (TraceLevelKCorner K n M h j) :=
      Nat.card_congr (t.tracePeakFaceFiberEquiv h j)
    _ = n j := card_traceLevelKCorner K n M h j hK

set_option maxHeartbeats 800000 in
/-- The marked-side multiplier counts actual original color-`K` occurrences.
The counts may be zero on some surviving sides. -/
theorem card_tracePeakMarkChoices (h : WickQuotient.traceColorCompatible K n M)
    (markedSide : Fin s → H.map.Side) :
    Fintype.card (CornerAssignment.MarkChoices (t.tracePeakOwner h) markedSide) =
      ∏ j : Fin s, CornerAssignment.cornerCount (t.tracePeakOwner h) (markedSide j) := by
  classical
  simp only [CornerAssignment.MarkChoices, Fintype.card_pi, CornerAssignment.cornerCount]

end RibbonPruningTransport
end
end GinibreProducts.Ribbon
