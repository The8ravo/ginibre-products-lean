import GinibreProducts.Ribbon.TraceClassFibrePresentation
import GinibreProducts.Ribbon.TraceReducedMarks

/-!
# Acceptance of a concrete actual trace reduction

An actual leaf history and degree-two suppression history compare with the
selected reduction through their literal original surviving flags. The same
comparison preserves the moved original peak marks. A full marked chart to
a fixed representative therefore determines the original class index; its
edge count is derived from the chart rather than supplied as an input.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

open TraceExpansion

namespace TracePositiveClassFibre

/-- Move the first original upper-turn corner through these concrete two
histories, then take the prescribed start flag of its actual reduced side. -/
def concreteReductionMark {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}
    {H C : FiniteOrientedRibbon}
    (t : RibbonPruningTransport (traceFiniteOrientedRibbon K n M) H)
    (u : RibbonSuppressionTransport H C) (hK : 0 < K)
    (hn : ∀ j, 0 < n j) (j : Fin s) : C.Flag :=
  (C.orientation.sideStartEquiv
    (t.assignedReducedSide u
      (Quotient.mk (traceFlagMap K n M).cornerSetoid
        (tracePeakMark K n j hK (hn j))))).val

theorem concreteReductionMark_endpoint {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}
    {H C : FiniteOrientedRibbon}
    (t : RibbonPruningTransport (traceFiniteOrientedRibbon K n M) H)
    (u : RibbonSuppressionTransport H C) (hK : 0 < K)
    (hn : ∀ j, 0 < n j) (j : Fin s) :
    C.orientation.endpoint (concreteReductionMark t u hK hn j) = false :=
  (C.orientation.sideStartEquiv _).property

end TracePositiveClassFibre

namespace TraceReducedCore

variable {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}
    (D : TraceReducedCore K n M) {H C : FiniteOrientedRibbon}
    (t : RibbonPruningTransport (traceFiniteOrientedRibbon K n M) H)
    (ht : t.IsLeafPruning) (hminH : ∀ v, 2 ≤ H.graph.degree v)
    (u : RibbonSuppressionTransport H C) (hu : u.IsDegreeTwoSuppression)
    (hminC : ∀ v, 3 ≤ C.graph.degree v)

include ht hminH hu hminC

/-- Both stages compare through the same actual original inclusion and
corner contraction, with no chosen canonical carrier as an input. -/
theorem exists_concreteReductionComparison :
    ∃ e : FlagIso D.pruning.core.map H.map,
      ∃ r : FlagIso D.reduced.map C.map,
        (∀ f, t.inclusion (e.equiv f) = D.pruning.transport.inclusion f) ∧
        (∀ f, H.orientation.endpoint (e.equiv f) =
          D.pruning.core.orientation.endpoint f) ∧
        (∀ c, e.cornerEquiv (D.pruning.transport.corners c) = t.corners c) ∧
        (∀ f, e.equiv (D.suppression.inclusion f) = u.inclusion (r.equiv f)) ∧
        ∀ f, C.orientation.endpoint (r.equiv f) = D.reduced.orientation.endpoint f := by
  obtain ⟨e, he, hO, hc, _⟩ :=
    D.pruning.history.exists_coreComparison ht D.pruning.min_degree hminH
  obtain ⟨J, v, hv, d, hd, hinc⟩ := hu.transfer D.pruning.core e hO
  have hminJ : ∀ w, 3 ≤ J.graph.degree w := by
    intro w
    change 3 ≤ J.map.toMultigraph.degree w
    rw [d.degree_eq w]
    exact hminC _
  let hcarrier := D.history.carrier_eq hv D.pruning.min_degree D.min_degree hminJ
  let c := D.suppression.sameCarrierFlagIso v hcarrier
    D.history.isSuppression hv.isSuppression
  let r := c.trans d
  have hsquare (f : D.reduced.Flag) :
      e.equiv (D.suppression.inclusion f) = u.inclusion (r.equiv f) := by
    have hh := D.suppression.sameCarrierEquiv_inclusion v hcarrier f
    exact (congrArg e.equiv hh).symm.trans (hinc (c.equiv f))
  refine ⟨e, r, he, hO, hc, hsquare, ?_⟩
  intro f
  rw [u.orientation, ← hsquare, hO, ← D.suppression.orientation]

/-- The full comparison preserves the actual moved raw peak marks and
commutes with both literal surviving flag inclusions. -/
theorem exists_concreteMarkedComparison (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    ∃ r : FlagIso D.reduced.map C.map,
      (∀ j, r.equiv (D.mark hK hn j) =
        TracePositiveClassFibre.concreteReductionMark t u hK hn j) ∧
      (∀ f, t.inclusion (u.inclusion (r.equiv f)) = D.originalInclusion f) ∧
      ∀ f, C.orientation.endpoint (r.equiv f) = D.reduced.orientation.endpoint f := by
  obtain ⟨e, r, he, hO, hc, hs, hr⟩ :=
    D.exists_concreteReductionComparison t ht hminH u hu hminC
  have hassigned (c : (traceFlagMap K n M).Corner) :
      e.sideEquiv (D.pruning.transport.assignedSide c) = t.assignedSide c := by
    change e.sideEquiv (D.pruning.core.orientation.cornerFollowingSideEquiv
      (D.pruning.transport.corners c)) = _
    rw [e.sideEquiv_cornerFollowingSide D.pruning.core.orientation H.orientation hO, hc]
    rfl
  have howners (c : (traceFlagMap K n M).Corner) :
      r.sideEquiv (D.pruning.transport.assignedReducedSide D.suppression c) =
        t.assignedReducedSide u c := by
    unfold RibbonPruningTransport.assignedReducedSide
    rw [D.history.isSuppression.sides_naturality hu.isSuppression e r hO hs, hassigned]
  refine ⟨r, ?_, ?_, hr⟩
  · intro j
    let side := t.assignedReducedSide u (D.peakCorner hK hn j)
    have hside : r.sideEquiv (D.markedSide hK hn j) = side :=
      howners (D.peakCorner hK hn j)
    let f : C.orientation.StartFlag :=
      ⟨r.equiv (D.mark hK hn j), (hr _).trans (D.mark_endpoint hK hn j)⟩
    have hstart : C.orientation.sideStartEquiv.symm f = side := by
      change (Quotient.mk C.map.sideSetoid (r.equiv (D.mark hK hn j)) : C.map.Side) = _
      rw [← r.sideEquiv_mk]
      change r.sideEquiv
        (D.reduced.orientation.sideStartEquiv.symm
          (D.reduced.orientation.sideStartEquiv (D.markedSide hK hn j))) = _
      rw [D.reduced.orientation.sideStartEquiv.symm_apply_apply]
      exact hside
    have hf : f = C.orientation.sideStartEquiv side :=
      C.orientation.sideStartEquiv.symm.injective
        (hstart.trans (C.orientation.sideStartEquiv.symm_apply_apply side).symm)
    exact congrArg Subtype.val hf
  · intro f
    rw [← hs, he]
    rfl

end TraceReducedCore

namespace TracePositiveClassFibre

variable {s K h : ℕ} {n : Fin s → ℕ}
    (hs : 0 < s) (hK : 0 < K) (hn : ∀ j, 0 < n j) (hh : 0 < h)

/-- A concrete actual two-stage reduction with the prescribed original
marks is accepted by the original matching's genuine marked class index.
The full chart determines the edge count; no class equality is assumed. -/
theorem classIndex_eq_of_concrete_reduction
    (A : Matching K n h) (q : ClassIndex s h) {H C : FiniteOrientedRibbon}
    (t : RibbonPruningTransport (traceFiniteOrientedRibbon K n A.val.val.val) H)
    (ht : t.IsLeafPruning) (hminH : ∀ v, 2 ≤ H.graph.degree v)
    (u : RibbonSuppressionTransport H C) (hu : u.IsDegreeTwoSuppression)
    (hminC : ∀ v, 3 ≤ C.graph.degree v)
    (e : FlagIso C.map (representative q).map)
    (hmarks : ∀ j, e.equiv (concreteReductionMark t u hK hn j) =
      (representative q).marks j) :
    classIndex hs hK hn hh A = q := by
  let D := reduction hs hK hn hh A
  obtain ⟨r, hr, _, _⟩ :=
    D.exists_concreteMarkedComparison t ht hminH u hu hminC hK hn
  let d := r.trans e
  have hhalf : Nat.card D.reduced.map.Halfedge = 2 * D.edgeCount := by
    letI : Fintype D.reduced.map.Halfedge := D.reduced.graph.dartFintype
    rw [Nat.card_eq_fintype_card]
    exact D.reduced.graph.card_dart_eq_two_mul_edgeCount
  have hE : D.edgeCount = q.1.val := by
    have hc := Nat.card_congr d.halfedgeEquiv
    rw [hhalf, (representative q).halfedgeCount] at hc
    omega
  apply (classIndex_eq_iff_coreChart hs hK hn hh A q).mpr
  refine ⟨hE, ⟨⟨d, ?_⟩⟩⟩
  intro j
  change e.equiv (r.equiv (D.mark hK hn j)) = _
  rw [hr j, hmarks j]

end TracePositiveClassFibre
end
end GinibreProducts.Ribbon
