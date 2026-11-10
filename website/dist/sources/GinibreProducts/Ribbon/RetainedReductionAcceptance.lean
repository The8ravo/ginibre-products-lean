import GinibreProducts.Ribbon.TraceRetainedMarkedCore
import GinibreProducts.Ribbon.SuppressionHighCarrier
import GinibreProducts.Ribbon.LeafCoreUniqueness
import GinibreProducts.Ribbon.SuppressionNaturality
import GinibreProducts.Ribbon.RetainedClassFibre

set_option autoImplicit false

/-!
# The retained marked class is independent of both reduction orders

Canonical comparison of the actual leaf cores preserves their contracted
original corners and prescribed directions.  Pulling back one partial
suppression history puts both outputs over that same marked core.  Their
high-or-marked flag carriers agree, so boundary first return identifies all
three moves.  The final comparison preserves every indexed original mark.
-/


namespace GinibreProducts.Ribbon
noncomputable section
open TraceExpansion

namespace TraceRetainedClassFibre

/-- The transported original peak corner under an arbitrary concrete leaf
pruning, represented by its prescribed oriented corner-start flag. -/
def concreteCoreMark {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}
    {H : FiniteOrientedRibbon}
    (t : RibbonPruningTransport (traceFiniteOrientedRibbon K n M) H)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin s) : H.Flag :=
  (H.orientation.cornerStartEquiv
    (t.corners (Quotient.mk (traceFlagMap K n M).cornerSetoid
      (tracePeakMark K n j hK (hn j))))).val

end TraceRetainedClassFibre

namespace TraceRetainedMarkedCore

variable {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}
    {hK : 0 < K} {hn : ∀ j, 0 < n j}
    (D : TraceRetainedMarkedCore K n M hK hn) {H C : FiniteOrientedRibbon}
    (t : RibbonPruningTransport (traceFiniteOrientedRibbon K n M) H)
    (ht : t.IsLeafPruning) (hminH : ∀ v, 2 ≤ H.graph.degree v)
    (u : RibbonSuppressionTransport H C) (hu : u.IsDegreeTwoSuppression)
    (marksC : Fin s → C.Flag)
    (hmarksC : ∀ j, u.inclusion (marksC j) =
      TraceRetainedClassFibre.concreteCoreMark t hK hn j)
    (htwoC : ∀ v, C.graph.degree v = 2 →
      ∃ j : Fin s, (Quotient.mk C.map.vertexSetoid (marksC j) : C.map.Vertex) = v)

include ht hminH hu hmarksC htwoC

/-- Raw actual leaf and suppression histories suffice: no fields of a
chosen `TraceCorePruning` object need be reconstructed by a decoder. -/
theorem exists_concreteMarkedComparison :
    ∃ e : FlagIso D.pruning.core.map H.map, ∃ r : FlagIso D.retained.map C.map,
      (∀ f, t.inclusion (e.equiv f) = D.pruning.transport.inclusion f) ∧
      (∀ f, H.orientation.endpoint (e.equiv f) = D.pruning.core.orientation.endpoint f) ∧
      (∀ j, r.equiv (D.marks j) = marksC j) ∧
      ∀ f, e.equiv (D.partialTransport.inclusion f) = u.inclusion (r.equiv f) := by
  obtain ⟨e, he, hO, hc, _hface⟩ :=
    D.pruning.history.exists_coreComparison ht D.pruning.min_degree hminH
  have hcoreMarks (j : Fin s) :
      e.equiv (D.pruning.corePeakMark hK hn j) =
        TraceRetainedClassFibre.concreteCoreMark t hK hn j := by
    let f : H.orientation.StartFlag :=
      ⟨e.equiv (D.pruning.corePeakMark hK hn j),
        (hO _).trans (D.pruning.corePeakMark_endpoint hK hn j)⟩
    let corner : H.map.Corner := t.corners
      (Quotient.mk (traceFlagMap K n M).cornerSetoid (tracePeakMark K n j hK (hn j)))
    have hstart : H.orientation.cornerStartEquiv.symm f = corner := by
      change (Quotient.mk H.map.cornerSetoid
        (e.equiv (D.pruning.corePeakMark hK hn j)) : H.map.Corner) = _
      rw [← e.cornerEquiv_mk, D.pruning.corePeakMark_corner]
      exact hc _
    have hf : f = H.orientation.cornerStartEquiv corner :=
      H.orientation.cornerStartEquiv.symm.injective
        (hstart.trans (H.orientation.cornerStartEquiv.symm_apply_apply corner).symm)
    exact congrArg Subtype.val hf
  obtain ⟨J, v, hv, d, _hd, hinc⟩ := hu.transfer D.pruning.core e hO
  let marksJ : Fin s → J.Flag := fun j => d.equiv.symm (marksC j)
  have hmarksJ : ∀ j, v.inclusion (marksJ j) = D.pruning.corePeakMark hK hn j := by
    intro j
    apply e.equiv.injective
    change e.equiv (v.inclusion (d.equiv.symm (marksC j))) = _
    rw [hinc, d.equiv.apply_symm_apply, hmarksC, hcoreMarks]
  have htwoJ : ∀ w : J.graph.Vertex, J.graph.degree w = 2 →
      ∃ j : Fin s, (Quotient.mk J.map.vertexSetoid (marksJ j) : J.map.Vertex) = w := by
    intro w hw
    have hwC : C.graph.degree (d.vertexEquiv w) = 2 := by
      change C.map.toMultigraph.degree (d.vertexEquiv w) = 2
      rw [← d.degree_eq w]
      exact hw
    obtain ⟨j, hj⟩ := htwoC (d.vertexEquiv w) hwC
    refine ⟨j, d.vertexEquiv.injective ?_⟩
    change d.vertexEquiv (Quotient.mk J.map.vertexSetoid (d.equiv.symm (marksC j))) = _
    rw [d.vertexEquiv_mk, d.equiv.apply_symm_apply]
    exact hj
  have hcarrier : Set.range D.partialTransport.inclusion = Set.range v.inclusion := by
    ext f
    exact (D.partialHistory.marked_flag_range_iff (D.pruning.corePeakMark hK hn)
      D.marks D.partialMarks D.pruning.min_degree D.degreeTwoMarked f).trans
        (hv.marked_flag_range_iff (D.pruning.corePeakMark hK hn)
          marksJ hmarksJ D.pruning.min_degree htwoJ f).symm
  let c := D.partialTransport.sameCarrierFlagIso v hcarrier
    D.partialHistory.isSuppression hv.isSuppression
  let r := c.trans d
  have hsquare (f : D.retained.Flag) :
      e.equiv (D.partialTransport.inclusion f) = u.inclusion (r.equiv f) := by
    have hi := D.partialTransport.sameCarrierEquiv_inclusion v hcarrier f
    exact (congrArg e.equiv hi).symm.trans (hinc (c.equiv f))
  refine ⟨e, r, he, hO, ?_, hsquare⟩
  · intro j
    apply u.inclusion.injective
    calc
      u.inclusion (r.equiv (D.marks j)) =
          e.equiv (D.partialTransport.inclusion (D.marks j)) := (hsquare _).symm
      _ = e.equiv (D.pruning.corePeakMark hK hn j) := by rw [D.partialMarks]
      _ = TraceRetainedClassFibre.concreteCoreMark t hK hn j := hcoreMarks j
      _ = u.inclusion (marksC j) := (hmarksC j).symm

end TraceRetainedMarkedCore

namespace TraceRetainedMarkedCore

variable {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}
    {hK : 0 < K} {hn : ∀ j, 0 < n j} (D E : TraceRetainedMarkedCore K n M hK hn)

def originalInclusion : D.retained.Flag ↪ (traceFiniteOrientedRibbon K n M).Flag :=
  D.partialTransport.inclusion.trans D.pruning.transport.inclusion

/-- Any two actual retained-mark extractions from one original Wick map
have a full marked flag isomorphism commuting with original surviving
flags, even when both pruning and partial suppression orders differ. -/
theorem exists_markedComparison :
    ∃ r : FlagIso D.retained.map E.retained.map,
      (∀ j, r.equiv (D.marks j) = E.marks j) ∧
      (∀ f, E.originalInclusion (r.equiv f) = D.originalInclusion f) ∧
      (∀ f, E.retained.orientation.endpoint (r.equiv f) =
        D.retained.orientation.endpoint f) := by
  obtain ⟨e, r, he, hO, hm, hsquare⟩ := D.exists_concreteMarkedComparison
    E.pruning.transport E.pruning.history E.pruning.min_degree
    E.partialTransport E.partialHistory E.marks E.partialMarks E.degreeTwoMarked
  refine ⟨r, hm, ?_, ?_⟩
  · intro f
    change E.pruning.transport.inclusion (E.partialTransport.inclusion (r.equiv f)) = _
    rw [← hsquare, he]
    rfl
  · intro f
    rw [E.partialTransport.orientation, ← hsquare, hO, ← D.partialTransport.orientation]

theorem edgeCount_eq : D.edgeCount = E.edgeCount := by
  obtain ⟨r, _hm, _hi, _hO⟩ := D.exists_markedComparison E
  exact r.incidenceEquiv.edgeCount_eq

theorem retained_standardCharts_isomorphic {edge vertices : ℕ}
    (A B : ActualMapClass.RetainedMarkedMap edge s vertices)
    (a : FlagIso D.retained.map A.map) (b : FlagIso E.retained.map B.map)
    (ha : ∀ j, a.equiv (D.marks j) = A.marks j)
    (hb : ∀ j, b.equiv (E.marks j) = B.marks j) : A.Isomorphic B := by
  obtain ⟨r, hr, _hi, _hO⟩ := D.exists_markedComparison E
  refine ⟨(a.symm.trans r).trans b, ?_⟩
  intro j
  change b.equiv (r.equiv (a.equiv.symm (A.marks j))) = B.marks j
  rw [← ha j, a.equiv.symm_apply_apply, hr j, hb j]

/-- Both actual reduction orders and both arbitrary standard flag charts
give the same genuine retained marked isomorphism class. -/
theorem retained_standardCharts_class_eq {edge vertices : ℕ}
    (A B : ActualMapClass.RetainedMarkedMap edge s vertices)
    (a : FlagIso D.retained.map A.map) (b : FlagIso E.retained.map B.map)
    (ha : ∀ j, a.equiv (D.marks j) = A.marks j)
    (hb : ∀ j, b.equiv (E.marks j) = B.marks j) :
    (Quotient.mk (ActualMapClass.retainedIsomorphismSetoid edge s vertices) A :
      ActualMapClass.RetainedClasses edge s vertices) = Quotient.mk _ B :=
  Quotient.sound (D.retained_standardCharts_isomorphic E A B a b ha hb)

end TraceRetainedMarkedCore
end
end GinibreProducts.Ribbon

section

/-!
# Accepting a concrete retained marked reduction

A construction supplies an actual leaf pruning, an actual suppression of
only unmarked degree-two vertices, and a full marked flag chart. Those data
determine the original Wick matching's retained class. They need not agree
with any noncomputable pruning, suppression order, or standard chart chosen
when defining the class index.
-/


namespace GinibreProducts.Ribbon.TraceRetainedClassFibre
noncomputable section
open ActualMapClass TracePositiveClassFibre

variable {s K h : ℕ} {n : Fin s → ℕ}
    (hs : 0 < s) (hK : 0 < K) (hn : ∀ j, 0 < n j)

/-- A genuine concrete marked reduction is accepted by the actual retained
class index. No class equality or reconstruction identity is assumed. -/
theorem classIndex_eq_of_concreteRetainedMap
    (A : Matching K n h)
    (D : TraceRetainedMarkedCore K n A.val.val.val hK hn)
    {E : ℕ} (B : RetainedMarkedMap E s (E - h))
    (hE : E ∈ Finset.Icc (h + 1) (3 * h + s))
    (e : FlagIso D.retained.map B.map)
    (hmarks : ∀ j, e.equiv (D.marks j) = B.marks j) :
    classIndex hs hK hn A =
      (⟨⟨E, hE⟩, Quotient.mk _ B⟩ : RetainedMapIndex s h) := by
  let C := reduction hs hK hn A
  have hCE : C.edgeCount = E :=
    (C.edgeCount_eq D).trans (e.incidenceEquiv.edgeCount_eq.trans B.edgeCount_eq)
  subst E
  obtain ⟨a, ha⟩ := standardMap_chart hs hK hn A
  have hclass := C.retained_standardCharts_class_eq D
    (standardMap hs hK hn A) B a e ha hmarks
  exact congrArg
    (fun z : RetainedClasses C.edgeCount s (C.edgeCount - h) =>
      (⟨⟨C.edgeCount, hE⟩, z⟩ : RetainedMapIndex s h)) hclass

/-- The same acceptance statement at an arbitrary intrinsic quotient class.
The selected representative is used only for its chart target. -/
theorem classIndex_eq_of_concreteRetainedClass
    (A : Matching K n h) (q : RetainedMapIndex s h)
    (D : TraceRetainedMarkedCore K n A.val.val.val hK hn)
    (e : FlagIso D.retained.map (Quotient.out q.2).map)
    (hmarks : ∀ j, e.equiv (D.marks j) = (Quotient.out q.2).marks j) :
    classIndex hs hK hn A = q := by
  have h := classIndex_eq_of_concreteRetainedMap hs hK hn A D
    (Quotient.out q.2) q.1.property e hmarks
  simpa only [Quotient.out_eq] using h

end
end GinibreProducts.Ribbon.TraceRetainedClassFibre

namespace GinibreProducts.Ribbon
noncomputable section
open TraceExpansion

namespace TraceRetainedClassFibre
open ActualMapClass TracePositiveClassFibre

variable {s K h : ℕ} {n : Fin s → ℕ}
    (hs : 0 < s) (hK : 0 < K) (hn : ∀ j, 0 < n j)

/-- A decoder's concrete geometric histories and a full marked chart
determine membership in the actual retained-Gamma fibre. -/
theorem classIndex_eq_of_concrete_reduction
    (A : Matching K n h) (q : RetainedMapIndex s h) {H C : FiniteOrientedRibbon}
    (t : RibbonPruningTransport (traceFiniteOrientedRibbon K n A.val.val.val) H)
    (ht : t.IsLeafPruning) (hminH : ∀ v, 2 ≤ H.graph.degree v)
    (u : RibbonSuppressionTransport H C) (hu : u.IsDegreeTwoSuppression)
    (marksC : Fin s → C.Flag)
    (hmarksC : ∀ j, u.inclusion (marksC j) = concreteCoreMark t hK hn j)
    (htwoC : ∀ v, C.graph.degree v = 2 →
      ∃ j : Fin s, (Quotient.mk C.map.vertexSetoid (marksC j) : C.map.Vertex) = v)
    (e : FlagIso C.map (Quotient.out q.2).map)
    (hmarks : ∀ j, e.equiv (marksC j) = (Quotient.out q.2).marks j) :
    classIndex hs hK hn A = q := by
  let D := reduction hs hK hn A
  obtain ⟨_, r, _, _, hr, _⟩ := D.exists_concreteMarkedComparison
    t ht hminH u hu marksC hmarksC htwoC
  apply classIndex_eq_of_concreteRetainedClass hs hK hn A q D (r.trans e)
  intro j
  change e.equiv (r.equiv (D.marks j)) = _
  rw [hr j, hmarks j]

end TraceRetainedClassFibre
end
end GinibreProducts.Ribbon

end
