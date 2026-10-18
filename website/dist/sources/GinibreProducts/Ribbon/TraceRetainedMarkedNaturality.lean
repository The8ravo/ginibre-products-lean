import GinibreProducts.Ribbon.TraceRetainedMarkedCore
import GinibreProducts.Ribbon.MarkedSuppressionNaturality
import GinibreProducts.Ribbon.LeafCoreUniqueness
import GinibreProducts.Ribbon.SuppressionNaturality

/-!
# The retained marked class is independent of both reduction orders

Canonical comparison of the actual leaf cores preserves their contracted
original corners and prescribed directions.  Pulling back one partial
suppression history puts both outputs over that same marked core.  Their
high-or-marked flag carriers agree, so boundary first return identifies all
three moves.  The final comparison preserves every indexed original mark.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section
open TraceExpansion

namespace TraceCorePruning

theorem corePeakMark_naturality {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}
    (P Q : TraceCorePruning K n M) (hK : 0 < K) (hn : ∀ j, 0 < n j)
    (e : FlagIso P.core.map Q.core.map)
    (hO : ∀ f, Q.core.orientation.endpoint (e.equiv f) = P.core.orientation.endpoint f)
    (hc : ∀ c, e.cornerEquiv (P.transport.corners c) = Q.transport.corners c)
    (j : Fin s) :
    e.equiv (P.corePeakMark hK hn j) = Q.corePeakMark hK hn j := by
  let f : Q.core.orientation.StartFlag :=
    ⟨e.equiv (P.corePeakMark hK hn j),
      (hO _).trans (P.corePeakMark_endpoint hK hn j)⟩
  have hstart : Q.core.orientation.cornerStartEquiv.symm f = Q.corePeakCorner hK hn j := by
    change (Quotient.mk Q.core.map.cornerSetoid
      (e.equiv (P.corePeakMark hK hn j)) : Q.core.map.Corner) = _
    rw [← e.cornerEquiv_mk, P.corePeakMark_corner]
    exact hc (Quotient.mk (traceFlagMap K n M).cornerSetoid (tracePeakMark K n j hK (hn j)))
  have hf : f = Q.core.orientation.cornerStartEquiv (Q.corePeakCorner hK hn j) :=
    Q.core.orientation.cornerStartEquiv.symm.injective
      (hstart.trans (Q.core.orientation.cornerStartEquiv.symm_apply_apply
        (Q.corePeakCorner hK hn j)).symm)
  exact congrArg Subtype.val hf

end TraceCorePruning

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
  obtain ⟨e, he, hO, hc, _hface⟩ :=
    D.pruning.history.exists_coreComparison E.pruning.history
      D.pruning.min_degree E.pruning.min_degree
  have hcoreMarks := D.pruning.corePeakMark_naturality E.pruning hK hn e hO hc
  obtain ⟨J, u, hu, d, hd, hinc⟩ :=
    E.partialHistory.transfer D.pruning.core e hO
  let marksJ : Fin s → J.Flag := fun j => d.equiv.symm (E.marks j)
  have hmarksJ : ∀ j, u.inclusion (marksJ j) = D.pruning.corePeakMark hK hn j := by
    intro j
    apply e.equiv.injective
    change e.equiv (u.inclusion (d.equiv.symm (E.marks j))) =
      e.equiv (D.pruning.corePeakMark hK hn j)
    rw [hinc, d.equiv.apply_symm_apply, E.partialMarks, hcoreMarks]
  have htwoJ : ∀ v : J.graph.Vertex, J.graph.degree v = 2 →
      ∃ j : Fin s, (Quotient.mk J.map.vertexSetoid (marksJ j) : J.map.Vertex) = v := by
    intro v hv
    have hvE : E.retained.graph.degree (d.vertexEquiv v) = 2 := by
      change E.retained.map.toMultigraph.degree (d.vertexEquiv v) = 2
      rw [← d.degree_eq v]
      exact hv
    obtain ⟨j, hj⟩ := E.degreeTwoMarked (d.vertexEquiv v) hvE
    refine ⟨j, d.vertexEquiv.injective ?_⟩
    change d.vertexEquiv
      (Quotient.mk J.map.vertexSetoid (d.equiv.symm (E.marks j))) = d.vertexEquiv v
    rw [d.vertexEquiv_mk, d.equiv.apply_symm_apply]
    exact hj
  have hcarrier : Set.range D.partialTransport.inclusion = Set.range u.inclusion := by
    ext f
    exact (D.partialHistory.marked_flag_range_iff (D.pruning.corePeakMark hK hn)
      D.marks D.partialMarks D.pruning.min_degree D.degreeTwoMarked f).trans
        (hu.marked_flag_range_iff (D.pruning.corePeakMark hK hn)
          marksJ hmarksJ D.pruning.min_degree htwoJ f).symm
  let c := D.partialTransport.sameCarrierFlagIso u hcarrier
    D.partialHistory.isSuppression hu.isSuppression
  let r := c.trans d
  have hsquare (f : D.retained.Flag) :
      e.equiv (D.partialTransport.inclusion f) = E.partialTransport.inclusion (r.equiv f) := by
    have hh := D.partialTransport.sameCarrierEquiv_inclusion u hcarrier f
    exact (congrArg e.equiv hh).symm.trans (hinc (c.equiv f))
  refine ⟨r, ?_, ?_, ?_⟩
  · intro j
    apply E.partialTransport.inclusion.injective
    calc
      E.partialTransport.inclusion (r.equiv (D.marks j)) =
          e.equiv (D.partialTransport.inclusion (D.marks j)) := (hsquare _).symm
      _ = e.equiv (D.pruning.corePeakMark hK hn j) := by rw [D.partialMarks]
      _ = E.pruning.corePeakMark hK hn j := hcoreMarks j
      _ = E.partialTransport.inclusion (E.marks j) := (E.partialMarks j).symm
  · intro f
    change E.pruning.transport.inclusion (E.partialTransport.inclusion (r.equiv f)) = _
    rw [← hsquare, he]
    rfl
  · intro f
    rw [E.partialTransport.orientation, ← hsquare, hO, ← D.partialTransport.orientation]

theorem edgeCount_eq : D.edgeCount = E.edgeCount := by
  obtain ⟨r, _hm, _hi, _hO⟩ := D.exists_markedComparison E
  have hcards : Fintype.card D.retained.graph.Dart = Fintype.card E.retained.graph.Dart :=
    Fintype.card_congr r.halfedgeEquiv
  have hD := D.retained.graph.card_dart_eq_two_mul_edgeCount
  have hE := E.retained.graph.card_dart_eq_two_mul_edgeCount
  change D.retained.graph.edgeCount = E.retained.graph.edgeCount
  omega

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
