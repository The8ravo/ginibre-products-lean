import GinibreProducts.Ribbon.RetainedTraceSubdivisionBase
import GinibreProducts.Ribbon.RetainedEdgeSubdivisionRecovery
import GinibreProducts.Ribbon.RetainedCornerForestDecoder

/-!
# Independent packets over an actual retained marked graph

Each edge receives one independent positive unit word. Restoring its
subdivision keeps every original marked corner, including a bivalent marked
vertex. Forest contours and literal peak positions are then restored at
the specified corners, without suppressing those marked vertices.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace GinibreProducts.Ribbon.RetainedTracePacket
noncomputable section

open TraceExpansion SignedPairing ActualMapClass
attribute [local instance] Classical.propDecidable

variable {s h K : ℕ} (hs : 0 < s) (q : RetainedMapIndex s h)

def faceLabels : (presentation q).flagMap.Face ≃ Fin s :=
  (presentation q).flagMap.markedFaceEquiv (markedPresentationMarks q)
    (markedPresentationMarks_distinct q) (markedPresentationMarks_exhaustive q)

theorem faceLabels_mark (j : Fin s) :
    faceLabels q (Quotient.mk (presentation q).flagMap.faceSetoid
      (markedPresentationMarks q j)) = j :=
  (presentation q).flagMap.markedFaceEquiv_mk_mark (markedPresentationMarks q)
    (markedPresentationMarks_distinct q) (markedPresentationMarks_exhaustive q) j

/-- Actual suppression retains the marks as vertices and recovers their chart. -/
structure Recovery (D : EdgeSubdivisionColors.Plan (presentation q) K) where
  terminal : FiniteOrientedRibbon
  marks : Fin s → terminal.Flag
  reduction : MarkedFlagSuppressionReduction (ribbon q D)
    (fun j => endpointEmbedding q D (markedPresentationMarks q j)) terminal marks
  transport : RibbonSuppressionTransport (ribbon q D) terminal
  history : transport.IsDegreeTwoSuppression
  iso : FlagIso terminal.map (presentation q).flagMap
  mark_iso : ∀ j, iso.equiv (marks j) = markedPresentationMarks q j
  endpoint : ∀ f, (markedPresentationOrientation q).endpoint (iso.equiv f) =
    terminal.orientation.endpoint f
  inclusion_eq : ∀ f, transport.inclusion f = endpointEmbedding q D (iso.equiv f)
  connected : terminal.graph.Connected
  minDegree : ∀ v, 2 ≤ terminal.graph.degree v
  degreeTwoMarked : ∀ v, terminal.graph.degree v = 2 →
    ∃ j : Fin s, (Quotient.mk terminal.map.vertexSetoid (marks j) : terminal.map.Vertex) = v

include hs in
theorem exists_recovery (D : EdgeSubdivisionColors.Plan (presentation q) K) :
    Nonempty (Recovery q D) := by
  let O := markedPresentationOrientation q
  let raw := auxiliaryRaw q D
  let P := O.startPairing raw
  let e₀ := O.literalStartPairingFlagIso raw
  let marksP (j : Fin s) := e₀.equiv (markedPresentationMarks q j)
  have hc : (P.flagMap O.boundaryStep).toMultigraph.Connected :=
    e₀.incidenceEquiv.connected_map (canonical_connected q hs)
  have hm : ∀ v, 2 ≤ (P.flagMap O.boundaryStep).toMultigraph.degree v := by
    intro v
    have hd := canonical_minDegree q (e₀.vertexEquiv.symm v)
    rw [e₀.degree_eq] at hd
    simpa only [Equiv.apply_symm_apply] using hd
  have htwo : ∀ v, (P.flagMap O.boundaryStep).toMultigraph.degree v = 2 →
      ∃ j : Fin s, (Quotient.mk (P.flagMap O.boundaryStep).vertexSetoid (marksP j) :
        (P.flagMap O.boundaryStep).Vertex) = v := by
    intro v hv
    have hback : (presentation q).flagMap.toMultigraph.degree (e₀.vertexEquiv.symm v) = 2 := by
      rw [e₀.degree_eq]
      simpa only [Equiv.apply_symm_apply] using hv
    obtain ⟨j, hj⟩ := canonical_degreeTwoMarked q _ hback
    refine ⟨j, ?_⟩
    change Quotient.mk (P.flagMap O.boundaryStep).vertexSetoid
      (e₀.equiv (markedPresentationMarks q j)) = v
    rw [← e₀.vertexEquiv_mk, hj, Equiv.apply_symm_apply]
  obtain ⟨C, marksC, red, hconn, hmin, hmarked, t, e, ht, he, hend, hi⟩ :=
    P.edgeSubdivision_exists_marked_recovery
      (D.sideLength O) (D.pairLength O raw) (D.sidePositive O) O.boundaryStep
      (D.sigma O) (D.sigmaSigns O raw) marksP hc hm hs htwo
  let iso := e.trans e₀.symm
  refine ⟨{
    terminal := C
    marks := marksC
    reduction := red
    transport := t
    history := ht
    iso := iso
    mark_iso := ?_
    endpoint := ?_
    inclusion_eq := ?_
    connected := hconn
    minDegree := hmin
    degreeTwoMarked := hmarked }⟩
  · intro j
    change e₀.equiv.symm (e.equiv (marksC j)) = _
    rw [he j]
    exact e₀.equiv.symm_apply_apply _
  · intro f
    have hc := e₀.equiv.apply_symm_apply (e.equiv f)
    have hb := congrArg Prod.snd hc
    change (e₀.equiv (e₀.equiv.symm (e.equiv f))).2 = (e.equiv f).2 at hb
    exact hb.trans (hend f)
  · intro f
    exact (hi f).trans (congrArg
      (edgeSubdivisionFlagEmbedding (D.sideLength O) (D.sidePositive O))
      (e₀.equiv.apply_symm_apply (e.equiv f)).symm)

include hs in
opaque recovery (D : EdgeSubdivisionColors.Plan (presentation q) K) : Recovery q D :=
  Classical.choice (exists_recovery hs q D)

theorem minDegree_two (D : EdgeSubdivisionColors.Plan (presentation q) K) :
    ∀ v, 2 ≤ (ribbon q D).graph.degree v := by
  let O := markedPresentationOrientation q
  let raw := auxiliaryRaw q D
  apply (O.startPairing raw).edgeSubdivision_minDegree_two_of_minDegree_two
    (D.sideLength O) (D.pairLength O raw) (D.sidePositive O) O.boundaryStep
    (D.sigma O) (D.sigmaSigns O raw)
  intro v
  let e₀ := O.literalStartPairingFlagIso raw
  have hd := canonical_minDegree q (e₀.vertexEquiv.symm v)
  rw [e₀.degree_eq] at hd
  simpa only [Equiv.apply_symm_apply] using hd

include hs in
theorem subdivision_connected (D : EdgeSubdivisionColors.Plan (presentation q) K) :
    (ribbon q D).graph.Connected := by
  let O := markedPresentationOrientation q
  let raw := auxiliaryRaw q D
  exact (O.startPairing raw).edgeSubdivision_graph_connected
    (D.sideLength O) (D.pairLength O raw) (D.sidePositive O) O.boundaryStep
    (D.sigma O) (D.sigmaSigns O raw)
    ((O.literalStartPairingFlagIso raw).incidenceEquiv.connected_map (canonical_connected q hs))

theorem endpointEmbedding_endpoint (D : EdgeSubdivisionColors.Plan (presentation q) K)
    (f : (presentation q).Flag) :
    (ribbon q D).orientation.endpoint (endpointEmbedding q D f) =
      (markedPresentationOrientation q).endpoint f := by
  let O := markedPresentationOrientation q
  let raw := auxiliaryRaw q D
  have hem (g : O.StartFlag × Bool) :
      (edgeSubdivisionFlagEmbedding (D.sideLength O) (D.sidePositive O) g).2 = g.2 := by
    rcases g with ⟨a, b⟩
    cases b <;> rfl
  exact hem ((O.literalStartPairingFlagIso raw).equiv f)

include hs in
/-- The frame retains the same corner on its uncontracted subdivided graph. -/
def frame (D : EdgeSubdivisionColors.Plan (presentation q) K) :
    RetainedCornerForestDecoder.Frame (ribbon q D) s where
  label a := faceLabels q ((recovery hs q D).iso.faceEquiv
    ((recovery hs q D).transport.faces (Quotient.mk (ribbon q D).map.faceSetoid a.val)))
  label_next a := by
    apply congrArg (fun b => faceLabels q ((recovery hs q D).iso.faceEquiv
      ((recovery hs q D).transport.faces b)))
    exact (Quotient.sound ((ribbon q D).orientation.boundaryStep_same_face a)).symm
  label_cycle a b hab := by
    apply ((ribbon q D).orientation.face_iff_boundaryStep_sameCycle a b).mp
    apply Quotient.exact
    apply (recovery hs q D).transport.faces.injective
    apply (recovery hs q D).iso.faceEquiv.injective
    exact (faceLabels q).injective hab
  mark j := ⟨endpointEmbedding q D (markedPresentationMarks q j),
    (endpointEmbedding_endpoint q D _).trans (markedPresentationOrientation_mark q j)⟩
  mark_label j := by
    have hm := (recovery hs q D).inclusion_eq ((recovery hs q D).marks j)
    rw [(recovery hs q D).mark_iso j] at hm
    change faceLabels q ((recovery hs q D).iso.faceEquiv
      ((recovery hs q D).transport.faces (Quotient.mk (ribbon q D).map.faceSetoid
        (endpointEmbedding q D (markedPresentationMarks q j))))) = j
    rw [← hm, (recovery hs q D).transport.face_inclusion,
      FlagIso.faceEquiv_mk, (recovery hs q D).mark_iso j]
    exact faceLabels_mark q j
  connected := subdivision_connected hs q D

variable [NeZero K]

structure Packet (hs : 0 < s) (q : RetainedMapIndex s h)
    (K : ℕ) [NeZero K] where
  plan : EdgeSubdivisionColors.Plan (presentation q) K
  forests : RetainedCornerForestDecoder.Packet (frame hs q plan) (levels q plan)

namespace Packet

variable {hs : 0 < s} {q : RetainedMapIndex s h} (P : Packet hs q K)

def powers : Fin s → ℕ := P.forests.powers

def matching : Probability.PerfectMatching (MixedTraceSlots K P.powers) := P.forests.matching

theorem powers_pos (j : Fin s) : 0 < P.powers j := P.forests.powers_pos j

theorem matching_compatible : WickQuotient.traceColorCompatible K P.powers P.matching :=
  P.forests.matching_compatible

theorem matching_connected : (traceGraph K P.powers P.matching).Connected :=
  P.forests.matching_connected

theorem matching_defect : (traceGraph K P.powers P.matching).defect = (h : ℤ) := by
  exact P.forests.matching_defect.trans
    (((recovery hs q P.plan).reduction.forget.defect_eq).symm.trans
      ((recovery hs q P.plan).iso.incidenceEquiv.defect_eq.trans (canonical_defect_eq q)))


theorem matching_traceConnected : Cumulants.TraceMatchingConnected K P.powers P.matching := by
  apply (traceFlagMap_connected_iff_traceMatchingConnected K P.powers P.matching
    (traceWordLength_pos_of_pos K P.powers (NeZero.pos K) P.powers_pos)).mp
  exact (traceFlagMap K P.powers P.matching).system_connected_of_toMultigraph_connected
    P.matching_connected

def compatibleMatching : Cumulants.CompatibleTraceConnectedMatching K P.powers :=
  ⟨⟨P.matching, P.matching_traceConnected⟩, P.matching_compatible⟩

def positiveMatching : TracePositiveClassFibre.Matching K P.powers h :=
  ⟨P.compatibleMatching, P.matching_defect⟩

end Packet

abbrev PacketAt (hs : 0 < s) (q : RetainedMapIndex s h)
    (K : ℕ) [NeZero K] (n : Fin s → ℕ) :=
  {P : Packet hs q K // P.powers = n}

namespace PacketAt

variable {hs : 0 < s} {q : RetainedMapIndex s h} {n : Fin s → ℕ}

/-- Only the proved perimeter index is transported. -/
def matching (P : PacketAt hs q K n) : TracePositiveClassFibre.Matching K n h :=
  P.property ▸ P.val.positiveMatching

end PacketAt

end
end GinibreProducts.Ribbon.RetainedTracePacket
