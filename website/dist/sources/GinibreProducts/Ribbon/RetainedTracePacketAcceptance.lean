import GinibreProducts.Ribbon.RetainedTraceMatching
import GinibreProducts.Ribbon.RetainedReductionAcceptance
import GinibreProducts.Ribbon.RetainedCornerForestHistory

/-!
# Acceptance of independently reconstructed retained marked packets

The constructed leaf pruning and marked endpoint suppression show that
the decoded matching has its asserted genuine retained marked-map class.
Every corner mark is kept as an actual corner, including at bivalent
vertices; no minimum-degree-three auxiliary graph is involved.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace GinibreProducts.Ribbon.RetainedTracePacket
noncomputable section

open TraceExpansion ActualMapClass

namespace Packet

variable {s h K : ℕ} [NeZero K] {hs : 0 < s} {hh : 0 < h}
    {q : RetainedMapIndex s h} (P : Packet hs hh q K)

/-- Transfer the same actual endpoint suppression through the leaf-pruning chart. -/
structure Suppression (P : Packet hs hh q K) where
  terminal : FiniteOrientedRibbon
  transport : RibbonSuppressionTransport P.forests.traceHistory.terminal terminal
  history : transport.IsDegreeTwoSuppression
  toFrame : FlagIso terminal.map (recovery hs hh q P.plan).terminal.map
  endpoint : ∀ f, (recovery hs hh q P.plan).terminal.orientation.endpoint (toFrame.equiv f) =
    terminal.orientation.endpoint f
  inclusion : ∀ f, P.forests.coreIso.equiv (transport.inclusion f) =
    (recovery hs hh q P.plan).transport.inclusion (toFrame.equiv f)

def suppression : Suppression P := by
  apply Classical.choice
  obtain ⟨C, u, hu, e, he, hi⟩ :=
    (recovery hs hh q P.plan).history.transfer P.forests.traceHistory.terminal
      P.forests.coreIso P.forests.coreIso_endpoint
  exact ⟨{
    terminal := C
    transport := u
    history := hu
    toFrame := e
    endpoint := he
    inclusion := hi }⟩

def suppressionMark (j : Fin s) : P.suppression.terminal.Flag :=
  P.suppression.toFrame.equiv.symm ((recovery hs hh q P.plan).marks j)

def canonicalIso : FlagIso P.suppression.terminal.map (presentation q).flagMap :=
  P.suppression.toFrame.trans (recovery hs hh q P.plan).iso

theorem canonicalIso_endpoint (f : P.suppression.terminal.Flag) :
    (markedPresentationOrientation q).endpoint (P.canonicalIso.equiv f) =
      P.suppression.terminal.orientation.endpoint f :=
  ((recovery hs hh q P.plan).endpoint (P.suppression.toFrame.equiv f)).trans
    (P.suppression.endpoint f)

theorem suppression_minDegree (v : P.suppression.terminal.graph.Vertex) :
    2 ≤ P.suppression.terminal.graph.degree v := by
  change 2 ≤ P.suppression.terminal.map.toMultigraph.degree v
  rw [P.suppression.toFrame.degree_eq]
  exact (recovery hs hh q P.plan).minDegree _

theorem canonicalIso_suppressionMark (j : Fin s) :
    P.canonicalIso.equiv (P.suppressionMark j) = markedPresentationMarks q j := by
  change (recovery hs hh q P.plan).iso.equiv
    (P.suppression.toFrame.equiv (P.suppression.toFrame.equiv.symm
      ((recovery hs hh q P.plan).marks j))) = _
  rw [P.suppression.toFrame.equiv.apply_symm_apply]
  exact (recovery hs hh q P.plan).mark_iso j

theorem suppression_degreeTwoMarked (v : P.suppression.terminal.graph.Vertex)
    (hv : P.suppression.terminal.graph.degree v = 2) :
    ∃ j : Fin s, (Quotient.mk P.suppression.terminal.map.vertexSetoid
      (P.suppressionMark j) : P.suppression.terminal.map.Vertex) = v := by
  have hw : (recovery hs hh q P.plan).terminal.graph.degree
      (P.suppression.toFrame.vertexEquiv v) = 2 := by
    exact (P.suppression.toFrame.degree_eq v).symm.trans hv
  obtain ⟨j, hj⟩ := (recovery hs hh q P.plan).degreeTwoMarked _ hw
  refine ⟨j, P.suppression.toFrame.vertexEquiv.injective ?_⟩
  rw [P.suppression.toFrame.vertexEquiv_mk]
  change Quotient.mk (recovery hs hh q P.plan).terminal.map.vertexSetoid
    (P.suppression.toFrame.equiv (P.suppression.toFrame.equiv.symm
      ((recovery hs hh q P.plan).marks j))) = _
  rw [P.suppression.toFrame.equiv.apply_symm_apply]
  exact hj

/-- The prescribed retained mark is the actual image of the original peak corner. -/
theorem coreIso_peakCorner_start (j : Fin s) :
    P.forests.coreIso.equiv
      (P.forests.traceHistory.terminal.orientation.cornerStartEquiv
        (P.forests.traceHistory.transport.corners
          (Quotient.mk P.forests.ribbon.map.cornerSetoid
            (tracePeakMark K P.powers j (NeZero.pos K) (P.powers_pos j))))).val =
      ((frame hs hh q P.plan).mark j).val := by
  let c := P.forests.traceHistory.transport.corners
    (Quotient.mk P.forests.ribbon.map.cornerSetoid
      (tracePeakMark K P.powers j (NeZero.pos K) (P.powers_pos j)))
  let a : (ribbon q P.plan).orientation.StartFlag :=
    ⟨P.forests.coreIso.equiv
      (P.forests.traceHistory.terminal.orientation.cornerStartEquiv c).val,
      (P.forests.coreIso_endpoint _).trans
        (P.forests.traceHistory.terminal.orientation.cornerStartEquiv c).property⟩
  have hc : (ribbon q P.plan).orientation.cornerStartEquiv.symm a =
      (ribbon q P.plan).orientation.cornerStartEquiv.symm ((frame hs hh q P.plan).mark j) := by
    change Quotient.mk (ribbon q P.plan).map.cornerSetoid
      (P.forests.coreIso.equiv
        (P.forests.traceHistory.terminal.orientation.cornerStartEquiv c).val) = _
    rw [← FlagIso.cornerEquiv_mk]
    have hstart := P.forests.traceHistory.terminal.orientation.cornerStartEquiv.symm_apply_apply c
    change (Quotient.mk P.forests.traceHistory.terminal.map.cornerSetoid
      (P.forests.traceHistory.terminal.orientation.cornerStartEquiv c).val :
        P.forests.traceHistory.terminal.map.Corner) = c at hstart
    rw [hstart]
    exact P.forests.traceHistory_marked_corner j
  exact congrArg Subtype.val ((ribbon q P.plan).orientation.cornerStartEquiv.symm.injective hc)

theorem suppression_mark_preserved (j : Fin s) :
    P.suppression.transport.inclusion (P.suppressionMark j) =
      (P.forests.traceHistory.terminal.orientation.cornerStartEquiv
        (P.forests.traceHistory.transport.corners
          (Quotient.mk P.forests.ribbon.map.cornerSetoid
            (tracePeakMark K P.powers j (NeZero.pos K) (P.powers_pos j))))).val := by
  apply P.forests.coreIso.equiv.injective
  rw [P.suppression.inclusion, P.coreIso_peakCorner_start]
  change (recovery hs hh q P.plan).transport.inclusion
    (P.suppression.toFrame.equiv (P.suppression.toFrame.equiv.symm
      ((recovery hs hh q P.plan).marks j))) = _
  rw [P.suppression.toFrame.equiv.apply_symm_apply,
    (recovery hs hh q P.plan).inclusion_eq, (recovery hs hh q P.plan).mark_iso j]
  rfl

theorem classIndex_eq :
    TraceRetainedClassFibre.classIndex hs (NeZero.pos K) P.powers_pos hh P.positiveMatching = q := by
  apply TraceRetainedClassFibre.classIndex_eq_of_concrete_reduction
    hs (NeZero.pos K) P.powers_pos hh P.positiveMatching q
    P.forests.traceHistory.transport P.forests.traceHistory.history
    (P.forests.traceHistory_minDegree (minDegree_two q P.plan))
    P.suppression.transport P.suppression.history P.suppressionMark
    P.suppression_mark_preserved P.suppression_degreeTwoMarked
    (P.canonicalIso.trans (presentationChart q).symm)
  intro j
  change (presentationChart q).equiv.symm
    (P.canonicalIso.equiv (P.suppressionMark j)) = _
  rw [P.canonicalIso_suppressionMark]
  exact (presentationChart q).equiv.symm_apply_apply _

def classFibre :
    TraceRetainedClassFibre.Fibre hs (NeZero.pos K) P.powers_pos hh q :=
  ⟨P.positiveMatching, P.classIndex_eq⟩

end Packet

namespace PacketAt

variable {s h K : ℕ} [NeZero K] {hs : 0 < s} {hh : 0 < h}
    {q : RetainedMapIndex s h} {n : Fin s → ℕ}

def classFibre (hn : ∀ j, 0 < n j) (P : PacketAt hs hh q K n) :
    TraceRetainedClassFibre.Fibre hs (NeZero.pos K) hn hh q := by
  rcases P with ⟨P, hp⟩
  subst n
  exact ⟨P.positiveMatching, P.classIndex_eq⟩

end PacketAt

end
end GinibreProducts.Ribbon.RetainedTracePacket
