import GinibreProducts.Ribbon.RetainedTracePacket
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

variable {s h K : ℕ} [NeZero K] {hs : 0 < s}
    {q : RetainedMapIndex s h} (P : Packet hs q K)

/-- Transfer the same actual endpoint suppression through the leaf-pruning chart. -/
structure Suppression (P : Packet hs q K) where
  terminal : FiniteOrientedRibbon
  transport : RibbonSuppressionTransport P.forests.traceHistory.terminal terminal
  history : transport.IsDegreeTwoSuppression
  toFrame : FlagIso terminal.map (recovery hs q P.plan).terminal.map
  endpoint : ∀ f, (recovery hs q P.plan).terminal.orientation.endpoint (toFrame.equiv f) =
    terminal.orientation.endpoint f
  inclusion : ∀ f, P.forests.coreIso.equiv (transport.inclusion f) =
    (recovery hs q P.plan).transport.inclusion (toFrame.equiv f)

def suppression : Suppression P := by
  apply Classical.choice
  obtain ⟨C, u, hu, e, he, hi⟩ :=
    (recovery hs q P.plan).history.transfer P.forests.traceHistory.terminal
      P.forests.coreIso P.forests.coreIso_endpoint
  exact ⟨{
    terminal := C
    transport := u
    history := hu
    toFrame := e
    endpoint := he
    inclusion := hi }⟩

def suppressionMark (j : Fin s) : P.suppression.terminal.Flag :=
  P.suppression.toFrame.equiv.symm ((recovery hs q P.plan).marks j)

def canonicalIso : FlagIso P.suppression.terminal.map (presentation q).flagMap :=
  P.suppression.toFrame.trans (recovery hs q P.plan).iso

theorem canonicalIso_suppressionMark (j : Fin s) :
    P.canonicalIso.equiv (P.suppressionMark j) = markedPresentationMarks q j := by
  simpa only [canonicalIso, FlagIso.trans, Equiv.trans_apply, suppressionMark, Equiv.apply_symm_apply]
    using (recovery hs q P.plan).mark_iso j

theorem suppression_degreeTwoMarked (v : P.suppression.terminal.graph.Vertex)
    (hv : P.suppression.terminal.graph.degree v = 2) :
    ∃ j : Fin s, (Quotient.mk P.suppression.terminal.map.vertexSetoid
      (P.suppressionMark j) : P.suppression.terminal.map.Vertex) = v := by
  have hw := (P.suppression.toFrame.degree_eq v).symm.trans hv
  obtain ⟨j, hj⟩ := (recovery hs q P.plan).degreeTwoMarked _ hw
  refine ⟨j, P.suppression.toFrame.vertexEquiv.injective ?_⟩
  simpa only [FlagIso.vertexEquiv_mk, suppressionMark, Equiv.apply_symm_apply] using hj

/-- The prescribed retained mark is the actual image of the original peak corner. -/
theorem coreIso_peakCorner_start (j : Fin s) :
    P.forests.coreIso.equiv
      (P.forests.traceHistory.terminal.orientation.cornerStartEquiv
        (P.forests.traceHistory.transport.corners
          (Quotient.mk P.forests.ribbon.map.cornerSetoid
            (tracePeakMark K P.powers j (NeZero.pos K) (P.powers_pos j))))).val =
      ((frame hs q P.plan).mark j).val := by
  let c := P.forests.traceHistory.transport.corners
    (Quotient.mk P.forests.ribbon.map.cornerSetoid
      (tracePeakMark K P.powers j (NeZero.pos K) (P.powers_pos j)))
  let O := P.forests.traceHistory.terminal.orientation
  let Q := (ribbon q P.plan).orientation
  let e := P.forests.coreIso.orientedStartEquiv O Q P.forests.coreIso_endpoint
  change (e (O.cornerStartEquiv c)).val = _
  refine congrArg Subtype.val (Q.cornerStartEquiv.symm.injective ?_)
  change Quotient.mk (ribbon q P.plan).map.cornerSetoid
    (P.forests.coreIso.equiv (O.cornerStartEquiv c).val) = _
  rw [← FlagIso.cornerEquiv_mk, ← FaceOrientation.cornerStartEquiv_symm_apply, Equiv.symm_apply_apply]
  exact P.forests.traceHistory_marked_corner j

theorem suppression_mark_preserved (j : Fin s) :
    P.suppression.transport.inclusion (P.suppressionMark j) =
      (P.forests.traceHistory.terminal.orientation.cornerStartEquiv
        (P.forests.traceHistory.transport.corners
          (Quotient.mk P.forests.ribbon.map.cornerSetoid
            (tracePeakMark K P.powers j (NeZero.pos K) (P.powers_pos j))))).val := by
  apply P.forests.coreIso.equiv.injective
  rw [P.suppression.inclusion, P.coreIso_peakCorner_start]
  rw [suppressionMark, Equiv.apply_symm_apply, (recovery hs q P.plan).inclusion_eq,
    (recovery hs q P.plan).mark_iso j]
  rfl

theorem classIndex_eq :
    TraceRetainedClassFibre.classIndex hs (NeZero.pos K) P.powers_pos P.positiveMatching = q := by
  apply TraceRetainedClassFibre.classIndex_eq_of_concrete_reduction
    hs (NeZero.pos K) P.powers_pos P.positiveMatching q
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
    TraceRetainedClassFibre.Fibre hs (NeZero.pos K) P.powers_pos q :=
  ⟨P.positiveMatching, P.classIndex_eq⟩

end Packet

namespace PacketAt

variable {s h K : ℕ} [NeZero K] {hs : 0 < s}
    {q : RetainedMapIndex s h} {n : Fin s → ℕ}

def classFibre (hn : ∀ j, 0 < n j) (P : PacketAt hs q K n) :
    TraceRetainedClassFibre.Fibre hs (NeZero.pos K) hn q := by
  rcases P with ⟨P, hp⟩
  subst n
  exact ⟨P.positiveMatching, P.classIndex_eq⟩

end PacketAt

end
end GinibreProducts.Ribbon.RetainedTracePacket
