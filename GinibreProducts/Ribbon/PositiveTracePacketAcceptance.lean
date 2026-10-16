import GinibreProducts.Ribbon.PositiveTraceMatching
import GinibreProducts.Ribbon.SuppressedForestHistory
import GinibreProducts.Ribbon.TraceReductionAcceptance
import GinibreProducts.Ribbon.PruningCornerNaturality

/-!
# The actual marked class of a decoded positive packet

The constructed leaf history and the very same subdivision recovery
transport the original manuscript peak corners to the prescribed raw
class marks. Thus the original matching belongs to its stated class,
without a class-index or mark-preservation hypothesis.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.PositiveTracePacket
noncomputable section

open TraceExpansion
open Limits.ActualModerateGraphSum

local instance acceptanceStartFintype (F : FiniteOrientedRibbon) :
    Fintype F.orientation.StartFlag := Fintype.ofFinite _

private theorem sideEquiv_trans {α β γ : Type*}
    {M : FlagMap α} {N : FlagMap β} {Q : FlagMap γ}
    (e : FlagIso M N) (d : FlagIso N Q) (a : M.Side) :
    (e.trans d).sideEquiv a = d.sideEquiv (e.sideEquiv a) := by
  induction a using Quotient.inductionOn with
  | h f => rfl

namespace Packet

variable {s h K : ℕ} [NeZero K] {hs : 0 < s}
    {q : TracePositiveClassFibre.ClassIndex s h} (P : Packet hs q.2 K)

/-- Pull the same concrete subdivision history back through the actual
terminal chart of the decoded leaf history. -/
structure Suppression (P : Packet hs q.2 K) where
  terminal : FiniteOrientedRibbon
  transport : RibbonSuppressionTransport P.forests.traceHistory.terminal terminal
  history : transport.IsDegreeTwoSuppression
  toFrame : FlagIso terminal.map (frame hs P.plan).terminal.map
  endpoint : ∀ f, (frame hs P.plan).terminal.orientation.endpoint (toFrame.equiv f) =
    terminal.orientation.endpoint f
  inclusion : ∀ f, P.forests.coreIso.equiv (transport.inclusion f) =
    (frame hs P.plan).transport.inclusion (toFrame.equiv f)

def suppression : Suppression P := by
  apply Classical.choice
  obtain ⟨C, u, hu, e, he, hi⟩ :=
    (frame hs P.plan).history.transfer P.forests.traceHistory.terminal
      P.forests.coreIso P.forests.coreIso_endpoint
  exact ⟨{
    terminal := C
    transport := u
    history := hu
    toFrame := e
    endpoint := he
    inclusion := hi }⟩

def canonicalIso : FlagIso P.suppression.terminal.map (presentation q.2).flagMap :=
  P.suppression.toFrame.trans (frame hs P.plan).iso

theorem canonicalIso_endpoint (f : P.suppression.terminal.Flag) :
    (markedPresentationOrientation q.2).endpoint (P.canonicalIso.equiv f) =
      P.suppression.terminal.orientation.endpoint f :=
  ((frame hs P.plan).endpoint (P.suppression.toFrame.equiv f)).trans
    (P.suppression.endpoint f)

theorem suppression_minDegree (v : P.suppression.terminal.graph.Vertex) :
    3 ≤ P.suppression.terminal.graph.degree v := by
  change 3 ≤ P.suppression.terminal.map.toMultigraph.degree v
  rw [P.suppression.toFrame.degree_eq]
  exact (recovery hs P.plan).minDegree _

private theorem expansionIso_symm_endpoint (f : P.forests.ribbon.Flag) :
    P.forests.expandedRibbon.orientation.endpoint (P.forests.expansionIso.equiv.symm f) =
      P.forests.ribbon.orientation.endpoint f := by
  have he := P.forests.expansionIso_endpoint (P.forests.expansionIso.equiv.symm f)
  rw [P.forests.expansionIso.equiv.apply_symm_apply] at he
  exact he.symm

private theorem peak_corner_preimage (j : Fin s) :
    P.forests.expansionIso.symm.cornerEquiv
      (Quotient.mk P.forests.ribbon.map.cornerSetoid
        (tracePeakMark K P.powers j (NeZero.pos K) (P.powers_pos j))) =
      Quotient.mk P.forests.expandedRibbon.map.cornerSetoid
        (P.forests.chosenStartFlag j) := by
  apply P.forests.expansionIso.cornerEquiv.injective
  rw [P.forests.chosen_peak_corner j]
  change Quotient.mk P.forests.ribbon.map.cornerSetoid
    (P.forests.expansionIso.equiv (P.forests.expansionIso.equiv.symm
      (tracePeakMark K P.powers j (NeZero.pos K) (P.powers_pos j)))) = _
  exact congrArg (Quotient.mk P.forests.ribbon.map.cornerSetoid)
    (P.forests.expansionIso.equiv.apply_symm_apply _)

theorem assignedReducedSide_owner (j : Fin s) :
    (markedSideData q.2).sideSlots
      (P.canonicalIso.sideEquiv
        (P.forests.traceHistory.transport.assignedReducedSide P.suppression.transport
          (Quotient.mk P.forests.ribbon.map.cornerSetoid
            (tracePeakMark K P.powers j (NeZero.pos K) (P.powers_pos j))))) =
      (frame hs P.plan).marked j := by
  let c : P.forests.ribbon.map.Corner := Quotient.mk _
    (tracePeakMark K P.powers j (NeZero.pos K) (P.powers_pos j))
  have hcorner := P.forests.traceHistory.history.assignedSide_naturality
    P.forests.boundaryDatum.history P.forests.expansionIso.symm
    P.forests.traceHistory.toBoundary P.expansionIso_symm_endpoint
    P.forests.traceHistory_boundary_square c
  have hsupp := P.suppression.history.isSuppression.sides_naturality
    (frame hs P.plan).history.isSuppression P.forests.coreIso P.suppression.toFrame
    P.forests.coreIso_endpoint P.suppression.inclusion
    (P.forests.traceHistory.transport.assignedSide c)
  change (markedSideData q.2).sideSlots
    ((P.suppression.toFrame.trans (frame hs P.plan).iso).sideEquiv
      (P.suppression.transport.sides
        (P.forests.traceHistory.transport.assignedSide c))) = _
  rw [sideEquiv_trans, hsupp]
  change (frame hs P.plan).sideSlots
    ((P.forests.traceHistory.toBoundary.trans P.forests.boundaryCoreIso).sideEquiv
      (P.forests.traceHistory.transport.assignedSide c)) = _
  rw [sideEquiv_trans, hcorner]
  change (frame hs P.plan).sideSlots (P.forests.boundaryCoreIso.sideEquiv
    (P.forests.boundaryDatum.transport.assignedSide
      (P.forests.expansionIso.symm.cornerEquiv
        (Quotient.mk P.forests.ribbon.map.cornerSetoid
          (tracePeakMark K P.powers j (NeZero.pos K) (P.powers_pos j)))))) = _
  rw [P.peak_corner_preimage]
  exact P.forests.boundaryDatum_owner_mark j

theorem concreteReductionMark_preserved (j : Fin s) :
    P.canonicalIso.equiv
      (TracePositiveClassFibre.concreteReductionMark
        P.forests.traceHistory.transport P.suppression.transport
        (NeZero.pos K) P.powers_pos j) = markedPresentationMarks q.2 j := by
  let side := P.forests.traceHistory.transport.assignedReducedSide P.suppression.transport
    (Quotient.mk P.forests.ribbon.map.cornerSetoid
      (tracePeakMark K P.powers j (NeZero.pos K) (P.powers_pos j)))
  let start := P.suppression.terminal.orientation.sideStartEquiv side
  let a : (markedPresentationOrientation q.2).StartFlag :=
    ⟨P.canonicalIso.equiv start.val, (P.canonicalIso_endpoint start.val).trans start.property⟩
  let b : (markedPresentationOrientation q.2).StartFlag :=
    ⟨markedPresentationMarks q.2 j, markedPresentationOrientation_mark q.2 j⟩
  have hside : (markedPresentationOrientation q.2).sideStartEquiv.symm a =
      (markedPresentationOrientation q.2).sideStartEquiv.symm b := by
    apply (markedSideData q.2).sideSlots.injective
    change (markedSideData q.2).sideSlots (P.canonicalIso.sideEquiv
      (Quotient.mk P.suppression.terminal.map.sideSetoid start.val)) = _
    have hstart : (Quotient.mk P.suppression.terminal.map.sideSetoid start.val :
        P.suppression.terminal.map.Side) = side :=
      P.suppression.terminal.orientation.sideStartEquiv.symm_apply_apply side
    rw [hstart]
    exact (P.assignedReducedSide_owner j).trans ((markedSideData q.2).sideSlots_mark j).symm
  exact congrArg Subtype.val
    ((markedPresentationOrientation q.2).sideStartEquiv.symm.injective hside)

theorem classIndex_eq (hh : 0 < h) :
    TracePositiveClassFibre.classIndex hs (NeZero.pos K) P.powers_pos hh P.positiveMatching = q :=
  TracePositiveClassFibre.classIndex_eq_of_concrete_reduction
    hs (NeZero.pos K) P.powers_pos hh P.positiveMatching q
    P.forests.traceHistory.transport P.forests.traceHistory.history
    (P.forests.traceHistory_minDegree (minDegree_two P.plan))
    P.suppression.transport P.suppression.history P.suppression_minDegree
    P.canonicalIso P.concreteReductionMark_preserved

def classFibre (hh : 0 < h) :
    TracePositiveClassFibre.Fibre hs (NeZero.pos K) P.powers_pos hh q :=
  ⟨P.positiveMatching, P.classIndex_eq hh⟩

end Packet

namespace PacketAt

variable {s h K : ℕ} [NeZero K] {hs : 0 < s} {n : Fin s → ℕ}
    {q : TracePositiveClassFibre.ClassIndex s h}

def classFibre (hn : ∀ j, 0 < n j) (hh : 0 < h) (P : PacketAt hs q.2 K n) :
    TracePositiveClassFibre.Fibre hs (NeZero.pos K) hn hh q := by
  rcases P with ⟨P, hp⟩
  subst n
  exact ⟨P.positiveMatching, P.classIndex_eq hh⟩

end PacketAt

end
end GinibreProducts.Ribbon.PositiveTracePacket
