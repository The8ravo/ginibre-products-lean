import GinibreProducts.Ribbon.RetainedTracePacketDecoding
import GinibreProducts.Ribbon.RetainedTracePacketExtensionality
import GinibreProducts.Ribbon.RetainedTracePacketAcceptance
import GinibreProducts.Ribbon.RetainedTracePlanRecovery

/-!
# Original positive matching fibres and independent packets

The forward chart keeps every original retained flag. The reverse map
uses the actual marked-class acceptance theorem on the decoded matching.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace GinibreProducts.Ribbon.TraceRetainedClassFibre
noncomputable section

open TraceExpansion SignedPairing RetainedTracePacket

local instance retainedHalfedgeFintype {s h : ℕ} (q : ActualMapClass.RetainedMapIndex s h) :
    Fintype (representative q).map.Halfedge :=
  (representative q).map.toMultigraph.dartFintype

namespace PresentedMatching

variable {s K h : ℕ} [NeZero K] {n : Fin s → ℕ}
    {hs : 0 < s} {hK : 0 < K} {hn : ∀ j, 0 < n j} {hh : 0 < h}
    {q : ActualMapClass.RetainedMapIndex s h} (A : PresentedMatching hs hK hn hh q)

theorem packetAt_traceChart : A.packetAt.traceChart = A.planWordChart :=
  eq_of_heq ((RetainedTracePacket.PacketAt.traceChart_heq A.packetAt).trans
    A.packet_chart_heq)

theorem planWordChart_last
    (a : (RetainedTracePacket.ribbon q A.wordPlan).orientation.StartFlag) :
    A.planWordChart.slots
      ⟨a, Fin.last ((RetainedTracePacket.levels q A.wordPlan).residualLength a
        (A.planPeriods a))⟩ =
      (A.core.pruning.transport.inclusion (A.subdivisionIso.equiv a.val)).1 := by
  have hlast :
      A.planOriginalSlots
        ⟨a, Fin.last ((RetainedTracePacket.levels q A.wordPlan).residualLength a
          (A.planPeriods a))⟩ =
        ⟨A.planStartEquiv a,
          Fin.last (A.core.pruning.transport.expansionLength (A.planStartEquiv a))⟩ := by
    apply boundarySlot_ext_of_face_val
    · exact A.planOriginalSlots_block _
    · exact (A.planOriginalSlots_val _).trans (A.planOriginalLength_eq a)
  rw [A.planWordChart_slots, hlast]
  change (A.core.pruning.transport.expansionStartEquiv
    A.core.pruning.history.contractsDeletedSides
      ⟨A.planStartEquiv a,
        Fin.last (A.core.pruning.transport.expansionLength (A.planStartEquiv a))⟩).val.1 = _
  rw [A.core.pruning.transport.expansionStartEquiv_last]
  rfl

theorem packetAt_originalFlag_start
    (a : (RetainedTracePacket.ribbon q A.wordPlan).orientation.StartFlag) :
    A.packetAt.originalFlag a.val =
      A.core.pruning.transport.inclusion (A.subdivisionIso.equiv a.val) := by
  rw [RetainedTracePacket.PacketAt.originalFlag_start, A.packetAt_traceChart]
  apply Prod.ext
  · exact A.planWordChart_last a
  · exact (A.planStartEquiv a).property.symm.trans
      (A.core.pruning.transport.orientation (A.planStartEquiv a).val)

/-- The encoded chart preserves every original core flag, including both
endpoint roles of the same retained side. -/
theorem packetAt_originalFlag
    (f : (RetainedTracePacket.ribbon q A.wordPlan).Flag) :
    A.packetAt.originalFlag f =
      A.core.pruning.transport.inclusion (A.subdivisionIso.equiv f) := by
  let e : FlagIso (RetainedTracePacket.ribbon q A.wordPlan).map
      ((RetainedTracePacket.levels q A.wordPlan).corePairing.flagMap
        (RetainedTracePacket.ribbon q A.wordPlan).orientation.boundaryStep) :=
    A.packet.forests.corePresentation
  have hs (a : (RetainedTracePacket.ribbon q A.wordPlan).orientation.StartFlag) :
      e.equiv.symm (a, false) = a.val :=
    (RetainedTracePacket.ribbon q A.wordPlan).orientation.literalStartPairingFlagIso_symm_start
      (RetainedTracePacket.levels q A.wordPlan).rawColoring a
  have ht (a : (RetainedTracePacket.ribbon q A.wordPlan).orientation.StartFlag) :
      e.equiv.symm (a, true) = (RetainedTracePacket.ribbon q A.wordPlan).map.r0 a.val :=
    (RetainedTracePacket.ribbon q A.wordPlan).orientation.literalStartPairingFlagIso_symm_end
      (RetainedTracePacket.levels q A.wordPlan).rawColoring a
  obtain ⟨⟨a, b⟩, rfl⟩ := e.equiv.symm.surjective f
  cases b with
  | false =>
      rw [hs a]
      exact A.packetAt_originalFlag_start a
  | true =>
      rw [ht a]
      have hflag := RetainedTracePacket.PacketAt.originalFlag_r0 A.packetAt a.val
      have hstart := congrArg
        (traceFlagMap K n A.packetAt.matching.val.val.val).r0
        (A.packetAt_originalFlag_start a)
      have halong := (congrArg A.core.pruning.transport.inclusion
        (A.subdivisionIso.map0 a.val)).trans
          (A.core.pruning.transport.along (A.subdivisionIso.equiv a.val))
      exact hflag.trans (hstart.trans halong.symm)

end PresentedMatching

variable {s K h : ℕ} [NeZero K] {n : Fin s → ℕ}
    (hs : 0 < s) (hK : 0 < K) (hn : ∀ j, 0 < n j) (hh : 0 < h)
    (q : ActualMapClass.RetainedMapIndex s h)

/-- The reverse map retains the exact decoded original matching. -/
def presentedFromPacketAt (P : RetainedTracePacket.PacketAt hs hh q K n) :
    PresentedMatching hs hK hn hh q :=
  presentedMatchingEquiv hs hK hn hh q (P.classFibre hn)

theorem presentedFromPacketAt_original
    (P : RetainedTracePacket.PacketAt hs hh q K n) :
    (presentedFromPacketAt hs hK hn hh q P).original = P.matching := by
  rcases P with ⟨P, hp⟩
  subst n
  rfl

theorem presentedFromPacketAt_packetAt
    (A : PresentedMatching hs hK hn hh q) :
    presentedFromPacketAt hs hK hn hh q A.packetAt = A := by
  apply PresentedMatching.ext hs hK hn hh
  exact (presentedFromPacketAt_original hs hK hn hh q A.packetAt).trans A.packetAt_matching

omit [NeZero K] in
private theorem planFlagCongr_eq
    {p r : EdgeSubdivisionColors.Plan (RetainedTracePacket.presentation q) K}
    (he : p = r) :
    RetainedTracePacket.planFlagCongr (q := q) he =
      EdgeSubdivisionColors.Plan.subdivisionFlagCongr (Q := RetainedTracePacket.presentation q)
        (RetainedTracePacket.markedPresentationOrientation q)
        (RetainedTracePacket.auxiliaryRaw q r) he := by
  subst r
  rfl

/-- Every actual unit word, partial matching and chosen occurrence is
recovered when the independently decoded packet is extracted again. -/
theorem packetAt_presentedFromPacketAt
    (P : RetainedTracePacket.PacketAt hs hh q K n) :
    (presentedFromPacketAt hs hK hn hh q P).packetAt = P := by
  rcases P with ⟨P, hp⟩
  subst n
  let A := P.presented (q := q)
  let R : RetainedTracePacket.PacketAt hs hh q K P.powers := ⟨P, rfl⟩
  change A.packetAt = R
  have hplan : A.packet.plan = R.val.plan := P.presented_wordPlan (q := q)
  apply RetainedTracePacket.PacketAt.ext_of_plan_matching_retained
    A.packetAt R hplan
  · exact A.packetAt_matching
  · intro f
    have hfirst :
        R.originalFlag (RetainedTracePacket.planFlagCongr (q := q) hplan f) =
          P.forests.expansionIso.equiv (P.forests.retainedFlag
            (EdgeSubdivisionColors.Plan.subdivisionFlagCongr (Q := RetainedTracePacket.presentation q)
              (RetainedTracePacket.markedPresentationOrientation q)
              (RetainedTracePacket.auxiliaryRaw q P.plan) (P.presented_wordPlan (q := q)) f)) := by
      rw [planFlagCongr_eq (q := q) hplan]
      rfl
    have hsecond :
        (A.core.pruning.transport.inclusion (A.subdivisionIso.equiv f) :
          MixedTraceSlots K P.powers × Bool) =
        P.forests.expansionIso.equiv (P.forests.retainedFlag
          (EdgeSubdivisionColors.Plan.subdivisionFlagCongr
            (Q := RetainedTracePacket.presentation q)
            (RetainedTracePacket.markedPresentationOrientation q)
            (RetainedTracePacket.auxiliaryRaw q P.plan)
            (P.presented_wordPlan (q := q)) f)) :=
      P.presented_subdivision_original (q := q) f
    have hthird :
        (A.packetAt.originalFlag f : MixedTraceSlots K P.powers × Bool) =
          A.core.pruning.transport.inclusion (A.subdivisionIso.equiv f) :=
      A.packetAt_originalFlag (q := q) f
    exact @Eq.trans (MixedTraceSlots K P.powers × Bool) _ _ _ hfirst
      (@Eq.trans (MixedTraceSlots K P.powers × Bool) _ _ _ hsecond.symm hthird.symm)

/-- The actual original marked-class fibre is exactly the independent
unit-word, contour and marked-occurrence packet carrier. -/
def presentedMatchingEquivPacketAt :
    PresentedMatching hs hK hn hh q ≃ RetainedTracePacket.PacketAt hs hh q K n where
  toFun A := A.packetAt
  invFun P := presentedFromPacketAt hs hK hn hh q P
  left_inv := presentedFromPacketAt_packetAt hs hK hn hh q
  right_inv := packetAt_presentedFromPacketAt hs hK hn hh q

/-- Literal original matching fibre, with retained bivalent marked vertices. -/
def fibreEquivPacketAt :
    Fibre hs hK hn hh q ≃ RetainedTracePacket.PacketAt hs hh q K n :=
  (presentedMatchingEquiv hs hK hn hh q).trans
    (presentedMatchingEquivPacketAt hs hK hn hh q)

theorem fibreEquivPacketAt_matching (A : Fibre hs hK hn hh q) :
    (fibreEquivPacketAt hs hK hn hh q A).matching = A.val := by
  change (presentedMatchingEquiv hs hK hn hh q A).packetAt.matching = A.val
  exact (presentedMatchingEquiv hs hK hn hh q A).packetAt_matching

include hK hn in
theorem finite_packetAt : Finite (RetainedTracePacket.PacketAt hs hh q K n) :=
  Finite.of_equiv (Fibre hs hK hn hh q) (fibreEquivPacketAt hs hK hn hh q)

/-- The direct packet count is the actual original matching-fibre count. -/
theorem card_fibre_eq_card_packetAt :
    Nat.card (Fibre hs hK hn hh q) =
      Nat.card (RetainedTracePacket.PacketAt hs hh q K n) :=
  Nat.card_congr (fibreEquivPacketAt hs hK hn hh q)

end
end GinibreProducts.Ribbon.TraceRetainedClassFibre
