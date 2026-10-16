import GinibreProducts.Ribbon.TracePositivePacketDecoding
import GinibreProducts.Ribbon.PositiveTracePacketExtensionality
import GinibreProducts.Ribbon.PositiveTracePacketAcceptance
import GinibreProducts.Ribbon.PositiveTracePlanRecovery

/-!
# Original positive matching fibres and independent packets

The forward chart keeps every original retained flag. The reverse map
uses the actual marked-class acceptance theorem on the decoded matching.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.TracePositiveClassFibre
noncomputable section

open TraceExpansion SignedPairing

namespace PresentedMatching

variable {s K h : ℕ} [NeZero K] {n : Fin s → ℕ}
    {hs : 0 < s} {hK : 0 < K} {hn : ∀ j, 0 < n j} {hh : 0 < h}
    {q : ClassIndex s h} (A : PresentedMatching hs hK hn hh q)

theorem packetAt_traceChart : A.packetAt.traceChart = A.planWordChart :=
  eq_of_heq ((PositiveTracePacket.PacketAt.traceChart_heq A.packetAt).trans
    A.packet_chart_heq)

theorem planWordChart_last
    (a : (PositiveTracePacket.ribbon A.wordPlan).orientation.StartFlag) :
    A.planWordChart.slots
      ⟨a, Fin.last ((PositiveTracePacket.levels A.wordPlan).residualLength a
        (A.planPeriods a))⟩ =
      (A.core.pruning.transport.inclusion (A.subdivisionIso.equiv a.val)).1 := by
  have hlast :
      A.planOriginalSlots
        ⟨a, Fin.last ((PositiveTracePacket.levels A.wordPlan).residualLength a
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
    (a : (PositiveTracePacket.ribbon A.wordPlan).orientation.StartFlag) :
    A.packetAt.originalFlag a.val =
      A.core.pruning.transport.inclusion (A.subdivisionIso.equiv a.val) := by
  rw [PositiveTracePacket.PacketAt.originalFlag_start, A.packetAt_traceChart]
  apply Prod.ext
  · exact A.planWordChart_last a
  · exact (A.planStartEquiv a).property.symm.trans
      (A.core.pruning.transport.orientation (A.planStartEquiv a).val)

/-- The encoded chart preserves every original core flag, including both
endpoint roles of the same retained side. -/
theorem packetAt_originalFlag
    (f : (PositiveTracePacket.ribbon A.wordPlan).Flag) :
    A.packetAt.originalFlag f =
      A.core.pruning.transport.inclusion (A.subdivisionIso.equiv f) := by
  let e : FlagIso (PositiveTracePacket.ribbon A.wordPlan).map
      ((PositiveTracePacket.levels A.wordPlan).corePairing.flagMap
        (PositiveTracePacket.ribbon A.wordPlan).orientation.boundaryStep) :=
    A.packet.forests.corePresentation
  have hs (a : (PositiveTracePacket.ribbon A.wordPlan).orientation.StartFlag) :
      e.equiv.symm (a, false) = a.val :=
    (PositiveTracePacket.ribbon A.wordPlan).orientation.literalStartPairingFlagIso_symm_start
      (PositiveTracePacket.levels A.wordPlan).rawColoring a
  have ht (a : (PositiveTracePacket.ribbon A.wordPlan).orientation.StartFlag) :
      e.equiv.symm (a, true) = (PositiveTracePacket.ribbon A.wordPlan).map.r0 a.val :=
    (PositiveTracePacket.ribbon A.wordPlan).orientation.literalStartPairingFlagIso_symm_end
      (PositiveTracePacket.levels A.wordPlan).rawColoring a
  obtain ⟨⟨a, b⟩, rfl⟩ := e.equiv.symm.surjective f
  cases b with
  | false =>
      rw [hs a]
      exact A.packetAt_originalFlag_start a
  | true =>
      rw [ht a]
      have hflag := PositiveTracePacket.PacketAt.originalFlag_r0 A.packetAt a.val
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
    (q : ClassIndex s h)

/-- The reverse map retains the exact decoded original matching. -/
def presentedFromPacketAt (P : PositiveTracePacket.PacketAt hs q.2 K n) :
    PresentedMatching hs hK hn hh q :=
  presentedMatchingEquiv hs hK hn hh q (P.classFibre hn hh)

theorem presentedFromPacketAt_original
    (P : PositiveTracePacket.PacketAt hs q.2 K n) :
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
    {p r : EdgeSubdivisionColors.Plan (Limits.ActualModerateGraphSum.presentation q.2) K}
    (he : p = r) :
    PositiveTracePacket.planFlagCongr he =
      EdgeSubdivisionColors.Plan.subdivisionFlagCongr
        (Limits.ActualModerateGraphSum.markedPresentationOrientation q.2)
        (PositiveTracePacket.auxiliaryRaw r) he := by
  subst r
  rfl

/-- Every actual unit word, partial matching and chosen occurrence is
recovered when the independently decoded packet is extracted again. -/
theorem packetAt_presentedFromPacketAt
    (P : PositiveTracePacket.PacketAt hs q.2 K n) :
    (presentedFromPacketAt hs hK hn hh q P).packetAt = P := by
  rcases P with ⟨P, hp⟩
  subst n
  let A := P.presented hh
  let R : PositiveTracePacket.PacketAt hs q.2 K P.powers := ⟨P, rfl⟩
  change A.packetAt = R
  have hplan : A.packet.plan = R.val.plan := P.presented_wordPlan hh
  apply PositiveTracePacket.PacketAt.ext_of_plan_matching_retained
    A.packetAt R hplan
  · exact A.packetAt_matching
  · intro f
    have hfirst :
        R.originalFlag (PositiveTracePacket.planFlagCongr hplan f) =
          P.forests.expansionIso.equiv (P.forests.retainedFlag
            (EdgeSubdivisionColors.Plan.subdivisionFlagCongr
              (Limits.ActualModerateGraphSum.markedPresentationOrientation q.2)
              (PositiveTracePacket.auxiliaryRaw P.plan) (P.presented_wordPlan hh) f)) := by
      rw [planFlagCongr_eq (q := q) hplan]
      rfl
    exact hfirst.trans ((P.presented_subdivision_original hh f).symm.trans
      (A.packetAt_originalFlag f).symm)

/-- The actual original marked-class fibre is exactly the independent
unit-word, contour and marked-occurrence packet carrier. -/
def presentedMatchingEquivPacketAt :
    PresentedMatching hs hK hn hh q ≃ PositiveTracePacket.PacketAt hs q.2 K n where
  toFun A := A.packetAt
  invFun P := presentedFromPacketAt hs hK hn hh q P
  left_inv := presentedFromPacketAt_packetAt hs hK hn hh q
  right_inv := packetAt_presentedFromPacketAt hs hK hn hh q

theorem natCard_presentedMatching_eq_packetAt :
    Nat.card (PresentedMatching hs hK hn hh q) =
      Nat.card (PositiveTracePacket.PacketAt hs q.2 K n) :=
  Nat.card_congr (presentedMatchingEquivPacketAt hs hK hn hh q)

end
end GinibreProducts.Ribbon.TracePositiveClassFibre
