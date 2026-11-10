import GinibreProducts.Ribbon.RetainedTraceContours
import GinibreProducts.Ribbon.RetainedTracePacket
import GinibreProducts.Ribbon.TraceCornerRowChart
import GinibreProducts.Ribbon.TraceWordChartTransport
import GinibreProducts.Ribbon.BoundaryDecoderUniqueness
import GinibreProducts.Ribbon.RetainedTraceMatching

/-!
# Encoding and decoding the retained packet

The actual row chart is pulled through the insertion chart. Every original
partner and trace position is retained. The same original first-block peak
then fixes the independently constructed decoder's powers and chart.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.TraceRetainedClassFibre.PresentedMatching
noncomputable section
open TraceExpansion Series.TreeContour RibbonColoredContours RetainedTracePacket

variable {s K h : ℕ} [NeZero K] {n : Fin s → ℕ}
    {hs : 0 < s} {hK : 0 < K} {hn : ∀ j, 0 < n j} {hh : 0 < h}
    {q : ActualMapClass.RetainedMapIndex s h} (A : PresentedMatching hs hK hn hh q)

theorem planStartEquiv_mark (j : Fin s) :
    A.planStartEquiv ((RetainedTracePacket.frame hs hh q A.wordPlan).mark j) =
      (A.core.pruning.expandedPeak hn j).1 := by
  apply Subtype.ext
  change A.subdivisionIso.equiv (RetainedTracePacket.endpointEmbedding q A.wordPlan
    (markedPresentationMarks q j)) = (A.core.pruning.expandedPeak hn j).1.val
  rw [A.subdivisionIso_endpointEmbedding]
  have hmark : A.pullFlag (markedPresentationMarks q j) = A.core.marks j := by
    apply A.coreIso.equiv.injective
    rw [A.coreIso_pullFlag, A.coreIso_mark]
  rw [hmark, A.core.partialMarks]
  exact (A.core.pruning.expandedPeak_coreMark hn j).symm

theorem planLabel_eq
    (a : (RetainedTracePacket.ribbon q A.wordPlan).orientation.StartFlag) :
    (RetainedTracePacket.frame hs hh q A.wordPlan).label a =
      A.core.pruning.transport.traceExpansionLabel (A.planStartEquiv a) := by
  let B := RetainedTracePacket.frame hs hh q A.wordPlan
  let j := B.label a
  have hab : (RetainedTracePacket.ribbon q A.wordPlan).map.faceSetoid
      a.val (B.mark j).val := by
    apply ((RetainedTracePacket.ribbon q A.wordPlan).orientation.face_iff_boundaryStep_sameCycle
      a (B.mark j)).mpr
    apply B.label_cycle
    exact (B.mark_label j).symm
  have hf := congrArg A.subdivisionIso.faceEquiv (Quotient.sound hab)
  have hl := congrArg A.core.pruning.transport.traceFaceLabel hf
  change A.core.pruning.transport.traceExpansionLabel (A.planStartEquiv a) =
    A.core.pruning.transport.traceExpansionLabel (A.planStartEquiv (B.mark j)) at hl
  rw [A.planStartEquiv_mark, A.core.pruning.expandedPeak_label hn j] at hl
  exact hl.symm

/-- Each chosen mark is the same original first-block peak occurrence,
transported through the literal gap-coordinate equivalence. -/
def planMarks : SignedPairing.OwnedBoundaryMarkChoices
    (fun a => (RetainedTracePacket.levels q A.wordPlan).residualLength a (A.planPeriods a))
    (RetainedTracePacket.levels q A.wordPlan).incomingPhase
    (fun a => a)
    (RetainedTracePacket.frame hs hh q A.wordPlan).mark := by
  intro j
  let x := A.planOriginalSlots.symm (A.core.pruning.expandedPeak hn j)
  refine ⟨x, ?_, ?_⟩
  · apply A.planStartEquiv.injective
    rw [A.planStartEquiv_mark]
    exact congrArg Sigma.fst
      (A.planOriginalSlots.apply_symm_apply (A.core.pruning.expandedPeak hn j))
  · have hp := A.planOriginalSlots_phase x
    rw [A.planOriginalSlots.apply_symm_apply] at hp
    exact hp.trans (A.core.pruning.expandedPeak_phase hn j)

def packet : RetainedTracePacket.Packet hs hh q (K := K) where
  plan := A.wordPlan
  forests :=
    { periods := A.planPeriods
      contours := A.planContours
      marks := A.planMarks }

@[simp] theorem packet_plan : A.packet.plan = A.wordPlan := rfl

theorem packet_mark_original (j : Fin s) :
    A.planOriginalSlots (A.packet.forests.marks j).val = A.core.pruning.expandedPeak hn j :=
  A.planOriginalSlots.apply_symm_apply _

end

noncomputable section

open TraceExpansion RibbonColoredContours RetainedTracePacket

private theorem ownedChart_heq_of_chart
    {α : Type} [Fintype α] {β : Type*} {K s : ℕ} [NeZero K]
    {P : SignedPairing α} {next : Equiv.Perm α} {ℓ : α → ℕ}
    {phase : α → ZMod (2 * K)} {coreColor : α → Fin K}
    {owner : α → β} {marked : Fin s → β}
    (B : SignedPairing.OwnedBoundaryDecoder P next ℓ phase coreColor owner marked)
    (T : ∀ a, Series.TreeContour.PartialGinibreContour K (phase a) (ℓ a))
    (marks : SignedPairing.OwnedBoundaryMarkChoices ℓ phase owner marked)
    {n : Fin s → ℕ}
    (C : TraceWordChart (SignedPairing.boundaryExpandPartialPairing P ℓ phase T)
      (SignedPairing.boundaryExpandNext ℓ next) K
      (SignedPairing.boundaryExpandColor ℓ phase coreColor) n)
    (hlabel : ∀ x, (C.slots x).1 = (B.data marks).label x)
    (hmarks : ∀ j, (C.slots ((B.data marks).mark j)).2.val = K) :
    HEq (B.chart T marks) C := by
  exact (B.data marks).traceWordChart_heq_of_chart
    (P := SignedPairing.boundaryExpandPartialPairing P ℓ phase T)
    (color := SignedPairing.boundaryExpandColor ℓ phase coreColor)
    (SignedPairing.boundaryExpand_letter P ℓ phase coreColor T B.terminal)
    C hlabel hmarks

/-- The row-coordinate transport preserves the full boundary data after
identifying the source levels with their pullback. -/
private theorem rowTransport {F H : FiniteOrientedRibbon} {K : ℕ} [NeZero K]
    (D : LevelData H K) (e : FlagIso F.map H.map)
    (hO : ∀ f, H.orientation.endpoint (e.equiv f) = F.orientation.endpoint f)
    (m : H.orientation.StartFlag → ℕ) {E : LevelData F K} (hE : E = D.pullback e)
    (U : D.IndependentContours m)
    (x : SignedPairing.BoundarySlots (fun a => E.residualLength a (m (D.startEquiv e hO a)))) :
    let start := D.startEquiv e hO
    let periods := fun a => m (start a)
    let len := fun a => E.residualLength a (periods a)
    let targetLen := fun b => D.residualLength b (m b)
    let slot := Equiv.sigmaCongr start (fun a => finCongr (congrArg (· + 1)
      ((congrArg (fun L : LevelData F K => L.residualLength a (periods a)) hE).trans
        (D.pullback_residualLength e hO a (periods a)))))
    let T := levelDataContoursCongr hE.symm periods ((D.independentContoursEquiv e hO m).symm U)
    let P := E.expandedPairing periods T
    let Q := D.expandedPairing m U
    slot (SignedPairing.boundaryExpandNext len F.orientation.boundaryStep x) =
        SignedPairing.boundaryExpandNext targetLen H.orientation.boundaryStep (slot x) ∧
      SignedPairing.boundaryExpandColor len E.incomingPhase E.coreColor x =
        SignedPairing.boundaryExpandColor targetLen D.incomingPhase D.coreColor (slot x) ∧
      P.transpose x = Q.transpose (slot x) ∧ slot (P.partner x) = Q.partner (slot x) := by
  subst E
  let T := (D.independentContoursEquiv e hO m).symm U
  have hs := D.expandedPairing_transpose e hO m T x
  have hp := D.expandedPairing_partner e hO m T x
  have hT : D.independentContoursEquiv e hO m T = U := Equiv.apply_symm_apply _ _
  rw [hT] at hs hp
  exact ⟨D.expandedNext_naturality e hO m x, (D.expandedColor_naturality e hO m x).symm, hs, hp⟩

variable {s K h : ℕ} [NeZero K] {n : Fin s → ℕ}
    {hs : 0 < s} {hK : 0 < K} {hn : ∀ j, 0 < n j} {hh : 0 < h}
    {q : ActualMapClass.RetainedMapIndex s h} (A : PresentedMatching hs hK hn hh q)

local instance planStartFintype :
    Fintype (RetainedTracePacket.ribbon q A.wordPlan).orientation.StartFlag := Fintype.ofFinite _

private abbrev planRowData
    (x : SignedPairing.BoundarySlots
      (fun a => (RetainedTracePacket.levels q A.wordPlan).residualLength a (A.planPeriods a))) :=
  rowTransport A.core.pruning.ribbonLevelData A.subdivisionIso A.subdivisionIso_endpoint
    A.core.pruning.rowPeriods A.planLevelData_eq_pullback A.core.pruning.rowContours x

def planWordChart :
    TraceWordChart
      ((RetainedTracePacket.levels q A.wordPlan).expandedPairing A.planPeriods A.planContours)
      (SignedPairing.boundaryExpandNext
        (fun a => (RetainedTracePacket.levels q A.wordPlan).residualLength a (A.planPeriods a))
        (RetainedTracePacket.ribbon q A.wordPlan).orientation.boundaryStep)
      K (SignedPairing.boundaryExpandColor
        (fun a => (RetainedTracePacket.levels q A.wordPlan).residualLength a (A.planPeriods a))
        (RetainedTracePacket.levels q A.wordPlan).incomingPhase
        (RetainedTracePacket.levels q A.wordPlan).coreColor) n :=
  A.core.pruning.rowWordChart.reindex A.planRowSlots _ _ _
    (fun x => (A.planRowData x).1) (fun x => (A.planRowData x).2.1)
    (fun x => (A.planRowData x).2.2.1)

theorem planWordChart_matching : A.planWordChart.matching = A.original.val.val.val :=
  (A.core.pruning.rowWordChart.reindex_matching A.planRowSlots _ _ _
    (fun x => (A.planRowData x).1) (fun x => (A.planRowData x).2.1)
    (fun x => (A.planRowData x).2.2.1) (fun x => (A.planRowData x).2.2.2)).trans
      A.core.pruning.rowWordChart_matching

theorem planWordChart_slots
    (x : SignedPairing.BoundarySlots
      (fun a => (RetainedTracePacket.levels q A.wordPlan).residualLength a (A.planPeriods a))) :
    A.planWordChart.slots x =
      A.core.pruning.transport.traceExpansionSlots A.core.pruning.history.contractsDeletedSides
        (A.planOriginalSlots x) := by
  change A.core.pruning.rowWordChart.slots (A.planRowSlots x) = _
  rw [A.core.pruning.rowWordChart_slots]
  apply congrArg (A.core.pruning.transport.traceExpansionSlots A.core.pruning.history.contractsDeletedSides)
  exact SignedPairing.boundarySlot_ext_of_face_val rfl rfl

theorem planWordChart_label
    (x : SignedPairing.BoundarySlots
      (fun a => (RetainedTracePacket.levels q A.wordPlan).residualLength a (A.planPeriods a))) :
    (A.planWordChart.slots x).1 = A.packet.forests.data.label x := by
  rw [A.planWordChart_slots]
  exact (A.core.pruning.transport.traceExpansionSlots_label
    A.core.pruning.history.contractsDeletedSides (A.planOriginalSlots x)).trans
      (A.planLabel_eq x.1).symm

theorem packet_powers : A.packet.powers = n :=
  A.packet.forests.data.powers_eq_of_chart A.planWordChart A.planWordChart_label

theorem packet_chart_heq : HEq A.packet.forests.chart A.planWordChart := by
  have hmarks : ∀ j, (A.planWordChart.slots (A.packet.forests.data.mark j)).2.val = K := by
    intro j
    change (A.planWordChart.slots (A.packet.forests.marks j).val).2.val = K
    rw [A.planWordChart_slots, A.packet_mark_original]
    exact A.core.pruning.expandedPeak_slots_val hn j
  exact ownedChart_heq_of_chart
    ((RetainedTracePacket.frame hs hh q A.wordPlan).decoder
      (RetainedTracePacket.levels q A.wordPlan) A.planPeriods)
    A.planContours A.planMarks A.planWordChart A.planWordChart_label hmarks

theorem packet_decode_eq_original :
    (⟨A.packet.powers, A.packet.matching⟩ :
      Σ m : Fin s → ℕ, Probability.PerfectMatching (MixedTraceSlots K m)) =
      ⟨n, A.original.val.val.val⟩ := by
  let Q := (RetainedTracePacket.levels q A.wordPlan).expandedPairing A.planPeriods A.planContours
  let p := SignedPairing.boundaryExpandNext
    (fun a => (RetainedTracePacket.levels q A.wordPlan).residualLength a (A.planPeriods a))
    (RetainedTracePacket.ribbon q A.wordPlan).orientation.boundaryStep
  let color := SignedPairing.boundaryExpandColor
    (fun a => (RetainedTracePacket.levels q A.wordPlan).residualLength a (A.planPeriods a))
    (RetainedTracePacket.levels q A.wordPlan).incomingPhase
    (RetainedTracePacket.levels q A.wordPlan).coreColor
  have hc :
      (⟨A.packet.powers, A.packet.forests.chart⟩ :
        Σ m : Fin s → ℕ, TraceWordChart Q p K color m) =
      ⟨n, A.planWordChart⟩ := Sigma.ext A.packet_powers A.packet_chart_heq
  have hm := congrArg
    (fun x : Σ m : Fin s → ℕ, TraceWordChart Q p K color m =>
      (⟨x.1, x.2.matching⟩ :
        Σ m : Fin s → ℕ, Probability.PerfectMatching (MixedTraceSlots K m))) hc
  change (⟨A.packet.powers, A.packet.matching⟩ :
      Σ m : Fin s → ℕ, Probability.PerfectMatching (MixedTraceSlots K m)) =
    ⟨n, A.planWordChart.matching⟩ at hm
  rw [A.planWordChart_matching] at hm
  exact hm

def packetAt : RetainedTracePacket.PacketAt hs hh q K n := ⟨A.packet, A.packet_powers⟩

private theorem packetAt_rawMatching_heq
    (P : RetainedTracePacket.PacketAt hs hh q K n) :
    HEq P.matching.val.val.val P.val.matching := by
  rcases P with ⟨P, hp⟩
  subst n
  rfl

/-- The fixed-perimeter inverse retains the original matching itself. -/
theorem packetAt_matching : A.packetAt.matching = A.original := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  have hm : HEq A.packet.matching A.original.val.val.val :=
    (Sigma.mk.inj A.packet_decode_eq_original).2
  exact eq_of_heq ((packetAt_rawMatching_heq A.packetAt).trans hm)

end
end GinibreProducts.Ribbon.TraceRetainedClassFibre.PresentedMatching
