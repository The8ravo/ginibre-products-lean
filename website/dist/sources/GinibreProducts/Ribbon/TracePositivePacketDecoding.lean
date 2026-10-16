import GinibreProducts.Ribbon.TracePositivePacketEncoding
import GinibreProducts.Ribbon.TraceCornerRowChart
import GinibreProducts.Ribbon.TraceWordChartTransport
import GinibreProducts.Ribbon.BoundaryDecoderUniqueness
import GinibreProducts.Ribbon.PositiveTraceMatching

/-!
# Decoding the independently extracted positive packet

The actual row chart is pulled through the insertion chart. Every original
partner and trace position is retained. The same original first-block peak
then fixes the independently constructed decoder's powers and chart.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.TracePositiveClassFibre.PresentedMatching
noncomputable section

open TraceExpansion RibbonColoredContours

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

private def levelDataSlotEquiv {F : FiniteOrientedRibbon} {K : ℕ}
    {D E : LevelData F K} (hD : D = E) (m : F.orientation.StartFlag → ℕ) :
    SignedPairing.BoundarySlots (fun a => D.residualLength a (m a)) ≃
      SignedPairing.BoundarySlots (fun a => E.residualLength a (m a)) := by
  subst E
  exact Equiv.refl _

private theorem levelDataSlotEquiv_owner {F : FiniteOrientedRibbon} {K : ℕ}
    {D E : LevelData F K} (hD : D = E) (m : F.orientation.StartFlag → ℕ)
    (x : SignedPairing.BoundarySlots (fun a => D.residualLength a (m a))) :
    (levelDataSlotEquiv hD m x).1 = x.1 := by
  subst E
  rfl

private theorem levelDataSlotEquiv_position {F : FiniteOrientedRibbon} {K : ℕ}
    {D E : LevelData F K} (hD : D = E) (m : F.orientation.StartFlag → ℕ)
    (x : SignedPairing.BoundarySlots (fun a => D.residualLength a (m a))) :
    (levelDataSlotEquiv hD m x).2.val = x.2.val := by
  subst E
  rfl

private theorem levelDataWordChartCongr_slots {F : FiniteOrientedRibbon} {K s : ℕ} [NeZero K]
    {D E : LevelData F K} (hD : D = E) (m : F.orientation.StartFlag → ℕ)
    (T : D.IndependentContours m) {n : Fin s → ℕ}
    (C : TraceWordChart (D.expandedPairing m T)
      (SignedPairing.boundaryExpandNext (fun a => D.residualLength a (m a))
        F.orientation.boundaryStep) K
      (SignedPairing.boundaryExpandColor (fun a => D.residualLength a (m a))
        D.incomingPhase D.coreColor) n)
    (x : SignedPairing.BoundarySlots (fun a => E.residualLength a (m a))) :
    (levelDataWordChartCongr hD m T C).slots x =
      C.slots (levelDataSlotEquiv hD.symm m x) := by
  subst E
  rfl

variable {s K h : ℕ} [NeZero K] {n : Fin s → ℕ}
    {hs : 0 < s} {hK : 0 < K} {hn : ∀ j, 0 < n j} {hh : 0 < h}
    {q : ClassIndex s h} (A : PresentedMatching hs hK hn hh q)

local instance planStartFintype :
    Fintype (PositiveTracePacket.ribbon A.wordPlan).orientation.StartFlag := Fintype.ofFinite _

theorem planPullbackContours_image :
    A.core.pruning.ribbonLevelData.independentContoursEquiv A.subdivisionIso
        A.subdivisionIso_endpoint A.core.pruning.rowPeriods A.planPullbackContours =
      A.core.pruning.rowContours :=
  (A.core.pruning.ribbonLevelData.independentContoursEquiv A.subdivisionIso
    A.subdivisionIso_endpoint A.core.pruning.rowPeriods).apply_symm_apply _

private theorem planPullback_transpose
    (x : SignedPairing.BoundarySlots
      (fun a => (A.core.pruning.ribbonLevelData.pullback A.subdivisionIso).residualLength
        a (A.planPeriods a))) :
    ((A.core.pruning.ribbonLevelData.pullback A.subdivisionIso).expandedPairing
        A.planPeriods A.planPullbackContours).transpose x =
      (A.core.pruning.ribbonLevelData.expandedPairing
        A.core.pruning.rowPeriods A.core.pruning.rowContours).transpose
          (A.core.pruning.ribbonLevelData.expandedSlotEquiv A.subdivisionIso
            A.subdivisionIso_endpoint A.core.pruning.rowPeriods x) := by
  have he := A.core.pruning.ribbonLevelData.expandedPairing_transpose A.subdivisionIso
    A.subdivisionIso_endpoint A.core.pruning.rowPeriods A.planPullbackContours x
  rw [A.planPullbackContours_image] at he
  exact he

private theorem planPullback_partner
    (x : SignedPairing.BoundarySlots
      (fun a => (A.core.pruning.ribbonLevelData.pullback A.subdivisionIso).residualLength
        a (A.planPeriods a))) :
    A.core.pruning.ribbonLevelData.expandedSlotEquiv A.subdivisionIso
        A.subdivisionIso_endpoint A.core.pruning.rowPeriods
          (((A.core.pruning.ribbonLevelData.pullback A.subdivisionIso).expandedPairing
            A.planPeriods A.planPullbackContours).partner x) =
      (A.core.pruning.ribbonLevelData.expandedPairing
        A.core.pruning.rowPeriods A.core.pruning.rowContours).partner
          (A.core.pruning.ribbonLevelData.expandedSlotEquiv A.subdivisionIso
            A.subdivisionIso_endpoint A.core.pruning.rowPeriods x) := by
  have he := A.core.pruning.ribbonLevelData.expandedPairing_partner A.subdivisionIso
    A.subdivisionIso_endpoint A.core.pruning.rowPeriods A.planPullbackContours x
  rw [A.planPullbackContours_image] at he
  exact he

def planPullbackWordChart :
    TraceWordChart
      ((A.core.pruning.ribbonLevelData.pullback A.subdivisionIso).expandedPairing
        A.planPeriods A.planPullbackContours)
      (SignedPairing.boundaryExpandNext
        (fun a => (A.core.pruning.ribbonLevelData.pullback A.subdivisionIso).residualLength
          a (A.planPeriods a)) (PositiveTracePacket.ribbon A.wordPlan).orientation.boundaryStep)
      K (SignedPairing.boundaryExpandColor
        (fun a => (A.core.pruning.ribbonLevelData.pullback A.subdivisionIso).residualLength
          a (A.planPeriods a))
        (A.core.pruning.ribbonLevelData.pullback A.subdivisionIso).incomingPhase
        (A.core.pruning.ribbonLevelData.pullback A.subdivisionIso).coreColor) n :=
  A.core.pruning.rowWordChart.reindex
    (A.core.pruning.ribbonLevelData.expandedSlotEquiv A.subdivisionIso
      A.subdivisionIso_endpoint A.core.pruning.rowPeriods)
    _ _ _
    (A.core.pruning.ribbonLevelData.expandedNext_naturality A.subdivisionIso
      A.subdivisionIso_endpoint A.core.pruning.rowPeriods)
    (fun x => (A.core.pruning.ribbonLevelData.expandedColor_naturality A.subdivisionIso
      A.subdivisionIso_endpoint A.core.pruning.rowPeriods x).symm)
    A.planPullback_transpose

theorem planPullbackWordChart_matching :
    A.planPullbackWordChart.matching = A.original.val.val.val := by
  have he := A.core.pruning.rowWordChart.reindex_matching
    (A.core.pruning.ribbonLevelData.expandedSlotEquiv A.subdivisionIso
      A.subdivisionIso_endpoint A.core.pruning.rowPeriods)
    _ _ _
    (A.core.pruning.ribbonLevelData.expandedNext_naturality A.subdivisionIso
      A.subdivisionIso_endpoint A.core.pruning.rowPeriods)
    (fun x => (A.core.pruning.ribbonLevelData.expandedColor_naturality A.subdivisionIso
      A.subdivisionIso_endpoint A.core.pruning.rowPeriods x).symm)
    A.planPullback_transpose A.planPullback_partner
  exact he.trans A.core.pruning.rowWordChart_matching

def planWordChart :
    TraceWordChart
      ((PositiveTracePacket.levels A.wordPlan).expandedPairing A.planPeriods A.planContours)
      (SignedPairing.boundaryExpandNext
        (fun a => (PositiveTracePacket.levels A.wordPlan).residualLength a (A.planPeriods a))
        (PositiveTracePacket.ribbon A.wordPlan).orientation.boundaryStep)
      K (SignedPairing.boundaryExpandColor
        (fun a => (PositiveTracePacket.levels A.wordPlan).residualLength a (A.planPeriods a))
        (PositiveTracePacket.levels A.wordPlan).incomingPhase
        (PositiveTracePacket.levels A.wordPlan).coreColor) n :=
  levelDataWordChartCongr A.planLevelData_eq_pullback.symm
    A.planPeriods A.planPullbackContours A.planPullbackWordChart

theorem planWordChart_matching : A.planWordChart.matching = A.original.val.val.val := by
  exact (levelDataWordChartCongr_matching A.planLevelData_eq_pullback.symm
    A.planPeriods A.planPullbackContours A.planPullbackWordChart).trans
      A.planPullbackWordChart_matching

private theorem planWordChart_original_coordinate
    (x : SignedPairing.BoundarySlots
      (fun a => (PositiveTracePacket.levels A.wordPlan).residualLength a (A.planPeriods a))) :
    A.core.pruning.rowSlotEquiv
      (A.core.pruning.ribbonLevelData.expandedSlotEquiv A.subdivisionIso
        A.subdivisionIso_endpoint A.core.pruning.rowPeriods
          (levelDataSlotEquiv A.planLevelData_eq_pullback A.planPeriods x)) =
      A.planOriginalSlots x := by
  apply SignedPairing.boundarySlot_ext_of_face_val
  · change A.planStartEquiv
      (levelDataSlotEquiv A.planLevelData_eq_pullback A.planPeriods x).1 =
        A.planStartEquiv x.1
    rw [levelDataSlotEquiv_owner]
  · rw [A.core.pruning.rowSlotEquiv_position,
      A.core.pruning.ribbonLevelData.expandedSlotEquiv_val,
      levelDataSlotEquiv_position, A.planOriginalSlots_val]

theorem planWordChart_slots
    (x : SignedPairing.BoundarySlots
      (fun a => (PositiveTracePacket.levels A.wordPlan).residualLength a (A.planPeriods a))) :
    A.planWordChart.slots x =
      A.core.pruning.transport.traceExpansionSlots A.core.pruning.history.contractsDeletedSides
        (A.planOriginalSlots x) := by
  rw [planWordChart, levelDataWordChartCongr_slots]
  change A.core.pruning.rowWordChart.slots
    (A.core.pruning.ribbonLevelData.expandedSlotEquiv A.subdivisionIso
      A.subdivisionIso_endpoint A.core.pruning.rowPeriods
        (levelDataSlotEquiv A.planLevelData_eq_pullback A.planPeriods x)) = _
  rw [A.core.pruning.rowWordChart_slots]
  change A.core.pruning.transport.traceExpansionSlots A.core.pruning.history.contractsDeletedSides
    (A.core.pruning.rowSlotEquiv
      (A.core.pruning.ribbonLevelData.expandedSlotEquiv A.subdivisionIso
        A.subdivisionIso_endpoint A.core.pruning.rowPeriods
          (levelDataSlotEquiv A.planLevelData_eq_pullback A.planPeriods x))) = _
  rw [A.planWordChart_original_coordinate]

omit [NeZero K] in
theorem planLabel_eq
    (a : (PositiveTracePacket.ribbon A.wordPlan).orientation.StartFlag) :
    (PositiveTracePacket.frame hs A.wordPlan).label a =
      A.core.pruning.transport.traceExpansionLabel (A.planStartEquiv a) := by
  have he := congrArg Sigma.fst (A.planOwner_eq a)
  rw [(PositiveTracePacket.frame hs A.wordPlan).owner_face, A.sideSlots_face,
    A.core.suppression.side_face] at he
  change (PositiveTracePacket.frame hs A.wordPlan).label a =
    traceFlagFaceLabel K n A.original.val.val.val
      (A.core.pruning.transport.faces.symm (A.core.suppression.faces.symm
        (A.core.suppression.faces (Quotient.mk A.core.pruning.core.map.faceSetoid
          (A.planStartEquiv a).val)))) at he
  rw [A.core.suppression.faces.symm_apply_apply] at he
  exact he

theorem planWordChart_label
    (x : SignedPairing.BoundarySlots
      (fun a => (PositiveTracePacket.levels A.wordPlan).residualLength a (A.planPeriods a))) :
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
    ((PositiveTracePacket.frame hs A.wordPlan).decoder
      (PositiveTracePacket.levels A.wordPlan) A.planPeriods)
    A.planContours A.planMarks A.planWordChart A.planWordChart_label hmarks

theorem packet_decode_eq_original :
    (⟨A.packet.powers, A.packet.matching⟩ :
      Σ m : Fin s → ℕ, Probability.PerfectMatching (MixedTraceSlots K m)) =
      ⟨n, A.original.val.val.val⟩ := by
  let Q := (PositiveTracePacket.levels A.wordPlan).expandedPairing A.planPeriods A.planContours
  let p := SignedPairing.boundaryExpandNext
    (fun a => (PositiveTracePacket.levels A.wordPlan).residualLength a (A.planPeriods a))
    (PositiveTracePacket.ribbon A.wordPlan).orientation.boundaryStep
  let color := SignedPairing.boundaryExpandColor
    (fun a => (PositiveTracePacket.levels A.wordPlan).residualLength a (A.planPeriods a))
    (PositiveTracePacket.levels A.wordPlan).incomingPhase
    (PositiveTracePacket.levels A.wordPlan).coreColor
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

def packetAt : PositiveTracePacket.PacketAt hs q.2 K n := ⟨A.packet, A.packet_powers⟩

private theorem packetAt_rawMatching_heq
    (P : PositiveTracePacket.PacketAt hs q.2 K n) :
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
end GinibreProducts.Ribbon.TracePositiveClassFibre.PresentedMatching
