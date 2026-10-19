import GinibreProducts.Ribbon.OwnedBoundaryDecoding
import GinibreProducts.Ribbon.TraceCornerRowChart
import GinibreProducts.Ribbon.TraceRetainedMarkedCore

/-!
# Independent forest restoration at prescribed retained corners

Each indexed mark belongs to one specified corner of an arbitrary oriented
ribbon. Its allowed positions are restricted to that corner's contour,
including the eligible terminal occurrence. No minimum-degree-three map,
side grouping, secondary suppression, or independent whole-face mark is used.

The final extraction theorem is an actual occurrence-level inverse: the
forest packet extracted from an original Wick gluing decodes to the same
labelled matching with exactly the original face powers.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.RetainedCornerForestDecoder
noncomputable section

open TraceExpansion Series.TreeContour
attribute [local instance] Classical.propDecidable

local instance cornerStartFintype (F : FiniteOrientedRibbon) :
    Fintype F.orientation.StartFlag := Fintype.ofFinite _

/-- Only the actual face circuits and the indexed retained corners are fixed. -/
structure Frame (F : FiniteOrientedRibbon) (s : ℕ) where
  label : F.orientation.StartFlag → Fin s
  label_next : ∀ a, label (F.orientation.boundaryStep a) = label a
  label_cycle : ∀ a b, label a = label b → F.orientation.boundaryStep.SameCycle a b
  mark : Fin s → F.orientation.StartFlag
  mark_label : ∀ j, label (mark j) = j
  connected : F.graph.Connected

namespace Frame

variable {F : FiniteOrientedRibbon} {s K : ℕ} [NeZero K]
    (A : Frame F s) (D : RibbonColoredContours.LevelData F K)

/-- Identity ownership fixes the precise corner, rather than a reduced side. -/
def decoder (m : F.orientation.StartFlag → ℕ) :
    SignedPairing.OwnedBoundaryDecoder D.corePairing F.orientation.boundaryStep
      (fun a => D.residualLength a (m a)) D.incomingPhase D.coreColor
      (fun a => a) A.mark where
  label := A.label
  label_next := A.label_next
  label_cycle := A.label_cycle
  ownerFace := A.label
  owner_face _ := rfl
  marked_face := A.mark_label
  seam := D.phase_seam m
  terminal := D.terminal_letter m
  core_compatible := D.coreColor_partner
  core_connected := D.corePresentation.incidenceEquiv.connected_map A.connected

end Frame

variable {F : FiniteOrientedRibbon} {s K : ℕ} [NeZero K]

/-- Independent local contours and original marks at the prescribed corners. -/
structure Packet (A : Frame F s) (D : RibbonColoredContours.LevelData F K) where
  periods : F.orientation.StartFlag → ℕ
  contours : D.IndependentContours periods
  marks : SignedPairing.OwnedBoundaryMarkChoices
    (fun a => D.residualLength a (periods a)) D.incomingPhase (fun a => a) A.mark

namespace Packet

variable {A : Frame F s} {D : RibbonColoredContours.LevelData F K} (P : Packet A D)

def data := (A.decoder D P.periods).data P.marks

def powers : Fin s → ℕ := P.data.powers

def chart := (A.decoder D P.periods).chart P.contours P.marks

def matching : Probability.PerfectMatching (MixedTraceSlots K P.powers) :=
  (A.decoder D P.periods).matching P.contours P.marks

theorem powers_pos (j : Fin s) : 0 < P.powers j := P.data.powers_pos j

theorem matching_compatible : WickQuotient.traceColorCompatible K P.powers P.matching :=
  (A.decoder D P.periods).matching_compatible P.contours P.marks

theorem matching_connected : (traceGraph K P.powers P.matching).Connected :=
  (A.decoder D P.periods).matching_connected P.contours P.marks

theorem matching_defect : (traceGraph K P.powers P.matching).defect = F.graph.defect :=
  ((A.decoder D P.periods).matching_defect P.contours P.marks).trans
    D.corePresentation.incidenceEquiv.defect_eq.symm

/-- The owner is the specified retained corner itself. -/
theorem mark_corner (j : Fin s) : (P.marks j).val.1 = A.mark j :=
  (P.marks j).property.1

theorem chart_mark (j : Fin s) : P.chart.slots (P.marks j).val = P.data.markSlot j :=
  (A.decoder D P.periods).chart_mark P.contours P.marks j

theorem chosen_mark_index (j : Fin s) : (P.chart.slots (P.marks j).val).2.val = K := by
  rw [P.chart_mark]
  rfl

theorem chosen_mark_face (j : Fin s) : (P.chart.slots (P.marks j).val).1 = j := by
  rw [P.chart_mark]
  rfl

/-- The two maps preserve the exact local occurrence, including a terminal. -/
def markPositionEquiv (j : Fin s) :
    SignedPairing.OwnedBoundaryMark
        (fun a => D.residualLength a (P.periods a)) D.incomingPhase
        (fun a => a) (A.mark j) ≃
      {i : Fin (D.residualLength (A.mark j) (P.periods (A.mark j)) + 1) //
        D.incomingPhase (A.mark j) + (i.val : ZMod (2 * K)) = (K : ZMod (2 * K))} where
  toFun x := by
    rcases x with ⟨⟨a, i⟩, ha, hi⟩
    change a = A.mark j at ha
    subst a
    exact ⟨i, hi⟩
  invFun i := ⟨⟨A.mark j, i.val⟩, rfl, i.property⟩
  left_inv x := by
    rcases x with ⟨⟨a, i⟩, ha, hi⟩
    change a = A.mark j at ha
    subst a
    rfl
  right_inv _ := rfl

end Packet

end
end GinibreProducts.Ribbon.RetainedCornerForestDecoder

namespace GinibreProducts.Ribbon.TraceCorePruning
noncomputable section

open TraceExpansion Series.TreeContour
attribute [local instance] Classical.propDecidable

variable {s K : ℕ} [NeZero K] {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)} (D : TraceCorePruning K n M)

local instance extractedCornerStartFintype : Fintype D.core.orientation.StartFlag :=
  Fintype.ofFinite _

/-- The indexed mark remains at the exact corner reached by the original peak. -/
def retainedCornerFrame (hn : ∀ j, 0 < n j) :
    RetainedCornerForestDecoder.Frame D.core s where
  label := D.transport.traceExpansionLabel
  label_next := D.transport.traceExpansionLabel_next
  label_cycle := D.transport.traceExpansionLabel_cycle
  mark j := (D.rowSlotEquiv.symm (D.expandedPeak hn j)).1
  mark_label j := by
    have h := congrArg Sigma.fst (D.rowSlotEquiv.apply_symm_apply (D.expandedPeak hn j))
    change (D.rowSlotEquiv.symm (D.expandedPeak hn j)).1 = _ at h
    rw [h]
    exact D.expandedPeak_label hn j
  connected := D.connected

/-- This corner is the retained image of the manuscript's original marked corner. -/
theorem retainedCornerFrame_mark (hn : ∀ j, 0 < n j) (j : Fin s) :
    ((D.retainedCornerFrame hn).mark j).val = D.corePeakMark (NeZero.pos K) hn j := by
  have hcoord := congrArg Sigma.fst
    (D.rowSlotEquiv.apply_symm_apply (D.expandedPeak hn j))
  change (D.rowSlotEquiv.symm (D.expandedPeak hn j)).1 = _ at hcoord
  change (D.rowSlotEquiv.symm (D.expandedPeak hn j)).1.val = _
  rw [hcoord]
  have h := D.expandedPeak_owner hn j
  change (D.core.orientation.sideStartEquiv.symm (D.expandedPeak hn j).1) = _ at h
  have hc := congrArg D.core.orientation.sideStartEquiv h
  rw [D.core.orientation.sideStartEquiv.apply_symm_apply] at hc
  change (D.expandedPeak hn j).1.val = _
  rw [congrArg Subtype.val hc]
  change (D.core.orientation.sideStartEquiv
    (D.core.orientation.sideStartEquiv.symm
      (D.core.orientation.cornerStartEquiv
        (D.transport.corners (D.firstPeakCorner hn j))))).val = _
  rw [D.core.orientation.sideStartEquiv.apply_symm_apply]
  rw [D.firstPeakCorner_eq_tracePeakMark hn j]
  rfl

/-- Extract actual contours and the same original literal peak coordinates. -/
def retainedCornerPacket (hn : ∀ j, 0 < n j) :
    RetainedCornerForestDecoder.Packet (D.retainedCornerFrame hn) D.ribbonLevelData where
  periods := D.rowPeriods
  contours := D.rowContours
  marks j := ⟨D.rowSlotEquiv.symm (D.expandedPeak hn j), rfl, by
    rw [D.rowSlotEquiv_phase]
    rw [D.rowSlotEquiv.apply_symm_apply]
    exact D.expandedPeak_phase hn j⟩

theorem retainedCornerPacket_powers (hn : ∀ j, 0 < n j) :
    (D.retainedCornerPacket hn).powers = n := by
  apply (D.retainedCornerPacket hn).data.powers_eq_of_chart D.rowWordChart
  intro x
  rw [D.rowWordChart_slots]
  exact D.transport.traceExpansionSlots_label D.history.contractsDeletedSides
    (D.rowSlotEquiv x)

theorem retainedCornerPacket_chart_heq (hn : ∀ j, 0 < n j) :
    HEq (D.retainedCornerPacket hn).chart D.rowWordChart := by
  apply (D.retainedCornerPacket hn).data.traceWordChart_heq_of_chart
    (SignedPairing.boundaryExpand_letter D.ribbonLevelData.corePairing
      (fun a => D.ribbonLevelData.residualLength a (D.rowPeriods a))
      D.ribbonLevelData.incomingPhase D.ribbonLevelData.coreColor D.rowContours
      (D.ribbonLevelData.terminal_letter D.rowPeriods)) D.rowWordChart
  · intro x
    rw [D.rowWordChart_slots]
    exact D.transport.traceExpansionSlots_label D.history.contractsDeletedSides
      (D.rowSlotEquiv x)
  · intro j
    change (D.rowWordChart.slots (D.rowSlotEquiv.symm (D.expandedPeak hn j))).2.val = K
    rw [D.rowWordChart_slots]
    exact D.rowSlots_first_peak_val hn j

/-- The inverse is literal: it recovers powers and every original Wick partner. -/
theorem retainedCornerPacket_decode_eq_original (hn : ∀ j, 0 < n j) :
    (⟨(D.retainedCornerPacket hn).powers, (D.retainedCornerPacket hn).matching⟩ :
      Σ m : Fin s → ℕ, Probability.PerfectMatching (MixedTraceSlots K m)) = ⟨n, M⟩ := by
  let Q := D.ribbonLevelData.expandedPairing D.rowPeriods D.rowContours
  let p := SignedPairing.boundaryExpandNext
    (fun a => D.ribbonLevelData.residualLength a (D.rowPeriods a)) D.core.orientation.boundaryStep
  let color := SignedPairing.boundaryExpandColor
    (fun a => D.ribbonLevelData.residualLength a (D.rowPeriods a))
    D.ribbonLevelData.incomingPhase D.ribbonLevelData.coreColor
  have hc :
      (⟨(D.retainedCornerPacket hn).powers, (D.retainedCornerPacket hn).chart⟩ :
        Σ m : Fin s → ℕ, TraceWordChart Q p K color m) = ⟨n, D.rowWordChart⟩ :=
    Sigma.ext (D.retainedCornerPacket_powers hn) (D.retainedCornerPacket_chart_heq hn)
  have hm := congrArg
    (fun x : Σ m : Fin s → ℕ, TraceWordChart Q p K color m =>
      (⟨x.1, x.2.matching⟩ :
        Σ m : Fin s → ℕ, Probability.PerfectMatching (MixedTraceSlots K m))) hc
  change (⟨(D.retainedCornerPacket hn).powers, (D.retainedCornerPacket hn).matching⟩ :
      Σ m : Fin s → ℕ, Probability.PerfectMatching (MixedTraceSlots K m)) =
    ⟨n, D.rowWordChart.matching⟩ at hm
  rw [D.rowWordChart_matching] at hm
  exact hm

end
end GinibreProducts.Ribbon.TraceCorePruning
