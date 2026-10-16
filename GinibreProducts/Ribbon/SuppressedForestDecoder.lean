import GinibreProducts.Ribbon.RibbonColoredContours
import GinibreProducts.Ribbon.OwnedBoundaryDecoding
import GinibreProducts.Ribbon.SuppressionHighCarrier
import GinibreProducts.Ribbon.FlagIsoIncidence
import GinibreProducts.Limits.ActualMapSideIncidence

/-!
# Forest decoding above a concrete suppressed marked core

The actual suppression maps determine every side owner and face label.
Unit vertex levels then determine the contour phases, terminal letters and
seams. The decoder retains the chosen original peak occurrence on each
marked reduced side.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SuppressedForestDecoder
noncomputable section

open TraceExpansion Series.TreeContour ActualMapClass
open Limits.ActualModerateGraphSum

attribute [local instance] Classical.propDecidable

local instance decoderStartFintype (F : FiniteOrientedRibbon) :
    Fintype F.orientation.StartFlag := Fintype.ofFinite _

/-- This is a concrete geometric witness, subsequently constructed from
the explicit subdivision. It contains no boundary word or contour data. -/
structure Frame {E s V : ℕ} (q : Classes E s V) (F : FiniteOrientedRibbon) where
  terminal : FiniteOrientedRibbon
  transport : RibbonSuppressionTransport F terminal
  history : transport.IsDegreeTwoSuppression
  iso : FlagIso terminal.map (presentation q).flagMap
  endpoint : ∀ f, (markedPresentationOrientation q).endpoint (iso.equiv f) =
    terminal.orientation.endpoint f
  connected : F.graph.Connected

namespace Frame

variable {E s V : ℕ} {q : Classes E s V} {F : FiniteOrientedRibbon}
    (A : Frame q F)

def faceLabels : F.map.Face ≃ Fin s :=
  A.transport.faces.trans (A.iso.faceEquiv.trans (markedSideData q).faceLabels)

def sideSlots (a : F.map.Side) : Estimates.FaceSide (markedSideData q).d :=
  (markedSideData q).sideSlots (A.iso.sideEquiv (A.transport.sides a))

def owner (a : F.orientation.StartFlag) : Estimates.FaceSide (markedSideData q).d :=
  A.sideSlots (Quotient.mk F.map.sideSetoid a.val)

def marked (_A : Frame q F) (j : Fin s) :
    Estimates.FaceSide (markedSideData q).d := ⟨j, none⟩

def label (a : F.orientation.StartFlag) : Fin s :=
  A.faceLabels (Quotient.mk F.map.faceSetoid a.val)

theorem label_next (a : F.orientation.StartFlag) :
    A.label (F.orientation.boundaryStep a) = A.label a :=
  congrArg A.faceLabels (Quotient.sound (F.orientation.boundaryStep_same_face a)).symm

theorem label_cycle (a b : F.orientation.StartFlag) (h : A.label a = A.label b) :
    F.orientation.boundaryStep.SameCycle a b :=
  (F.orientation.face_iff_boundaryStep_sameCycle a b).mp
    (Quotient.exact (A.faceLabels.injective h))

theorem sideSlots_face (a : F.map.Side) :
    (A.sideSlots a).1 = A.faceLabels (F.map.sideFace a) := by
  change ((markedSideData q).sideSlots
    (A.iso.sideEquiv (A.transport.sides a))).1 =
      (markedSideData q).faceLabels (A.iso.faceEquiv (A.transport.faces (F.map.sideFace a)))
  rw [(markedSideData q).sideSlots_face, ← A.iso.sideFace_compat,
    A.transport.side_face]

theorem owner_face (a : F.orientation.StartFlag) : (A.owner a).1 = A.label a :=
  A.sideSlots_face (Quotient.mk F.map.sideSetoid a.val)

private theorem degreeHistory_defect {G H : FiniteOrientedRibbon}
    {t : RibbonSuppressionTransport G H} (ht : t.IsDegreeTwoSuppression) :
    H.graph.defect = G.graph.defect := by
  induction ht with
  | refl G => rfl
  | suppress G D E hcenter tail _ ih => exact ih.trans (D.map_defect E hcenter)

include A in
theorem defect_eq : F.graph.defect = (presentation q).flagMap.toMultigraph.defect :=
  (degreeHistory_defect A.history).symm.trans A.iso.incidenceEquiv.defect_eq

variable {K : ℕ} [NeZero K] (D : RibbonColoredContours.LevelData F K)

/-- All geometric and phase inputs of the literal decoder are derived. -/
def decoder (m : F.orientation.StartFlag → ℕ) :
    SignedPairing.OwnedBoundaryDecoder D.corePairing F.orientation.boundaryStep
      (fun a => D.residualLength a (m a)) D.incomingPhase D.coreColor
      A.owner A.marked where
  label := A.label
  label_next := A.label_next
  label_cycle := A.label_cycle
  ownerFace := fun a => a.1
  owner_face := A.owner_face
  marked_face := fun _ => rfl
  seam := D.phase_seam m
  terminal := D.terminal_letter m
  core_compatible := D.coreColor_partner
  core_connected := D.corePresentation.incidenceEquiv.connected_map A.connected

end Frame

variable {E s V K : ℕ} [NeZero K] {q : Classes E s V}
    {F : FiniteOrientedRibbon}

/-- The only choices are actual local contour matchings and their literal
marked peak occurrences. The face powers are recovered by the decoder. -/
structure Packet (A : Frame q F) (D : RibbonColoredContours.LevelData F K) where
  periods : F.orientation.StartFlag → ℕ
  contours : D.IndependentContours periods
  marks : SignedPairing.OwnedBoundaryMarkChoices
    (fun a => D.residualLength a (periods a)) D.incomingPhase A.owner A.marked

namespace Packet

variable {A : Frame q F} {D : RibbonColoredContours.LevelData F K} (P : Packet A D)

def data := (A.decoder D P.periods).data P.marks

def powers : Fin s → ℕ := P.data.powers

theorem powers_pos (j : Fin s) : 0 < P.powers j := P.data.powers_pos j

def chart := (A.decoder D P.periods).chart P.contours P.marks

def matching : Probability.PerfectMatching (MixedTraceSlots K P.powers) :=
  (A.decoder D P.periods).matching P.contours P.marks

theorem matching_compatible : WickQuotient.traceColorCompatible K P.powers P.matching :=
  (A.decoder D P.periods).matching_compatible P.contours P.marks

theorem matching_connected : (traceGraph K P.powers P.matching).Connected :=
  (A.decoder D P.periods).matching_connected P.contours P.marks

theorem matching_defect : (traceGraph K P.powers P.matching).defect =
    (presentation q).flagMap.toMultigraph.defect := by
  exact ((A.decoder D P.periods).matching_defect P.contours P.marks).trans
    (D.corePresentation.incidenceEquiv.defect_eq.symm.trans A.defect_eq)

theorem chart_mark (j : Fin s) : P.chart.slots (P.marks j).val = P.data.markSlot j :=
  (A.decoder D P.periods).chart_mark P.contours P.marks j

theorem chosen_mark_index (j : Fin s) : (P.chart.slots (P.marks j).val).2.val = K := by
  rw [P.chart_mark]
  rfl

theorem chosen_mark_face (j : Fin s) : (P.chart.slots (P.marks j).val).1 = j := by
  rw [P.chart_mark]
  rfl

theorem chart_start (j : Fin s) :
    P.chart.slots
      (((SignedPairing.boundaryExpandNext
        (fun a => D.residualLength a (P.periods a)) F.orientation.boundaryStep).symm^[K])
          (P.marks j).val) = P.data.zeroSlot j :=
  (A.decoder D P.periods).chart_start P.contours P.marks j

def decode : Σ n : Fin s → ℕ,
    {M : Probability.PerfectMatching (MixedTraceSlots K n) //
      (∀ j, 0 < n j) ∧ WickQuotient.traceColorCompatible K n M ∧
        (traceGraph K n M).Connected ∧
          (traceGraph K n M).defect = (presentation q).flagMap.toMultigraph.defect} :=
  ⟨P.powers, P.matching, P.powers_pos, P.matching_compatible,
    P.matching_connected, P.matching_defect⟩

end Packet

abbrev PacketAt (A : Frame q F) (D : RibbonColoredContours.LevelData F K)
    (n : Fin s → ℕ) := {P : Packet A D // P.powers = n}

end
end GinibreProducts.Ribbon.SuppressedForestDecoder
