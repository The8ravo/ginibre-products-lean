import GinibreProducts.Ribbon.OwnedBoundaryDecoding
import GinibreProducts.Ribbon.TraceCornerRowChart
import GinibreProducts.Ribbon.TraceRetainedMarkedCore

/-!
# Independent forest restoration at prescribed retained corners

Each indexed mark belongs to one specified corner of an arbitrary oriented
ribbon. Its allowed positions are restricted to that corner's contour,
including the eligible terminal occurrence.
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

open TraceExpansion

variable {s K : ℕ} [NeZero K] {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)} (D : TraceCorePruning K n M)

/-- The extracted original peak belongs to the marked core corner. -/
theorem expandedPeak_coreMark (hn : ∀ j, 0 < n j) (j : Fin s) :
    (D.expandedPeak hn j).1.val = D.corePeakMark (NeZero.pos K) hn j := by
  have h := D.transport.expansionStartEquiv_ownedStart D.history.contractsDeletedSides
    (D.expandedPeak hn j)
  rw [D.expandedPeak_original hn j] at h
  change D.core.orientation.cornerStartEquiv
    (D.transport.corners (Quotient.mk (traceFlagMap K n M).cornerSetoid
      (D.firstPeakStart hn j).val)) = (D.expandedPeak hn j).1 at h
  have hfirst : Quotient.mk (traceFlagMap K n M).cornerSetoid (D.firstPeakStart hn j).val =
      D.firstPeakCorner hn j :=
    (traceFiniteOrientedRibbon K n M).orientation.cornerStartEquiv.symm_apply_apply _
  have hpeak : D.firstPeakCorner hn j = Quotient.mk (traceFlagMap K n M).cornerSetoid
      (tracePeakMark K n j (NeZero.pos K) (hn j)) :=
    traceLevelKCornerEquiv_zero_eq_tracePeakMark K n M D.compatible j (NeZero.pos K) (hn j)
  rw [hfirst, hpeak] at h
  exact congrArg Subtype.val h.symm

end
end GinibreProducts.Ribbon.TraceCorePruning
