import GinibreProducts.Ribbon.RetainedCornerForestDecoder
import GinibreProducts.Ribbon.PruningCornerNaturality
import GinibreProducts.Ribbon.BoundaryExpansionPruning
import GinibreProducts.Ribbon.BoundaryPruningAssignedSide
import GinibreProducts.Ribbon.LiteralTraceWordChart
import GinibreProducts.Ribbon.SuppressionIntervalChart
import GinibreProducts.Ribbon.TracePeakOccurrenceCore

/-!
# The actual leaf history of a suppressed forest packet

The independent finite contours construct a strict leaf history. The
literal chart transfers that same history to the decoded original trace.
Its terminal isomorphism retains endpoint roles and the exact inclusion
of every surviving last-slot flag. The two raw representatives of each
chosen upper-turn corner are kept separate.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.RetainedCornerForestDecoder
noncomputable section

open SignedPairing TraceExpansion Series.TreeContour ActualMapClass

local instance historyStartFintype (F : FiniteOrientedRibbon) :
    Fintype F.orientation.StartFlag := Fintype.ofFinite _

namespace Packet

private theorem cornerEquiv_trans {α β γ : Type*}
    {M : FlagMap α} {N : FlagMap β} {Q : FlagMap γ}
    (e : FlagIso M N) (d : FlagIso N Q) (c : M.Corner) :
    (e.trans d).cornerEquiv c = d.cornerEquiv (e.cornerEquiv c) := by
  induction c using Quotient.inductionOn with
  | h f => rfl

variable {s K : ℕ} [NeZero K]
    {F : FiniteOrientedRibbon} {A : Frame F s}
    {D : RibbonColoredContours.LevelData F K} (P : Packet A D)

/-- The decoded matching with its literal prescribed trace orientation. -/
def ribbon : FiniteOrientedRibbon :=
  traceFiniteOrientedRibbon K P.powers P.matching

/-- The actual independent contour pairing in its original block order. -/
def expandedRibbon : FiniteOrientedRibbon :=
  boundaryRibbon (fun a => D.residualLength a (P.periods a))
    (boundaryExpandPartialPairing D.corePairing
      (fun a => D.residualLength a (P.periods a)) D.incomingPhase (fun a => P.contours a))
    F.orientation.boundaryStep

def expansionIso : FlagIso P.expandedRibbon.map P.ribbon.map :=
  P.chart.literalFlagIso

theorem expansionIso_endpoint (f : P.expandedRibbon.Flag) :
    P.ribbon.orientation.endpoint (P.expansionIso.equiv f) =
      P.expandedRibbon.orientation.endpoint f := rfl

/-- The signed core presentation retains its literal flag coordinates. -/
def corePresentation (_P : Packet A D) :
    FlagIso F.map (D.corePairing.flagMap F.orientation.boundaryStep) :=
  F.orientation.literalStartPairingFlagIso D.rawColoring

theorem corePresentation_endpoint (f : F.Flag) :
    (P.corePresentation.equiv f).2 = F.orientation.endpoint f := rfl

/-- The retained occurrence of an actual core flag is the last position
of its block, with the endpoint role of the same core presentation. -/
def retainedFlag (f : F.Flag) : P.expandedRibbon.Flag :=
  (⟨(P.corePresentation.equiv f).1,
    Fin.last (D.residualLength (P.corePresentation.equiv f).1
      (P.periods (P.corePresentation.equiv f).1))⟩,
    (P.corePresentation.equiv f).2)

theorem retainedFlag_endpoint (f : F.Flag) :
    P.expandedRibbon.orientation.endpoint (P.retainedFlag f) =
      F.orientation.endpoint f :=
  P.corePresentation_endpoint f

/-- One retained actual boundary-pruning datum, including the individual
terminal transpose signs. Every subsequent trace-history field uses it. -/
def boundaryDatum : BoundaryPruningDatum D.corePairing F.orientation.boundaryStep
    (fun a => D.residualLength a (P.periods a))
    (boundaryExpandPartialPairing D.corePairing
      (fun a => D.residualLength a (P.periods a)) D.incomingPhase (fun a => P.contours a)) := by
  apply Classical.choice
  obtain ⟨C, t, ht, e, he, hi⟩ := boundaryExpand_exists_leafPruning
    D.corePairing F.orientation.boundaryStep
    (fun a => D.residualLength a (P.periods a))
    (fun a => partialContourPairing (P.contours a))
    (fun a => (P.contours a).val.noncrossing)
    (fun a => partialContourPairing_opposite (P.contours a))
  exact ⟨{
    terminal := C
    transport := t
    history := ht
    iso := e
    endpoint := he
    inclusion := hi
    transpose_last := fun a => boundaryExpand_transpose_last D.corePairing
      (fun a => D.residualLength a (P.periods a))
      (fun a => partialContourPairing (P.contours a)) a }⟩

/-- The same expanded terminal in the actual unexpanded core chart. -/
def boundaryCoreIso : FlagIso P.boundaryDatum.terminal.map F.map :=
  P.boundaryDatum.iso.trans P.corePresentation.symm

theorem boundaryCoreIso_endpoint (f : P.boundaryDatum.terminal.Flag) :
    F.orientation.endpoint (P.boundaryCoreIso.equiv f) =
      P.boundaryDatum.terminal.orientation.endpoint f := by
  have h := P.corePresentation_endpoint (P.boundaryCoreIso.equiv f)
  change (P.corePresentation.equiv
    (P.corePresentation.equiv.symm (P.boundaryDatum.iso.equiv f))).2 = _ at h
  rw [P.corePresentation.equiv.apply_symm_apply] at h
  exact h.symm.trans (P.boundaryDatum.endpoint f)

/-- The chosen transfer preserves the entire original inclusion square. -/
structure TraceHistory (P : Packet A D) where
  terminal : FiniteOrientedRibbon
  transport : RibbonPruningTransport P.ribbon terminal
  history : transport.IsLeafPruning
  toBoundary : FlagIso terminal.map P.boundaryDatum.terminal.map
  endpoint : ∀ f, P.boundaryDatum.terminal.orientation.endpoint (toBoundary.equiv f) =
    terminal.orientation.endpoint f
  inclusion : ∀ f, P.expansionIso.equiv.symm (transport.inclusion f) =
    P.boundaryDatum.transport.inclusion (toBoundary.equiv f)

def traceHistory : TraceHistory P := by
  apply Classical.choice
  obtain ⟨H, u, hu, d, hd, hinc⟩ :=
    P.boundaryDatum.history.transfer P.ribbon P.expansionIso.symm (by
      intro f
      have h := P.expansionIso_endpoint (P.expansionIso.equiv.symm f)
      rw [P.expansionIso.equiv.apply_symm_apply] at h
      exact h.symm)
  exact ⟨{
    terminal := H
    transport := u
    history := hu
    toBoundary := d
    endpoint := hd
    inclusion := hinc }⟩

def coreIso : FlagIso P.traceHistory.terminal.map F.map :=
  P.traceHistory.toBoundary.trans P.boundaryCoreIso

theorem coreIso_endpoint (f : P.traceHistory.terminal.Flag) :
    F.orientation.endpoint (P.coreIso.equiv f) =
      P.traceHistory.terminal.orientation.endpoint f :=
  (P.boundaryCoreIso_endpoint (P.traceHistory.toBoundary.equiv f)).trans
    (P.traceHistory.endpoint f)

theorem traceHistory_boundary_square (f : P.traceHistory.terminal.Flag) :
    P.expansionIso.equiv.symm (P.traceHistory.transport.inclusion f) =
      P.boundaryDatum.transport.inclusion (P.traceHistory.toBoundary.equiv f) :=
  P.traceHistory.inclusion f

theorem traceHistory_inclusion (f : P.traceHistory.terminal.Flag) :
    P.traceHistory.transport.inclusion f =
      P.expansionIso.equiv (P.retainedFlag (P.coreIso.equiv f)) := by
  apply P.expansionIso.equiv.symm.injective
  rw [P.expansionIso.equiv.symm_apply_apply]
  have hlast :
      ((⟨(P.boundaryDatum.iso.equiv (P.traceHistory.toBoundary.equiv f)).1,
        Fin.last (D.residualLength
          (P.boundaryDatum.iso.equiv (P.traceHistory.toBoundary.equiv f)).1
          (P.periods (P.boundaryDatum.iso.equiv (P.traceHistory.toBoundary.equiv f)).1))⟩ :
            BoundarySlots (fun a => D.residualLength a (P.periods a))),
        (P.boundaryDatum.iso.equiv (P.traceHistory.toBoundary.equiv f)).2) =
      P.retainedFlag (P.coreIso.equiv f) := by
    unfold retainedFlag
    change _ =
      ((⟨(P.corePresentation.equiv (P.corePresentation.equiv.symm
        (P.boundaryDatum.iso.equiv (P.traceHistory.toBoundary.equiv f)))).1,
        Fin.last (D.residualLength
          (P.corePresentation.equiv (P.corePresentation.equiv.symm
            (P.boundaryDatum.iso.equiv (P.traceHistory.toBoundary.equiv f)))).1
          (P.periods (P.corePresentation.equiv (P.corePresentation.equiv.symm
            (P.boundaryDatum.iso.equiv (P.traceHistory.toBoundary.equiv f)))).1))⟩ :
              BoundarySlots (fun a => D.residualLength a (P.periods a))),
        (P.corePresentation.equiv (P.corePresentation.equiv.symm
          (P.boundaryDatum.iso.equiv (P.traceHistory.toBoundary.equiv f)))).2)
    rw [P.corePresentation.equiv.apply_symm_apply]
  exact (P.traceHistory_boundary_square f).trans
    ((P.boundaryDatum.inclusion (P.traceHistory.toBoundary.equiv f)).trans hlast)

theorem traceHistory_minDegree (hmin : ∀ v, 2 ≤ F.graph.degree v)
    (v : P.traceHistory.terminal.graph.Vertex) :
    2 ≤ P.traceHistory.terminal.graph.degree v := by
  change 2 ≤ P.traceHistory.terminal.map.toMultigraph.degree v
  rw [P.coreIso.incidenceEquiv.degree_eq]
  exact hmin (P.coreIso.incidenceEquiv.vertices v)

/-- Actual local flag deletions, transported through the literal chart,
end at the supplied core with the exact original surviving flag inclusion. -/
theorem exists_leafPruning :
    ∃ H : FiniteOrientedRibbon, ∃ t : RibbonPruningTransport P.ribbon H,
      t.IsLeafPruning ∧ ∃ e : FlagIso H.map F.map,
        (∀ f, F.orientation.endpoint (e.equiv f) = H.orientation.endpoint f) ∧
        ∀ f, t.inclusion f = P.expansionIso.equiv (P.retainedFlag (e.equiv f)) :=
  ⟨P.traceHistory.terminal, P.traceHistory.transport, P.traceHistory.history,
    P.coreIso, P.coreIso_endpoint, P.traceHistory_inclusion⟩

/-- Minimum degree is transported through the same terminal flag chart;
it is not required to construct the leaf history. -/
theorem exists_leafPruning_minDegree (hmin : ∀ v, 2 ≤ F.graph.degree v) :
    ∃ H : FiniteOrientedRibbon, ∃ t : RibbonPruningTransport P.ribbon H,
      t.IsLeafPruning ∧ ∃ e : FlagIso H.map F.map,
        (∀ f, F.orientation.endpoint (e.equiv f) = H.orientation.endpoint f) ∧
        (∀ f, t.inclusion f = P.expansionIso.equiv (P.retainedFlag (e.equiv f))) ∧
        ∀ v, 2 ≤ H.graph.degree v := by
  exact ⟨P.traceHistory.terminal, P.traceHistory.transport, P.traceHistory.history,
    P.coreIso, P.coreIso_endpoint, P.traceHistory_inclusion, P.traceHistory_minDegree hmin⟩

private theorem mixedTraceSlot_ext {r K : ℕ} {n : Fin r → ℕ}
    {x y : MixedTraceSlots K n}
    (hface : x.1 = y.1) (hval : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨j, i⟩
  rcases y with ⟨k, v⟩
  change j = k at hface
  subst k
  exact congrArg (fun w => (toLex ⟨j, w⟩ : MixedTraceSlots K n)) (Fin.ext hval)

/-- The decoder chooses the first original upper-turn occurrence in each
labelled face, including its full natural position. -/
theorem chosen_mark_slot (j : Fin s) :
    P.chart.slots (P.marks j).val =
      tracePeakSideAtBlock K P.powers j (NeZero.pos K) ⟨0, P.powers_pos j⟩ := by
  apply mixedTraceSlot_ext
  · exact (P.chosen_mark_face j).trans
      (tracePeakSideAtBlock_face K P.powers j (NeZero.pos K) ⟨0, P.powers_pos j⟩).symm
  · calc
      _ = K := P.chosen_mark_index j
      _ = _ := by
        simpa only [Nat.mul_zero, Nat.zero_add] using
          (tracePeakSideAtBlock_val K P.powers j (NeZero.pos K)
            ⟨0, P.powers_pos j⟩).symm

/-- The following-side start representative of the chosen peak corner. -/
def chosenStartFlag (j : Fin s) : P.expandedRibbon.Flag :=
  ((P.marks j).val, false)

theorem chosenStartFlag_image (j : Fin s) :
    P.expansionIso.equiv (P.chosenStartFlag j) =
      (tracePeakSideAtBlock K P.powers j (NeZero.pos K) ⟨0, P.powers_pos j⟩, false) := by
  change (P.chart.slots (P.marks j).val, false) = _
  exact congrArg (fun x => (x, false)) (P.chosen_mark_slot j)

/-- The preceding end representative is the manuscript's raw peak mark. -/
def chosenPeakFlag (j : Fin s) : P.expandedRibbon.Flag :=
  P.expandedRibbon.map.r1 (P.chosenStartFlag j)

theorem chosenPeakFlag_same_corner (j : Fin s) :
    (Quotient.mk P.expandedRibbon.map.cornerSetoid (P.chosenPeakFlag j) :
      P.expandedRibbon.map.Corner) =
        Quotient.mk P.expandedRibbon.map.cornerSetoid (P.chosenStartFlag j) := by
  apply Quotient.sound
  exact Or.inr (P.expandedRibbon.map.involutive1 (P.chosenStartFlag j))

/-- The literal chart also preserves the other raw representative of the
same chosen corner. These raw flags have different endpoint roles. -/
theorem chosenPeakFlag_image (j : Fin s) :
    P.expansionIso.equiv (P.chosenPeakFlag j) =
      tracePeakMark K P.powers j (NeZero.pos K) (P.powers_pos j) := by
  change P.expansionIso.equiv
    (P.expandedRibbon.map.r1 (P.chosenStartFlag j)) = _
  rw [P.expansionIso.map1, P.chosenStartFlag_image j]
  have hc := tracePeakCornerAtBlock_zero_eq_tracePeakMark
    K P.powers P.matching j (NeZero.pos K) (P.powers_pos j)
  have hr := Quotient.exact hc
  change
    (tracePeakSideAtBlock K P.powers j (NeZero.pos K) ⟨0, P.powers_pos j⟩, false) =
        tracePeakMark K P.powers j (NeZero.pos K) (P.powers_pos j) ∨
      (traceFlagMap K P.powers P.matching).r1
        (tracePeakSideAtBlock K P.powers j (NeZero.pos K) ⟨0, P.powers_pos j⟩, false) =
          tracePeakMark K P.powers j (NeZero.pos K) (P.powers_pos j) at hr
  rcases hr with h | h
  · have hb := congrArg Prod.snd h
    change false = true at hb
    cases hb
  · exact h

/-- The original corner of the owned mark is exactly the manuscript peak
corner, although their chosen raw representatives have opposite roles. -/
theorem chosen_peak_corner (j : Fin s) :
    P.expansionIso.cornerEquiv
      (Quotient.mk P.expandedRibbon.map.cornerSetoid (P.chosenStartFlag j)) =
        Quotient.mk P.ribbon.map.cornerSetoid
          (tracePeakMark K P.powers j (NeZero.pos K) (P.powers_pos j)) := by
  rw [← P.chosenPeakFlag_same_corner j, FlagIso.cornerEquiv_mk, P.chosenPeakFlag_image j]


/-- The actual contraction sends each restored contour to its prescribed corner. -/
theorem boundaryDatum_corner_slot
    (x : BoundarySlots (fun a => D.residualLength a (P.periods a))) :
    P.boundaryCoreIso.cornerEquiv (P.boundaryDatum.transport.corners
      (Quotient.mk P.expandedRibbon.map.cornerSetoid (x, false))) =
        Quotient.mk F.map.cornerSetoid x.1.val := by
  calc
    _ = P.corePresentation.symm.cornerEquiv
        (P.boundaryDatum.iso.cornerEquiv (P.boundaryDatum.transport.corners
          (Quotient.mk P.expandedRibbon.map.cornerSetoid (x, false)))) :=
      cornerEquiv_trans P.boundaryDatum.iso P.corePresentation.symm _
    _ = P.corePresentation.symm.cornerEquiv
        (Quotient.mk (D.corePairing.flagMap F.orientation.boundaryStep).cornerSetoid
          (x.1, false)) :=
      congrArg P.corePresentation.symm.cornerEquiv (P.boundaryDatum.corner_slot_iso x)
    _ = _ := by
      change Quotient.mk F.map.cornerSetoid
        (P.corePresentation.equiv.symm (x.1, false)) = _
      exact congrArg (Quotient.mk F.map.cornerSetoid)
        (F.orientation.literalStartPairingFlagIso_symm_start D.rawColoring x.1)

/-- The same constructed leaf pruning preserves every indexed marked corner. -/
theorem traceHistory_marked_corner (j : Fin s) :
    P.coreIso.cornerEquiv (P.traceHistory.transport.corners
      (Quotient.mk P.ribbon.map.cornerSetoid
        (tracePeakMark K P.powers j (NeZero.pos K) (P.powers_pos j)))) =
      Quotient.mk F.map.cornerSetoid (A.mark j).val := by
  have hO (f : P.ribbon.Flag) :
      P.expandedRibbon.orientation.endpoint (P.expansionIso.equiv.symm f) =
        P.ribbon.orientation.endpoint f := by
    have h := P.expansionIso_endpoint (P.expansionIso.equiv.symm f)
    rw [P.expansionIso.equiv.apply_symm_apply] at h
    exact h.symm
  have hn := P.traceHistory.history.corners_naturality P.boundaryDatum.history
    P.expansionIso.symm P.traceHistory.toBoundary hO P.traceHistory_boundary_square
    (Quotient.mk P.ribbon.map.cornerSetoid
      (tracePeakMark K P.powers j (NeZero.pos K) (P.powers_pos j)))
  have hpeak : P.expansionIso.symm.cornerEquiv
      (Quotient.mk P.ribbon.map.cornerSetoid
        (tracePeakMark K P.powers j (NeZero.pos K) (P.powers_pos j))) =
      Quotient.mk P.expandedRibbon.map.cornerSetoid (P.chosenStartFlag j) := by
    apply P.expansionIso.cornerEquiv.injective
    rw [← P.chosen_peak_corner j]
    exact P.expansionIso.cornerEquiv.apply_symm_apply _
  calc
    _ = P.boundaryCoreIso.cornerEquiv
        (P.traceHistory.toBoundary.cornerEquiv
          (P.traceHistory.transport.corners
            (Quotient.mk P.ribbon.map.cornerSetoid
              (tracePeakMark K P.powers j (NeZero.pos K) (P.powers_pos j))))) :=
      cornerEquiv_trans P.traceHistory.toBoundary P.boundaryCoreIso _
    _ = P.boundaryCoreIso.cornerEquiv
        (P.boundaryDatum.transport.corners
          (P.expansionIso.symm.cornerEquiv
            (Quotient.mk P.ribbon.map.cornerSetoid
              (tracePeakMark K P.powers j (NeZero.pos K) (P.powers_pos j))))) :=
      congrArg P.boundaryCoreIso.cornerEquiv hn
    _ = P.boundaryCoreIso.cornerEquiv
        (P.boundaryDatum.transport.corners
          (Quotient.mk P.expandedRibbon.map.cornerSetoid (P.chosenStartFlag j))) :=
      congrArg (fun c => P.boundaryCoreIso.cornerEquiv
        (P.boundaryDatum.transport.corners c)) hpeak
    _ = Quotient.mk F.map.cornerSetoid (P.marks j).val.1.val :=
      P.boundaryDatum_corner_slot (P.marks j).val
    _ = _ := congrArg (fun a : F.orientation.StartFlag =>
      Quotient.mk F.map.cornerSetoid a.val) (P.mark_corner j)

end Packet
end
end GinibreProducts.Ribbon.RetainedCornerForestDecoder
