import GinibreProducts.Ribbon.RetainedCornerForestDecoder
import GinibreProducts.Ribbon.PruningCornerNaturality
import GinibreProducts.Ribbon.BoundaryExpansionPruning
import GinibreProducts.Ribbon.BoundaryExpansionReturn
import GinibreProducts.Ribbon.LiteralTraceWordChart
import GinibreProducts.Ribbon.SuppressionIntervalChart
import GinibreProducts.Ribbon.TracePeakOccurrenceCore

/-!
# The actual leaf history of a suppressed forest packet

The independent finite contours construct a strict leaf history. The
literal chart transfers that same history to the decoded original trace.
Its terminal isomorphism retains endpoint roles and the exact inclusion
of every surviving last-slot flag and the chosen upper-turn corners.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SignedPairing
noncomputable section
attribute [local instance] Classical.propDecidable

open FirstReturn

variable {α : Type} [Fintype α]

structure BoundaryPruningDatum (P : SignedPairing α) (next : Equiv.Perm α)
    (ℓ : α → ℕ) (R : SignedPairing (BoundarySlots ℓ)) where
  terminal : FiniteOrientedRibbon
  transport : RibbonPruningTransport (boundaryRibbon ℓ R next) terminal
  history : transport.IsLeafPruning
  iso : FlagIso terminal.map (P.flagMap next)
  endpoint : ∀ f, (iso.equiv f).2 = terminal.orientation.endpoint f
  inclusion : ∀ f, transport.inclusion f =
    (⟨(iso.equiv f).1, Fin.last (ℓ (iso.equiv f).1)⟩, (iso.equiv f).2)

namespace BoundaryPruningDatum

variable {P : SignedPairing α} {next : Equiv.Perm α} {ℓ : α → ℕ}
    {R : SignedPairing (BoundarySlots ℓ)} (D : BoundaryPruningDatum P next ℓ R)

include D

def startIso : D.terminal.orientation.StartFlag ≃ α := by
  let e : D.terminal.orientation.StartFlag ≃ (P.faceOrientation next).StartFlag :=
    Equiv.subtypeEquiv D.iso.equiv (fun f => by
      change D.terminal.orientation.endpoint f = false ↔ (D.iso.equiv f).2 = false
      rw [D.endpoint])
  exact e.trans (P.startFlagEquiv next).symm

@[simp] theorem startIso_apply (f : D.terminal.orientation.StartFlag) :
    D.startIso f = (D.iso.equiv f.val).1 := rfl

theorem startIso_symm_flag (a : α) :
    D.iso.equiv (D.startIso.symm a).val = (a, false) := by
  apply Prod.ext
  · exact D.startIso.apply_symm_apply a
  · rw [D.endpoint]
    exact (D.startIso.symm a).property

theorem start_inclusion (a : α) :
    D.transport.startFlagEmbedding (D.startIso.symm a) =
      R.startFlagEquiv (boundaryExpandNext ℓ next) (boundaryLastEmbedding ℓ a) := by
  apply Subtype.ext
  rw [RibbonPruningTransport.startFlagEmbedding_val, D.inclusion, D.startIso_symm_flag]
  rfl

theorem range_start :
    Set.range D.transport.startFlagEmbedding =
      (R.startFlagEquiv (boundaryExpandNext ℓ next)) '' boundaryRetainedSet ℓ := by
  rw [← D.startIso.symm.surjective.range_comp D.transport.startFlagEmbedding]
  change Set.range (fun a => D.transport.startFlagEmbedding (D.startIso.symm a)) = _
  simp only [D.start_inclusion]
  exact Set.range_comp' _ _

/-- Literal corner contraction remembers the original block label. -/
theorem corner_slot (x : BoundarySlots ℓ) :
    D.transport.corners
        (Quotient.mk (boundaryRibbon ℓ R next).map.cornerSetoid (x, false)) =
      Quotient.mk D.terminal.map.cornerSetoid (D.startIso.symm x.1).val := by
  let e := (R.startFlagEquiv (boundaryExpandNext ℓ next)).toEmbedding
  have hstep (y : BoundarySlots ℓ) :
      NextHit (boundaryRibbon ℓ R next).orientation.boundaryStep (Set.range e)
        (e y) (e (boundaryExpandNext ℓ next y)) := by
    have hh : (boundaryRibbon ℓ R next).orientation.boundaryStep (e y) ∈ Set.range e :=
      ⟨boundaryExpandNext ℓ next y,
        (R.boundaryStep_startFlag (boundaryExpandNext ℓ next) y).symm⟩
    have h := NextHit.step (e y) hh
    have he : (boundaryRibbon ℓ R next).orientation.boundaryStep (e y) =
        e (boundaryExpandNext ℓ next y) :=
      R.boundaryStep_startFlag (boundaryExpandNext ℓ next) y
    exact he ▸ h
  have ha := (boundaryExpand_arrival ℓ next x.1 x.2).map_induced e hstep
  change Arrival (boundaryRibbon ℓ R next).orientation.boundaryStep
    ((R.startFlagEquiv (boundaryExpandNext ℓ next)) '' boundaryRetainedSet ℓ)
    (R.startFlagEquiv (boundaryExpandNext ℓ next) x)
    (R.startFlagEquiv (boundaryExpandNext ℓ next) (boundaryLastEmbedding ℓ x.1)) at ha
  let B := (boundaryRibbon ℓ R next).orientation
  have ha' : Arrival B.boundaryStep (Set.range D.transport.startFlagEmbedding)
      (R.startFlagEquiv (boundaryExpandNext ℓ next) x)
      (D.transport.startFlagEmbedding (D.startIso.symm x.1)) :=
    Eq.mpr (congrArg₂ (fun (A : Set B.StartFlag) (y : B.StartFlag) =>
      Arrival B.boundaryStep A (R.startFlagEquiv (boundaryExpandNext ℓ next) x) y)
        D.range_start (D.start_inclusion x.1)) ha
  exact (D.transport.corners_eq_of_arrival D.history.contractsDeletedSides ha').trans
    (D.transport.corner_inclusion (D.startIso.symm x.1).val)

end BoundaryPruningDatum
end
end GinibreProducts.Ribbon.SignedPairing

namespace GinibreProducts.Ribbon.SignedPairing.BoundaryPruningDatum

private theorem corner_slot_iso {α : Type} [Fintype α] {P : SignedPairing α}
    {next : Equiv.Perm α} {ℓ : α → ℕ} {R : SignedPairing (BoundarySlots ℓ)}
    (D : BoundaryPruningDatum P next ℓ R) (x : BoundarySlots ℓ) :
    D.iso.cornerEquiv (D.transport.corners
      (Quotient.mk (boundaryRibbon ℓ R next).map.cornerSetoid (x, false))) =
      Quotient.mk (P.flagMap next).cornerSetoid (x.1, false) := by
  rw [D.corner_slot, FlagIso.cornerEquiv_mk, D.startIso_symm_flag]

end GinibreProducts.Ribbon.SignedPairing.BoundaryPruningDatum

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
    inclusion := hi }⟩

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
  have hcore : P.corePresentation.equiv (P.coreIso.equiv f) =
      P.boundaryDatum.iso.equiv (P.traceHistory.toBoundary.equiv f) :=
    P.corePresentation.equiv.apply_symm_apply _
  let lastFlag (g : F.orientation.StartFlag × Bool) : P.expandedRibbon.Flag :=
    (⟨g.1, Fin.last (D.residualLength g.1 (P.periods g.1))⟩, g.2)
  exact (P.traceHistory_boundary_square f).trans
    ((P.boundaryDatum.inclusion (P.traceHistory.toBoundary.equiv f)).trans
      (congrArg lastFlag hcore.symm))

theorem traceHistory_minDegree (hmin : ∀ v, 2 ≤ F.graph.degree v)
    (v : P.traceHistory.terminal.graph.Vertex) :
    2 ≤ P.traceHistory.terminal.graph.degree v := by
  change 2 ≤ P.traceHistory.terminal.map.toMultigraph.degree v
  rw [P.coreIso.incidenceEquiv.degree_eq]
  exact hmin (P.coreIso.incidenceEquiv.vertices v)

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

/-- The chosen slot and the original peak mark represent the same corner. -/
theorem chosen_peak_corner (j : Fin s) :
    P.expansionIso.cornerEquiv
      (Quotient.mk P.expandedRibbon.map.cornerSetoid (P.chosenStartFlag j)) =
        Quotient.mk P.ribbon.map.cornerSetoid
          (tracePeakMark K P.powers j (NeZero.pos K) (P.powers_pos j)) := by
  rw [FlagIso.cornerEquiv_mk, P.chosenStartFlag_image]
  exact tracePeakCornerAtBlock_zero_eq_tracePeakMark
    K P.powers P.matching j (NeZero.pos K) (P.powers_pos j)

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
