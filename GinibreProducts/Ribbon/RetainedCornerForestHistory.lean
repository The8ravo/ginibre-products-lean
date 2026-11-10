import GinibreProducts.Ribbon.RetainedCornerForestDecoder
import GinibreProducts.Ribbon.PruningCornerArrival
import GinibreProducts.Ribbon.SuppressionSideNaturality
import GinibreProducts.Ribbon.BoundaryExpansionPruning
import GinibreProducts.Ribbon.BoundaryExpansionReturn
import GinibreProducts.Ribbon.TraceWordReconstruction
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

namespace GinibreProducts.Ribbon.RetainedCornerForestDecoder
noncomputable section

open SignedPairing TraceExpansion Series.TreeContour ActualMapClass

local instance historyStartFintype (F : FiniteOrientedRibbon) :
    Fintype F.orientation.StartFlag := Fintype.ofFinite _

namespace Packet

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

/-- A pruning of the decoded trace with its exact surviving packet slots. -/
structure TraceHistory (P : Packet A D) where
  terminal : FiniteOrientedRibbon
  transport : RibbonPruningTransport P.ribbon terminal
  history : transport.IsLeafPruning
  iso : FlagIso terminal.map F.map
  endpoint : ∀ f, F.orientation.endpoint (iso.equiv f) = terminal.orientation.endpoint f
  inclusion : ∀ f, transport.inclusion f = P.expansionIso.equiv (P.retainedFlag (iso.equiv f))

def traceHistory : TraceHistory P := by
  apply Classical.choice
  obtain ⟨C, t, ht, e, he, hi⟩ := boundaryExpand_exists_leafPruning
    D.corePairing F.orientation.boundaryStep
    (fun a => D.residualLength a (P.periods a))
    (fun a => partialContourPairing (P.contours a))
    (fun a => (P.contours a).val.noncrossing)
    (fun a => partialContourPairing_opposite (P.contours a))
  obtain ⟨H, u, hu, d, hd, hinc⟩ := ht.transfer P.ribbon P.expansionIso.symm (by
    intro f
    have h := P.expansionIso_endpoint (P.expansionIso.equiv.symm f)
    rw [P.expansionIso.equiv.apply_symm_apply] at h
    exact h.symm)
  let g := d.trans (e.trans P.corePresentation.symm)
  refine ⟨⟨H, u, hu, g, ?_, ?_⟩⟩
  · intro f
    have h := P.corePresentation_endpoint (g.equiv f)
    change (P.corePresentation.equiv
      (P.corePresentation.equiv.symm (e.equiv (d.equiv f)))).2 = _ at h
    rw [Equiv.apply_symm_apply] at h
    exact h.symm.trans ((he _).trans (hd _))
  · intro f
    apply P.expansionIso.equiv.symm.injective
    rw [P.expansionIso.equiv.symm_apply_apply]
    refine (hinc f).trans ((hi (d.equiv f)).trans ?_)
    have hcore : P.corePresentation.equiv (g.equiv f) = e.equiv (d.equiv f) :=
      P.corePresentation.equiv.apply_symm_apply _
    let lastFlag (x : F.orientation.StartFlag × Bool) : P.expandedRibbon.Flag :=
      (⟨x.1, Fin.last (D.residualLength x.1 (P.periods x.1))⟩, x.2)
    exact congrArg lastFlag hcore.symm

def coreIso : FlagIso P.traceHistory.terminal.map F.map :=
  P.traceHistory.iso

theorem coreIso_endpoint (f : P.traceHistory.terminal.Flag) :
    F.orientation.endpoint (P.coreIso.equiv f) =
      P.traceHistory.terminal.orientation.endpoint f :=
  P.traceHistory.endpoint f

theorem traceHistory_inclusion (f : P.traceHistory.terminal.Flag) :
    P.traceHistory.transport.inclusion f =
      P.expansionIso.equiv (P.retainedFlag (P.coreIso.equiv f)) :=
  P.traceHistory.inclusion f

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

/-- The marked slot reaches the last slot of its block before any other
surviving occurrence. Transport this arrival through the literal trace chart. -/
theorem traceHistory_marked_corner (j : Fin s) :
    P.coreIso.cornerEquiv (P.traceHistory.transport.corners
      (Quotient.mk P.ribbon.map.cornerSetoid
        (tracePeakMark K P.powers j (NeZero.pos K) (P.powers_pos j)))) =
      Quotient.mk F.map.cornerSetoid (A.mark j).val := by
  let ℓ := fun a => D.residualLength a (P.periods a)
  let p := F.orientation.boundaryStep
  let R := boundaryExpandPartialPairing D.corePairing ℓ D.incomingPhase (fun a => P.contours a)
  let e := P.expansionIso.orientedStartEquiv P.expandedRibbon.orientation
    P.ribbon.orientation P.expansionIso_endpoint
  let c : BoundarySlots ℓ ≃ P.ribbon.orientation.StartFlag :=
    (R.startFlagEquiv (boundaryExpandNext ℓ p)).trans e
  let d := P.coreIso.orientedStartEquiv P.traceHistory.terminal.orientation
    F.orientation P.coreIso_endpoint
  have hstep (x : BoundarySlots ℓ) :
      c (boundaryExpandNext ℓ p x) = P.ribbon.orientation.boundaryStep (c x) :=
    (congrArg e (R.boundaryStep_startFlag (boundaryExpandNext ℓ p) x).symm).trans
      (P.expansionIso.orientedStartEquiv_boundaryStep _ _ P.expansionIso_endpoint _)
  have hlast (a : F.orientation.StartFlag) :
      P.traceHistory.transport.startFlagEmbedding (d.symm a) =
        c (boundaryLastEmbedding ℓ a) := by
    apply Subtype.ext
    rw [RibbonPruningTransport.startFlagEmbedding_val, P.traceHistory_inclusion]
    have he : P.coreIso.equiv (d.symm a).val = a.val :=
      congrArg Subtype.val (d.apply_symm_apply a)
    rw [he]
    change P.expansionIso.equiv (P.retainedFlag a.val) =
      P.expansionIso.equiv (⟨a, Fin.last (ℓ a)⟩, false)
    apply congrArg P.expansionIso.equiv
    have hcore : P.corePresentation.equiv a.val = (a, false) := by
      apply P.corePresentation.equiv.symm.injective
      rw [P.corePresentation.equiv.symm_apply_apply]
      exact (F.orientation.literalStartPairingFlagIso_symm_start D.rawColoring a).symm
    unfold retainedFlag
    rw [hcore]
  have hrange : Set.range P.traceHistory.transport.startFlagEmbedding =
      c '' boundaryRetainedSet ℓ := by
    rw [← d.symm.surjective.range_comp P.traceHistory.transport.startFlagEmbedding]
    change Set.range (fun a => P.traceHistory.transport.startFlagEmbedding (d.symm a)) = _
    simp only [hlast]
    exact Set.range_comp' _ _
  have hset (x : BoundarySlots ℓ) :
      x ∈ boundaryRetainedSet ℓ ↔ c x ∈ Set.range P.traceHistory.transport.startFlagEmbedding := by
    rw [hrange]
    exact (c.injective.mem_set_image).symm
  let x := (P.marks j).val
  have ha := (boundaryExpand_arrival ℓ p x.1 x.2).map_conjugate c hstep hset
  rw [← hlast x.1] at ha
  have hcorner :=
    (P.traceHistory.transport.corners_eq_of_arrival P.traceHistory.history.contractsDeletedSides
      ha).trans (P.traceHistory.transport.corner_inclusion (d.symm x.1).val)
  have hpeak : (Quotient.mk P.ribbon.map.cornerSetoid (c x).val : P.ribbon.map.Corner) =
      Quotient.mk P.ribbon.map.cornerSetoid
        (tracePeakMark K P.powers j (NeZero.pos K) (P.powers_pos j)) := by
    change Quotient.mk P.ribbon.map.cornerSetoid (P.chart.slots (P.marks j).val, false) = _
    rw [P.chosen_mark_slot]
    exact tracePeakCornerAtBlock_zero_eq_tracePeakMark
      K P.powers P.matching j (NeZero.pos K) (P.powers_pos j)
  rw [← hpeak, hcorner, FlagIso.cornerEquiv_mk]
  change Quotient.mk F.map.cornerSetoid (d (d.symm x.1)).val = _
  rw [d.apply_symm_apply, show x.1 = A.mark j from P.mark_corner j]

end Packet
end
end GinibreProducts.Ribbon.RetainedCornerForestDecoder
