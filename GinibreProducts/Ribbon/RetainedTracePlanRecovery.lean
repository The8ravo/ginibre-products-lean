import GinibreProducts.Ribbon.RetainedTracePacketAcceptance
import GinibreProducts.Ribbon.RetainedTraceSubdivision
import GinibreProducts.Ribbon.RetainedCornerForestHistory
import GinibreProducts.Ribbon.PositiveTracePlanRecovery

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

open TraceExpansion ColorChain SignedPairing

namespace RetainedCornerForestDecoder.Packet

variable {s K : ℕ} [NeZero K]
    {F : FiniteOrientedRibbon} {A : Frame F s}
    {D : RibbonColoredContours.LevelData F K} (P : Packet A D)

omit [NeZero K] in
private theorem coreColor_startLevel (a : F.orientation.StartFlag) :
    (D.coreColor a).val + (D.down a).toNat = (D.startLevel a).val := by
  rw [D.coreColor_min_vertexLevels]
  cases hd : D.down a with
  | false =>
    have h := (D.down_eq_false_iff a).mp hd
    simp only [Bool.toNat_false, Nat.add_zero]
    exact Nat.min_eq_left (by omega)
  | true =>
    have h := (D.down_eq_true_iff a).mp hd
    simp only [Bool.toNat_true]
    rw [Nat.min_eq_right (by omega)]
    exact h.symm

omit [NeZero K] in
private theorem coreColor_endLevel (a : F.orientation.StartFlag) :
    (D.coreColor a).val + (!(D.down a)).toNat = (D.endLevel a).val := by
  rw [D.coreColor_min_vertexLevels]
  cases hd : D.down a with
  | false =>
    have h := (D.down_eq_false_iff a).mp hd
    simp only [Bool.not_false, Bool.toNat_true]
    rw [Nat.min_eq_left (by omega)]
    exact h.symm
  | true =>
    have h := (D.down_eq_true_iff a).mp hd
    simp only [Bool.not_true, Bool.toNat_false, Nat.add_zero]
    exact Nat.min_eq_right (by omega)

/-- The decoded trace level at every retained last-slot flag is the
prescribed original core level, including both endpoint roles. -/
theorem retainedFlag_traceLevel (f : F.Flag) :
    traceFlagLevelNat K P.powers P.matching (P.expansionIso.equiv (P.retainedFlag f)) =
      (D.flagLevel f).val := by
  let c := P.corePresentation
  obtain ⟨⟨a, b⟩, rfl⟩ := c.equiv.symm.surjective f
  change traceFlagLevelNat K P.powers P.matching
    (P.expansionIso.equiv
      (⟨(c.equiv (c.equiv.symm (a, b))).1,
        Fin.last (D.residualLength (c.equiv (c.equiv.symm (a, b))).1
          (P.periods (c.equiv (c.equiv.symm (a, b))).1))⟩,
        (c.equiv (c.equiv.symm (a, b))).2)) = _
  rw [c.equiv.apply_symm_apply]
  change traceFlagLevelNat K P.powers P.matching
    (P.chart.slots ⟨a, Fin.last (D.residualLength a (P.periods a))⟩, b) =
      (D.flagLevel ((F.orientation.literalStartPairingFlagIso D.rawColoring).equiv.symm (a, b))).val
  let x := (⟨a, Fin.last (D.residualLength a (P.periods a))⟩ :
    BoundarySlots (fun a => D.residualLength a (P.periods a)))
  have hcolor : slotColor K P.powers (P.chart.slots x) = D.coreColor a :=
    (P.chart.color_image x).trans
      (boundaryExpandColor_last (fun a => D.residualLength a (P.periods a))
        D.incomingPhase D.coreColor a)
  have htranspose : traceTranspose K P.powers (P.chart.slots x) = D.down a :=
    (P.chart.transpose_image x).trans
      ((boundaryExpand_transpose_last D.corePairing
        (fun a => D.residualLength a (P.periods a))
        (fun a => partialContourPairing (P.contours a)) a).trans (D.corePairing_transpose a))
  cases b with
  | false =>
    rw [traceFlagLevelNat_start_eq, FaceOrientation.literalStartPairingFlagIso_symm_start]
    exact (congrArg₂ (fun (c : Fin K) (t : Bool) => c.val + t.toNat) hcolor htranspose).trans
      (coreColor_startLevel (D := D) a)
  | true =>
    rw [traceFlagLevelNat_end_eq, FaceOrientation.literalStartPairingFlagIso_symm_end]
    exact (congrArg₂ (fun (c : Fin K) (t : Bool) => c.val + (!t).toNat) hcolor htranspose).trans
      (coreColor_endLevel (D := D) a)

end RetainedCornerForestDecoder.Packet


namespace RetainedTracePacket.Packet

local instance retainedDartFintype {s h : ℕ} (q : ActualMapClass.RetainedMapIndex s h) :
    Fintype (representative q).map.Halfedge :=
  (representative q).map.toMultigraph.dartFintype

variable {s h K : ℕ} [NeZero K] {hs : 0 < s} {hh : 0 < h}
    {q : ActualMapClass.RetainedMapIndex s h} (P : Packet hs hh q K)

/-- The accepted original matching with its unique marked presentation chart. -/
def presented  :
    TraceRetainedClassFibre.PresentedMatching hs (NeZero.pos K) P.powers_pos hh q :=
  TraceRetainedClassFibre.presentedMatchingEquiv hs (NeZero.pos K) P.powers_pos hh q
    (P.classFibre)

@[simp] theorem presented_original  :
    (P.presented).original = P.positiveMatching := rfl

/-- One joint actual-history comparison, before comparing any lengths or
words. Every field is derived from the decoded packet itself. -/
structure PresentedHistoryComparison  where
  leaf : FlagIso (P.presented).core.pruning.core.map P.forests.traceHistory.terminal.map
  inclusion : ∀ f, P.forests.traceHistory.transport.inclusion (leaf.equiv f) =
    (P.presented).core.pruning.transport.inclusion f
  endpoint : ∀ f, P.forests.traceHistory.terminal.orientation.endpoint (leaf.equiv f) =
    (P.presented).core.pruning.core.orientation.endpoint f
  endpoints : ∀ f, P.forests.coreIso.equiv
    (leaf.equiv ((P.presented).core.partialTransport.inclusion ((P.presented).pullFlag f))) =
      RetainedTracePacket.endpointEmbedding q P.plan f

theorem exists_presentedHistoryComparison  :
    Nonempty (P.PresentedHistoryComparison) := by
  let A := P.presented
  obtain ⟨e, he, hO, _, _⟩ := A.core.pruning.history.exists_coreComparison
    P.forests.traceHistory.history A.core.pruning.min_degree
    (P.forests.traceHistory_minDegree (minDegree_two q P.plan))
  obtain ⟨r, hr, hinc, _⟩ := A.core.exists_concreteMarkedComparison
    P.forests.traceHistory.transport P.forests.traceHistory.history
    (P.forests.traceHistory_minDegree (minDegree_two q P.plan))
    P.suppression.transport P.suppression.history P.suppressionMark
    P.suppression_mark_preserved P.suppression_degreeTwoMarked
  have hsquare (f : A.core.retained.Flag) :
      e.equiv (A.core.partialTransport.inclusion f) = P.suppression.transport.inclusion (r.equiv f) := by
    apply P.forests.traceHistory.transport.inclusion.injective
    exact (he _).trans (hinc f).symm
  let d := r.trans P.canonicalIso
  have hmarks (j : Fin s) : d.equiv (A.core.marks j) =
      markedPresentationMarks q j := by
    change P.canonicalIso.equiv (r.equiv _) = _
    rw [hr j]
    exact P.canonicalIso_suppressionMark j
  have hd : A.coreIso = d :=
    FlagIso.eq_of_apply_eq_of_connected
      (A.core.retained.map.system_connected_of_toMultigraph_connected A.core.connected)
      A.coreIso d (A.core.marks ⟨0, hs⟩)
      ((A.coreIso_mark ⟨0, hs⟩).trans (hmarks ⟨0, hs⟩).symm)
  have hchart (f : A.core.retained.Flag) :
      (recovery hs hh q P.plan).iso.equiv (P.suppression.toFrame.equiv (r.equiv f)) = A.coreIso.equiv f :=
    congrArg (fun z : FlagIso A.core.retained.map (presentation q).flagMap => z.equiv f) hd.symm
  refine ⟨{ leaf := e, inclusion := he, endpoint := hO, endpoints := ?_ }⟩
  intro f
  rw [hsquare, P.suppression.inclusion]
  exact ((recovery hs hh q P.plan).inclusion_eq _).trans
    (congrArg (RetainedTracePacket.endpointEmbedding q P.plan)
      ((hchart (A.pullFlag f)).trans (A.coreIso_pullFlag f)))

def presentedHistoryComparison  : P.PresentedHistoryComparison :=
  Classical.choice (P.exists_presentedHistoryComparison)

/-- The actual decoded leaf terminal compared to the selected original two-core. -/
def presentedCoreIso  :
    FlagIso P.forests.traceHistory.terminal.map (P.presented).core.pruning.core.map :=
  (P.presentedHistoryComparison).leaf.symm

theorem presentedCoreIso_inclusion  (f : P.forests.traceHistory.terminal.Flag) :
    (P.presented).core.pruning.transport.inclusion ((P.presentedCoreIso).equiv f) =
      P.forests.traceHistory.transport.inclusion f := by
  have h := (P.presentedHistoryComparison).inclusion
    ((P.presentedHistoryComparison).leaf.equiv.symm f)
  exact h.symm.trans (congrArg P.forests.traceHistory.transport.inclusion
    ((P.presentedHistoryComparison).leaf.equiv.apply_symm_apply f))

def presentedToPlan  :
    FlagIso (P.presented).core.pruning.core.map (ribbon q P.plan).map :=
  (P.presentedHistoryComparison).leaf.trans P.forests.coreIso

theorem presentedToPlan_endpoint  (f : (P.presented).core.pruning.core.Flag) :
    (ribbon q P.plan).orientation.endpoint ((P.presentedToPlan).equiv f) =
      (P.presented).core.pruning.core.orientation.endpoint f :=
  (P.forests.coreIso_endpoint _).trans ((P.presentedHistoryComparison).endpoint f)

theorem presentedToPlan_original  (f : (P.presented).core.pruning.core.Flag) :
    (P.presented).core.pruning.transport.inclusion f =
      P.forests.expansionIso.equiv (P.forests.retainedFlag ((P.presentedToPlan).equiv f)) :=
  ((P.presentedHistoryComparison).inclusion f).symm.trans
    (P.forests.traceHistory_inclusion ((P.presentedHistoryComparison).leaf.equiv f))

theorem presentedToPlan_level  (f : (P.presented).core.pruning.core.Flag) :
    (P.presented).core.coreFlagLevel f =
      (levels q P.plan).flagLevel ((P.presentedToPlan).equiv f) := by
  apply Fin.ext
  change traceFlagLevelNat K P.powers P.matching
    ((P.presented).core.pruning.transport.inclusion f) = _
  rw [P.presentedToPlan_original]
  exact P.forests.retainedFlag_traceLevel _

def presentedSubdivisionIso  :
    FlagIso (ribbon q (P.presented).wordPlan).map (ribbon q P.plan).map :=
  (P.presented).subdivisionIso.trans (P.presentedToPlan)

theorem presentedSubdivisionIso_endpoint 
    (f : (ribbon q (P.presented).wordPlan).Flag) :
    (ribbon q P.plan).orientation.endpoint ((P.presentedSubdivisionIso).equiv f) =
      (ribbon q (P.presented).wordPlan).orientation.endpoint f :=
  (P.presentedToPlan_endpoint _).trans ((P.presented).subdivisionIso_endpoint f)

theorem presentedSubdivisionIso_endpoints  (f : (presentation q).Flag) :
    (P.presentedSubdivisionIso).equiv (endpointEmbedding q (P.presented).wordPlan f) =
      endpointEmbedding q P.plan f := by
  change (P.presentedToPlan).equiv ((P.presented).subdivisionIso.equiv _) = _
  rw [(P.presented).subdivisionIso_endpointEmbedding]
  exact (P.presentedHistoryComparison).endpoints f

theorem presentedSubdivisionIso_level 
    (f : (ribbon q (P.presented).wordPlan).Flag) :
    (levels q (P.presented).wordPlan).flagLevel f =
      (levels q P.plan).flagLevel ((P.presentedSubdivisionIso).equiv f) :=
  ((P.presented).subdivisionIso_level f).trans (P.presentedToPlan_level _)

/-- Decoding and extracting recovers the exact prescribed independent
pair lengths, every finite word height, and the original vertex colors. -/
theorem presented_wordPlan  : (P.presented).wordPlan = P.plan :=
  EdgeSubdivisionColors.Plan.eq_of_endpointIso_levels _ _
    (markedPresentationOrientation q) (auxiliaryRaw q P.plan)
    (P.presentedSubdivisionIso) (P.presentedSubdivisionIso_endpoint)
    (P.presentedSubdivisionIso_endpoints) (P.presentedSubdivisionIso_level)

/-- After the proved plan equality, every extracted segment flag has its
same original retained-last trace occurrence under the packet chart. -/
theorem presented_subdivision_original 
    (f : (ribbon q (P.presented).wordPlan).Flag) :
    (P.presented).core.pruning.transport.inclusion ((P.presented).subdivisionIso.equiv f) =
      P.forests.expansionIso.equiv (P.forests.retainedFlag
        (EdgeSubdivisionColors.Plan.subdivisionFlagCongr
          (markedPresentationOrientation q) (auxiliaryRaw q P.plan) (P.presented_wordPlan) f)) := by
  have hI := EdgeSubdivisionColors.Plan.equiv_eq_subdivisionFlagCongr _ _
    (P.presented_wordPlan) (markedPresentationOrientation q) (auxiliaryRaw q P.plan)
    (P.presentedSubdivisionIso) (P.presentedSubdivisionIso_endpoints)
    ((ribbon q (P.presented).wordPlan).map.system_connected_of_toMultigraph_connected
      (frame hs hh q (P.presented).wordPlan).connected)
    (markedPresentationMarks q ⟨0, hs⟩)
  have h := P.presentedToPlan_original ((P.presented).subdivisionIso.equiv f)
  change _ = P.forests.expansionIso.equiv
    (P.forests.retainedFlag ((P.presentedSubdivisionIso).equiv f)) at h
  rw [hI] at h
  exact h

end RetainedTracePacket.Packet

end
end GinibreProducts.Ribbon
