import GinibreProducts.Ribbon.RetainedTraceWordPlan
import GinibreProducts.Ribbon.RetainedTraceSubdivisionBase

/-!
# Inserting the actual independent positive edge words

The marked core chart and the original suppression history determine one
literal chart on every segment occurrence.  Its three flag moves, vertex
levels and individual raw signs recover the actual pruned trace map.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.TraceRetainedClassFibre.PresentedMatching
noncomputable section
attribute [local instance] Classical.propDecidable

open TraceExpansion ColorChain SignedPairing
open RetainedTracePacket

variable {s K h : ℕ} {n : Fin s → ℕ}
    {hs : 0 < s} {hK : 0 < K} {hn : ∀ j, 0 < n j} {hh : 0 < h}
    {q : ActualMapClass.RetainedMapIndex s h} (A : PresentedMatching hs hK hn hh q)

/-- This is the restriction of the same original individual trace roles. -/
def subdivisionRaw : RawEndpointColoring A.core.pruning.core.map :=
  A.core.pruning.transport.restrictRaw
    ((traceSignedPairing K n A.original.val.val.val).rawColoring (traceNext K n))

private def subdivisionReducedRaw : RawEndpointColoring A.core.retained.map where
  raw f := (RetainedTracePacket.auxiliaryRaw q A.wordPlan).raw (A.coreIso.equiv f)
  along f := by
    rw [A.coreIso.map0, (RetainedTracePacket.auxiliaryRaw q A.wordPlan).along]
  strip f := by
    rw [A.coreIso.map2, (RetainedTracePacket.auxiliaryRaw q A.wordPlan).strip]

/-- A directed core start is carried by the existing marked flag chart. -/
def subdivisionStartEquiv :
    (markedPresentationOrientation q).StartFlag ≃ A.core.retained.orientation.StartFlag where
  toFun a := ⟨A.pullFlag a.val, (A.pullFlag_endpoint a.val).trans a.property⟩
  invFun a := ⟨A.coreIso.equiv a.val, (A.coreIso_endpoint a.val).trans a.property⟩
  left_inv a := Subtype.ext (A.coreIso.equiv.apply_symm_apply a.val)
  right_inv a := Subtype.ext (A.coreIso.equiv.symm_apply_apply a.val)

@[simp] theorem subdivisionStartEquiv_val (a : (markedPresentationOrientation q).StartFlag) :
    (A.subdivisionStartEquiv a).val = A.pullFlag a.val := rfl

theorem subdivisionStartEquiv_next (a : (markedPresentationOrientation q).StartFlag) :
    A.subdivisionStartEquiv ((markedPresentationOrientation q).boundaryStep a) =
      A.core.retained.orientation.boundaryStep (A.subdivisionStartEquiv a) := by
  apply Subtype.ext
  change A.pullFlag ((presentation q).flagMap.r1 ((presentation q).flagMap.r0 a.val)) = _
  rw [A.pullFlag_r1, A.pullFlag_r0]
  rfl

private def subdivisionCoreCoordinates :
    FlagIso
      (((markedPresentationOrientation q).startPairing
        (RetainedTracePacket.auxiliaryRaw q A.wordPlan)).flagMap
          (markedPresentationOrientation q).boundaryStep)
      ((A.core.retained.orientation.startPairing A.subdivisionReducedRaw).flagMap
        A.core.retained.orientation.boundaryStep) :=
  ((markedPresentationOrientation q).literalStartPairingFlagIso
    (RetainedTracePacket.auxiliaryRaw q A.wordPlan)).symm.trans
      (A.coreIso.symm.trans
        (A.core.retained.orientation.literalStartPairingFlagIso A.subdivisionReducedRaw))

private theorem subdivisionCoreCoordinates_apply
    (a : (markedPresentationOrientation q).StartFlag) (b : Bool) :
    A.subdivisionCoreCoordinates.equiv (a, b) = (A.subdivisionStartEquiv a, b) := by
  cases b with
  | false =>
      change (A.core.retained.orientation.literalStartPairingFlagIso A.subdivisionReducedRaw).equiv
        (A.pullFlag (((markedPresentationOrientation q).literalStartPairingFlagIso
          (RetainedTracePacket.auxiliaryRaw q A.wordPlan)).equiv.symm (a, false))) = _
      rw [FaceOrientation.literalStartPairingFlagIso_symm_start]
      have he := (A.core.retained.orientation.literalStartPairingFlagIso
        A.subdivisionReducedRaw).equiv.apply_symm_apply (A.subdivisionStartEquiv a, false)
      rw [FaceOrientation.literalStartPairingFlagIso_symm_start] at he
      exact he
  | true =>
      change (A.core.retained.orientation.literalStartPairingFlagIso A.subdivisionReducedRaw).equiv
        (A.pullFlag (((markedPresentationOrientation q).literalStartPairingFlagIso
          (RetainedTracePacket.auxiliaryRaw q A.wordPlan)).equiv.symm (a, true))) = _
      rw [FaceOrientation.literalStartPairingFlagIso_symm_end, A.pullFlag_r0]
      have he := (A.core.retained.orientation.literalStartPairingFlagIso
        A.subdivisionReducedRaw).equiv.apply_symm_apply (A.subdivisionStartEquiv a, true)
      rw [FaceOrientation.literalStartPairingFlagIso_symm_end] at he
      exact he

private theorem subdivisionCoreCoordinates_strip
    (a : (markedPresentationOrientation q).StartFlag) :
    (A.subdivisionStartEquiv
        (((markedPresentationOrientation q).startPairing
          (RetainedTracePacket.auxiliaryRaw q A.wordPlan)).partner a),
      Bool.xor false (((markedPresentationOrientation q).startPairing
        (RetainedTracePacket.auxiliaryRaw q A.wordPlan)).edgeHolonomy a)) =
    ((A.core.retained.orientation.startPairing A.subdivisionReducedRaw).partner
        (A.subdivisionStartEquiv a),
      Bool.xor false ((A.core.retained.orientation.startPairing
        A.subdivisionReducedRaw).edgeHolonomy (A.subdivisionStartEquiv a))) := by
  have he := A.subdivisionCoreCoordinates.map2 (a, false)
  change A.subdivisionCoreCoordinates.equiv
      (((markedPresentationOrientation q).startPairing
        (RetainedTracePacket.auxiliaryRaw q A.wordPlan)).across (a, false)) =
    (A.core.retained.orientation.startPairing A.subdivisionReducedRaw).across
      (A.subdivisionCoreCoordinates.equiv (a, false)) at he
  rw [SignedPairing.across_edgeHolonomy, A.subdivisionCoreCoordinates_apply,
    A.subdivisionCoreCoordinates_apply, SignedPairing.across_edgeHolonomy] at he
  exact he

private theorem subdivisionStartEquiv_partner
    (a : (markedPresentationOrientation q).StartFlag) :
    A.subdivisionStartEquiv
        (((markedPresentationOrientation q).startPairing
          (RetainedTracePacket.auxiliaryRaw q A.wordPlan)).partner a) =
      (A.core.retained.orientation.startPairing A.subdivisionReducedRaw).partner
        (A.subdivisionStartEquiv a) :=
  congrArg Prod.fst (A.subdivisionCoreCoordinates_strip a)

private theorem subdivisionStartEquiv_holonomy
    (a : (markedPresentationOrientation q).StartFlag) :
    (((markedPresentationOrientation q).startPairing
      (RetainedTracePacket.auxiliaryRaw q A.wordPlan)).edgeHolonomy a) =
      (A.core.retained.orientation.startPairing A.subdivisionReducedRaw).edgeHolonomy
        (A.subdivisionStartEquiv a) := by
  simpa only [Bool.false_xor] using congrArg Prod.snd (A.subdivisionCoreCoordinates_strip a)

/-- The width is derived from the actual independent word, at the same start. -/
theorem subdivision_sideLength (a : (markedPresentationOrientation q).StartFlag) :
    A.wordPlan.sideLength (markedPresentationOrientation q) a =
      A.core.partialTransport.returnWidth (A.subdivisionStartEquiv a) := by
  have he := A.wordPlan_dartLength a.val.1 a.val.2
  change A.wordPlan.sideLength (markedPresentationOrientation q) a =
    A.core.openLength (A.core.retained.orientation.normalizedStart
      (A.subdivisionStartEquiv a).val) at he
  rw [FaceOrientation.normalizedStart_start] at he
  exact he

/-- Every segment keeps its original finite index; equal colors are not identified. -/
def subdivisionSlotEquiv :
    EdgeSubdivisionSlots (A.wordPlan.sideLength (markedPresentationOrientation q)) ≃
      EdgeSubdivisionSlots A.core.partialTransport.returnWidth :=
  Equiv.sigmaCongr A.subdivisionStartEquiv (fun a => finCongr (A.subdivision_sideLength a))

@[simp] theorem subdivisionSlotEquiv_face
    (x : EdgeSubdivisionSlots (A.wordPlan.sideLength (markedPresentationOrientation q))) :
    (A.subdivisionSlotEquiv x).1 = A.subdivisionStartEquiv x.1 := rfl

@[simp] theorem subdivisionSlotEquiv_val
    (x : EdgeSubdivisionSlots (A.wordPlan.sideLength (markedPresentationOrientation q))) :
    (A.subdivisionSlotEquiv x).2.val = x.2.val := rfl

@[simp] theorem subdivisionSlotEquiv_apply
    (a : (markedPresentationOrientation q).StartFlag)
    (i : Fin (A.wordPlan.sideLength (markedPresentationOrientation q) a)) :
    A.subdivisionSlotEquiv ⟨a, i⟩ =
      ⟨A.subdivisionStartEquiv a, ⟨i.val, by
        rw [← A.subdivision_sideLength]
        exact i.isLt⟩⟩ := by
  apply edgeSubdivisionSlot_ext <;> rfl

private theorem subdivisionSlotEquiv_first (a : (markedPresentationOrientation q).StartFlag) :
    A.subdivisionSlotEquiv
        (edgeSubdivisionFirst _ (A.wordPlan.sidePositive (markedPresentationOrientation q)) a) =
      edgeSubdivisionFirst _ A.core.partialTransport.returnWidth_pos (A.subdivisionStartEquiv a) := by
  apply edgeSubdivisionSlot_ext <;> rfl

private theorem subdivisionSlotEquiv_last (a : (markedPresentationOrientation q).StartFlag) :
    A.subdivisionSlotEquiv
        (edgeSubdivisionLast _ (A.wordPlan.sidePositive (markedPresentationOrientation q)) a) =
      edgeSubdivisionLast _ A.core.partialTransport.returnWidth_pos (A.subdivisionStartEquiv a) := by
  apply edgeSubdivisionSlot_ext
  · rfl
  · change A.wordPlan.sideLength (markedPresentationOrientation q) a - 1 =
      A.core.partialTransport.returnWidth (A.subdivisionStartEquiv a) - 1
    rw [A.subdivision_sideLength]

private theorem subdivisionSlotEquiv_next
    (x : EdgeSubdivisionSlots (A.wordPlan.sideLength (markedPresentationOrientation q))) :
    A.subdivisionSlotEquiv
        (edgeSubdivisionNext _ (A.wordPlan.sidePositive (markedPresentationOrientation q))
          (markedPresentationOrientation q).boundaryStep x) =
      edgeSubdivisionNext _ A.core.partialTransport.returnWidth_pos
        A.core.retained.orientation.boundaryStep (A.subdivisionSlotEquiv x) := by
  rcases x with ⟨a, i⟩
  by_cases hi : i.val + 1 < A.wordPlan.sideLength (markedPresentationOrientation q) a
  · rw [edgeSubdivisionNext_interior _ _ _ a i hi]
    have hi' : i.val + 1 < A.core.partialTransport.returnWidth (A.subdivisionStartEquiv a) := by
      rw [← A.subdivision_sideLength]
      exact hi
    change A.subdivisionSlotEquiv ⟨a, ⟨i.val + 1, hi⟩⟩ =
      edgeSubdivisionNext _ A.core.partialTransport.returnWidth_pos A.core.retained.orientation.boundaryStep
        ⟨A.subdivisionStartEquiv a, ⟨i.val, by
          rw [← A.subdivision_sideLength]
          exact i.isLt⟩⟩
    rw [edgeSubdivisionNext_interior _ _ _ _ _ hi']
    apply edgeSubdivisionSlot_ext <;> rfl
  · have he : (⟨a, i⟩ : EdgeSubdivisionSlots
        (A.wordPlan.sideLength (markedPresentationOrientation q))) =
        edgeSubdivisionLast _ (A.wordPlan.sidePositive (markedPresentationOrientation q)) a := by
      apply edgeSubdivisionSlot_ext
      · rfl
      · change i.val = A.wordPlan.sideLength (markedPresentationOrientation q) a - 1
        have := i.isLt
        omega
    rw [he, edgeSubdivisionNext_last, A.subdivisionSlotEquiv_first,
      A.subdivisionSlotEquiv_last, edgeSubdivisionNext_last, A.subdivisionStartEquiv_next]

private theorem subdivisionSlotEquiv_next_symm
    (x : EdgeSubdivisionSlots (A.wordPlan.sideLength (markedPresentationOrientation q))) :
    A.subdivisionSlotEquiv
        ((edgeSubdivisionNext _ (A.wordPlan.sidePositive (markedPresentationOrientation q))
          (markedPresentationOrientation q).boundaryStep).symm x) =
      (edgeSubdivisionNext _ A.core.partialTransport.returnWidth_pos
        A.core.retained.orientation.boundaryStep).symm (A.subdivisionSlotEquiv x) := by
  apply (edgeSubdivisionNext _ A.core.partialTransport.returnWidth_pos
    A.core.retained.orientation.boundaryStep).injective
  rw [Equiv.apply_symm_apply, ← A.subdivisionSlotEquiv_next, Equiv.apply_symm_apply]

private theorem subdivisionSlotEquiv_mate
    (x : EdgeSubdivisionSlots (A.wordPlan.sideLength (markedPresentationOrientation q))) :
    A.subdivisionSlotEquiv
      (((markedPresentationOrientation q).startPairing
        (RetainedTracePacket.auxiliaryRaw q A.wordPlan)).edgeSubdivisionMate _
          (A.wordPlan.pairLength (markedPresentationOrientation q)
            (RetainedTracePacket.auxiliaryRaw q A.wordPlan)) x) =
      (A.core.retained.orientation.startPairing A.subdivisionReducedRaw).edgeSubdivisionMate _
        (A.core.partialTransport.extractedWidth_partner A.core.partialHistory.isSuppression
          A.subdivisionRaw A.subdivisionReducedRaw) (A.subdivisionSlotEquiv x) := by
  apply edgeSubdivisionSlot_ext
  · exact A.subdivisionStartEquiv_partner x.1
  · exact congrArg₂ (fun (d : Bool) (L : ℕ) => if d = true then L - 1 - x.2.val else x.2.val)
      (A.subdivisionStartEquiv_holonomy x.1) (A.subdivision_sideLength x.1)

private def subdivisionCoordinateIso :
    FlagIso (RetainedTracePacket.ribbon q A.wordPlan).map
      (((A.core.retained.orientation.startPairing A.subdivisionReducedRaw).edgeSubdivisionPairing
        A.core.partialTransport.returnWidth
        (A.core.partialTransport.extractedWidth_partner A.core.partialHistory.isSuppression
          A.subdivisionRaw A.subdivisionReducedRaw)
        (A.core.partialTransport.intervalPairing A.core.partialHistory.isSuppression.firstReturnCompatible
          A.core.partialHistory.isSuppression.everyStartArrives A.subdivisionRaw).transpose).flagMap
            (edgeSubdivisionNext _ A.core.partialTransport.returnWidth_pos
              A.core.retained.orientation.boundaryStep)) where
  equiv := Equiv.prodCongr A.subdivisionSlotEquiv (Equiv.refl Bool)
  map0 f := rfl
  map1 f := by
    rcases f with ⟨x, b⟩
    cases b with
    | false =>
        change (A.subdivisionSlotEquiv ((edgeSubdivisionNext _
          (A.wordPlan.sidePositive (markedPresentationOrientation q))
          (markedPresentationOrientation q).boundaryStep).symm x), true) = _
        rw [A.subdivisionSlotEquiv_next_symm]
        rfl
    | true =>
        change (A.subdivisionSlotEquiv (edgeSubdivisionNext _
          (A.wordPlan.sidePositive (markedPresentationOrientation q))
          (markedPresentationOrientation q).boundaryStep x), false) = _
        rw [A.subdivisionSlotEquiv_next]
        rfl
  map2 f := by
    rcases f with ⟨x, b⟩
    change (A.subdivisionSlotEquiv
      ((((markedPresentationOrientation q).startPairing
        (RetainedTracePacket.auxiliaryRaw q A.wordPlan)).edgeSubdivisionPairing _
          (A.wordPlan.pairLength (markedPresentationOrientation q)
            (RetainedTracePacket.auxiliaryRaw q A.wordPlan))
          (A.wordPlan.sigma (markedPresentationOrientation q))).across (x, b)).1,
      ((((markedPresentationOrientation q).startPairing
        (RetainedTracePacket.auxiliaryRaw q A.wordPlan)).edgeSubdivisionPairing _
          (A.wordPlan.pairLength (markedPresentationOrientation q)
            (RetainedTracePacket.auxiliaryRaw q A.wordPlan))
          (A.wordPlan.sigma (markedPresentationOrientation q))).across (x, b)).2) = _
    rw [SignedPairing.edgeSubdivisionPairing_across _ _ _ _
      (A.wordPlan.sigmaSigns (markedPresentationOrientation q)
        (RetainedTracePacket.auxiliaryRaw q A.wordPlan))]
    change (A.subdivisionSlotEquiv _, Bool.xor b _) =
      ((A.core.retained.orientation.startPairing A.subdivisionReducedRaw).edgeSubdivisionPairing
        A.core.partialTransport.returnWidth
        (A.core.partialTransport.extractedWidth_partner A.core.partialHistory.isSuppression
          A.subdivisionRaw A.subdivisionReducedRaw)
        (A.core.partialTransport.intervalPairing A.core.partialHistory.isSuppression.firstReturnCompatible
          A.core.partialHistory.isSuppression.everyStartArrives A.subdivisionRaw).transpose).across
            (A.subdivisionSlotEquiv x, b)
    rw [SignedPairing.edgeSubdivisionPairing_across _ _ _ _
      (A.core.partialTransport.extractedSigns A.core.partialHistory.isSuppression
        A.subdivisionRaw A.subdivisionReducedRaw)]
    apply Prod.ext
    · exact A.subdivisionSlotEquiv_mate x
    · exact congrArg (Bool.xor b) (A.subdivisionStartEquiv_holonomy x.1)

/-- The explicit interval data of the certified extracted subdivision.
Only the move proofs use pairing equality; the flag chart has no casts. -/
private def subdivisionExtractionIso :
    FlagIso
      (((A.core.retained.orientation.startPairing A.subdivisionReducedRaw).edgeSubdivisionPairing
        A.core.partialTransport.returnWidth
        (A.core.partialTransport.extractedWidth_partner A.core.partialHistory.isSuppression
          A.subdivisionRaw A.subdivisionReducedRaw)
        (A.core.partialTransport.intervalPairing A.core.partialHistory.isSuppression.firstReturnCompatible
          A.core.partialHistory.isSuppression.everyStartArrives A.subdivisionRaw).transpose).flagMap
            (edgeSubdivisionNext _ A.core.partialTransport.returnWidth_pos
              A.core.retained.orientation.boundaryStep)) A.core.pruning.core.map where
  equiv := (A.core.partialTransport.intervalFlagIso A.core.partialHistory.isSuppression.firstReturnCompatible
    A.core.partialHistory.isSuppression.everyStartArrives A.subdivisionRaw).equiv
  map0 f := (A.core.partialTransport.intervalFlagIso _ _ A.subdivisionRaw).map0 f
  map1 f := (A.core.partialTransport.intervalFlagIso _ _ A.subdivisionRaw).map1 f
  map2 f := by
    rw [A.core.partialTransport.extractedPairing_eq A.core.partialHistory.isSuppression
      A.subdivisionRaw A.subdivisionReducedRaw]
    exact (A.core.partialTransport.intervalFlagIso _ _ A.subdivisionRaw).map2 f

/-- The independent edge words reconstruct the full actual pruned flag map. -/
def subdivisionIso : FlagIso (RetainedTracePacket.ribbon q A.wordPlan).map A.core.pruning.core.map :=
  A.subdivisionCoordinateIso.trans A.subdivisionExtractionIso

theorem subdivisionIso_endpoint (f : (RetainedTracePacket.ribbon q A.wordPlan).Flag) :
    A.core.pruning.core.orientation.endpoint (A.subdivisionIso.equiv f) = f.2 :=
  A.core.partialTransport.intervalFlagIso_endpoint
    A.core.partialHistory.isSuppression.firstReturnCompatible
    A.core.partialHistory.isSuppression.everyStartArrives A.subdivisionRaw
      (A.subdivisionSlotEquiv f.1, f.2)

/-- The original side occurrence at this exact finite index. -/
theorem subdivisionIso_start (a : (markedPresentationOrientation q).StartFlag)
    (i : Fin (A.wordPlan.sideLength (markedPresentationOrientation q) a)) :
    A.subdivisionIso.equiv (⟨a, i⟩, false) =
      (A.core.openStart (A.subdivisionStartEquiv a) i.val).val := by
  change (A.core.partialTransport.intervalFlagIso _ _ A.subdivisionRaw).equiv
    (A.subdivisionSlotEquiv ⟨a, i⟩, false) = _
  rw [A.subdivisionSlotEquiv_apply, A.core.partialTransport.intervalFlagIso_start,
    A.core.partialTransport.sideIntervalChart_apply]
  rfl

theorem subdivisionIso_end (a : (markedPresentationOrientation q).StartFlag)
    (i : Fin (A.wordPlan.sideLength (markedPresentationOrientation q) a)) :
    A.subdivisionIso.equiv (⟨a, i⟩, true) =
      A.core.pruning.core.map.r0 (A.core.openStart (A.subdivisionStartEquiv a) i.val).val := by
  change (A.core.partialTransport.intervalFlagIso _ _ A.subdivisionRaw).equiv
    (A.subdivisionSlotEquiv ⟨a, i⟩, true) = _
  rw [A.subdivisionSlotEquiv_apply, A.core.partialTransport.intervalFlagIso_end,
    A.core.partialTransport.sideIntervalChart_apply]
  rfl

private theorem subdivision_sideHeight (a : (markedPresentationOrientation q).StartFlag)
    (i : ℕ) (hi : i ≤ A.wordPlan.sideLength (markedPresentationOrientation q) a) :
    A.wordPlan.sideHeight (markedPresentationOrientation q) a i =
      (A.core.openLevelWord (A.subdivisionStartEquiv a)).extend i := by
  have he := A.wordPlan_dartHeight_eq_outwardWord a.val.1 a.val.2 i hi
  change A.wordPlan.sideHeight (markedPresentationOrientation q) a i =
    (A.core.outwardChainWord (A.subdivisionStartEquiv a).val).extend i at he
  have he' : A.wordPlan.sideHeight (markedPresentationOrientation q) a i =
      (A.core.openLevelWord (A.core.retained.orientation.normalizedStart
        (A.subdivisionStartEquiv a).val)).extend i := by
    simpa only [TraceRetainedMarkedCore.outwardChainWord, (A.subdivisionStartEquiv a).property,
      Bool.false_eq_true, if_false] using he
  have hn : A.core.retained.orientation.normalizedStart (A.subdivisionStartEquiv a).val =
      A.subdivisionStartEquiv a :=
    A.core.retained.orientation.normalizedStart_start (A.subdivisionStartEquiv a)
  exact he'.trans (congrArg (fun b => (A.core.openLevelWord b).extend i) hn)

/-- Every vertex level, including all internal occurrences, is original. -/
theorem subdivisionIso_level (f : (RetainedTracePacket.ribbon q A.wordPlan).Flag) :
    (RetainedTracePacket.levels q A.wordPlan).level
        (Quotient.mk (RetainedTracePacket.ribbon q A.wordPlan).map.vertexSetoid f) =
      A.core.coreFlagLevel (A.subdivisionIso.equiv f) := by
  rcases f with ⟨⟨a, i⟩, b⟩
  apply Fin.ext
  cases b with
  | false =>
      rw [A.subdivisionIso_start]
      change A.wordPlan.sideHeight (markedPresentationOrientation q) a i.val = _
      exact (A.subdivision_sideHeight a i.val (Nat.le_of_lt i.isLt)).trans
        (A.core.openLevelWord_extend _ _ ((Nat.le_of_lt i.isLt).trans
          (Nat.le_of_eq (A.subdivision_sideLength a))))
  | true =>
      rw [A.subdivisionIso_end]
      change A.wordPlan.sideHeight (markedPresentationOrientation q) a (i.val + 1) = _
      have hi : i.val + 1 ≤ A.wordPlan.sideLength (markedPresentationOrientation q) a := by
        have := i.isLt
        omega
      have he := (A.subdivision_sideHeight a (i.val + 1) hi).trans
        (A.core.openLevelWord_extend _ _ (hi.trans (Nat.le_of_eq (A.subdivision_sideLength a))))
      rw [A.core.openStart_succ, A.core.coreFlagLevel_boundaryStep] at he
      exact he

private theorem subdivisionRaw_eq_levels (f : A.core.pruning.core.Flag) :
    A.subdivisionRaw.raw f = decide
      ((A.core.coreFlagLevel (A.core.pruning.core.map.r0 f)).val < (A.core.coreFlagLevel f).val) := by
  change ((traceSignedPairing K n A.original.val.val.val).rawColoring (traceNext K n)).raw
    (A.core.pruning.transport.inclusion f) = _
  rw [TraceRetainedMarkedCore.coreFlagLevel, TraceRetainedMarkedCore.coreFlagLevel,
    A.core.pruning.transport.traceVertexLevel_mk, A.core.pruning.transport.traceVertexLevel_mk,
    A.core.pruning.transport.along]
  rcases he : A.core.pruning.transport.inclusion f with ⟨a, b⟩
  change Bool.xor b (traceTranspose K n a) =
    decide ((slotColor K n a).val + Bool.toNat (Bool.xor (!b) (traceTranspose K n a)) <
      (slotColor K n a).val + Bool.toNat (Bool.xor b (traceTranspose K n a)))
  cases b <;> cases traceTranspose K n a <;> simp

/-- Individual inserted raw signs agree with the same original trace flags. -/
theorem subdivisionIso_raw (f : (RetainedTracePacket.ribbon q A.wordPlan).Flag) :
    (RetainedTracePacket.levels q A.wordPlan).rawColoring.raw f =
      A.subdivisionRaw.raw (A.subdivisionIso.equiv f) := by
  rw [(RetainedTracePacket.levels q A.wordPlan).raw_eq_level, A.subdivisionRaw_eq_levels,
    A.subdivisionIso_level, A.subdivisionIso_level, A.subdivisionIso.map0]

theorem subdivision_sigma
    (x : EdgeSubdivisionSlots (A.wordPlan.sideLength (markedPresentationOrientation q))) :
    A.wordPlan.sigma (markedPresentationOrientation q) x =
      (A.core.partialTransport.intervalPairing A.core.partialHistory.isSuppression.firstReturnCompatible
        A.core.partialHistory.isSuppression.everyStartArrives A.subdivisionRaw).transpose
          (A.subdivisionSlotEquiv x) := by
  have he := A.subdivisionIso_raw (x, false)
  change Bool.xor false (A.wordPlan.sigma (markedPresentationOrientation q) x) = _ at he
  rw [Bool.false_xor] at he
  change A.wordPlan.sigma (markedPresentationOrientation q) x =
    A.subdivisionRaw.raw ((A.core.partialTransport.intervalFlagIso _ _ A.subdivisionRaw).equiv
      (A.subdivisionSlotEquiv x, false)) at he
  rw [A.core.partialTransport.intervalFlagIso_start] at he
  rw [A.core.partialTransport.intervalPairing_transpose]
  exact he

private theorem subdivisionCoreCoordinates_symm
    (a : (markedPresentationOrientation q).StartFlag) (b : Bool) :
    (A.core.retained.orientation.literalStartPairingFlagIso A.subdivisionReducedRaw).equiv.symm
        (A.subdivisionStartEquiv a, b) =
      A.pullFlag (((markedPresentationOrientation q).literalStartPairingFlagIso
        (RetainedTracePacket.auxiliaryRaw q A.wordPlan)).equiv.symm (a, b)) := by
  cases b with
  | false =>
      rw [FaceOrientation.literalStartPairingFlagIso_symm_start,
        FaceOrientation.literalStartPairingFlagIso_symm_start]
      rfl
  | true =>
      rw [FaceOrientation.literalStartPairingFlagIso_symm_end,
        FaceOrientation.literalStartPairingFlagIso_symm_end, A.pullFlag_r0]
      rfl

/-- The full exact retained-endpoint square, at every canonical raw flag. -/
theorem subdivisionIso_endpointEmbedding (f : (presentation q).Flag) :
    A.subdivisionIso.equiv (RetainedTracePacket.endpointEmbedding q A.wordPlan f) =
      A.core.partialTransport.inclusion (A.pullFlag f) := by
  let e := (markedPresentationOrientation q).literalStartPairingFlagIso
    (RetainedTracePacket.auxiliaryRaw q A.wordPlan)
  obtain ⟨⟨a, b⟩, rfl⟩ := e.equiv.symm.surjective f
  have he := A.core.partialTransport.intervalFlagIso_endpoints
    A.core.partialHistory.isSuppression.firstReturnCompatible
    A.core.partialHistory.isSuppression.everyStartArrives A.subdivisionRaw A.subdivisionReducedRaw
      (A.subdivisionStartEquiv a, b)
  rw [A.subdivisionCoreCoordinates_symm] at he
  change (A.core.partialTransport.intervalFlagIso _ _ A.subdivisionRaw).equiv
    (A.subdivisionSlotEquiv
      (edgeSubdivisionFlagEmbedding _ (A.wordPlan.sidePositive (markedPresentationOrientation q))
        (e.equiv (e.equiv.symm (a, b)))).1,
      (edgeSubdivisionFlagEmbedding _ (A.wordPlan.sidePositive (markedPresentationOrientation q))
        (e.equiv (e.equiv.symm (a, b)))).2) = _
  rw [e.equiv.apply_symm_apply]
  cases b with
  | false =>
      change (A.core.partialTransport.intervalFlagIso _ _ A.subdivisionRaw).equiv
        (A.subdivisionSlotEquiv (edgeSubdivisionFirst _
          (A.wordPlan.sidePositive (markedPresentationOrientation q)) a), false) = _
      rw [A.subdivisionSlotEquiv_first]
      exact he
  | true =>
      change (A.core.partialTransport.intervalFlagIso _ _ A.subdivisionRaw).equiv
        (A.subdivisionSlotEquiv (edgeSubdivisionLast _
          (A.wordPlan.sidePositive (markedPresentationOrientation q)) a), true) = _
      rw [A.subdivisionSlotEquiv_last]
      exact he

theorem subdivisionIso_original_endpoint (f : (presentation q).Flag) :
    A.core.pruning.transport.inclusion
        (A.subdivisionIso.equiv (RetainedTracePacket.endpointEmbedding q A.wordPlan f)) =
      A.originalFlag f :=
  congrArg A.core.pruning.transport.inclusion (A.subdivisionIso_endpointEmbedding f)

end
end GinibreProducts.Ribbon.TraceRetainedClassFibre.PresentedMatching
