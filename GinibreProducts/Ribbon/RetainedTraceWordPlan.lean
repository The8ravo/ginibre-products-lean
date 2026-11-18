import GinibreProducts.Ribbon.RetainedTracePresentation
import GinibreProducts.Ribbon.RetainedTraceSuppressionWords
import GinibreProducts.Ribbon.MarkedFlagIsoUniqueness
import GinibreProducts.Ribbon.RetainedTraceSubdivisionBase
import GinibreProducts.Ribbon.SuppressionSubdivisionExtraction

/-!
# The independent edge words of an actual retained matching

One actual outward chain is selected per paired edge.  The same suppression
history forces the other raw-side word and the reversed word at the other
graph endpoint.  Consequently the independent subdivision recovers every
original chain height.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.TraceRetainedClassFibre.PresentedMatching
noncomputable section
attribute [local instance] Classical.propDecidable

open TraceExpansion ColorChain SignedPairing
open RetainedTracePacket

variable {s K h : ℕ} {n : Fin s → ℕ}
    {hs : 0 < s} {hK : 0 < K} {hn : ∀ j, 0 < n j}
    {q : ActualMapClass.RetainedMapIndex s h} (A : PresentedMatching hs hK hn q)

abbrev core : TraceRetainedMarkedCore K n A.original.val.val.val hK hn :=
  reduction hs hK hn A.original

def coreIso : FlagIso A.core.retained.map (presentation q).flagMap :=
  A.chart.val.trans (presentationChart q)

@[simp] theorem coreIso_mark (j : Fin s) :
    A.coreIso.equiv (A.core.marks j) = markedPresentationMarks q j := by
  change (presentationChart q).equiv (A.chart.val.equiv (A.core.marks j)) = _
  rw [A.chart.property j]
  rfl

theorem coreIso_endpoint (f : A.core.retained.Flag) :
    (markedPresentationOrientation q).endpoint (A.coreIso.equiv f) =
      A.core.retained.orientation.endpoint f := by
  exact orientation_compat q A.core.retained.map
    A.core.retained.orientation A.core.marks A.core.everyFace_marked A.core.mark_endpoint
    A.coreIso A.coreIso_mark f

/-- An arbitrary canonical raw flag has one actual reduced inverse image. -/
def pullFlag (f : (presentation q).Flag) : A.core.retained.Flag :=
  A.coreIso.equiv.symm f

@[simp] theorem coreIso_pullFlag (f : (presentation q).Flag) :
    A.coreIso.equiv (A.pullFlag f) = f := A.coreIso.equiv.apply_symm_apply f

@[simp] theorem pullFlag_r0 (f : (presentation q).Flag) :
    A.pullFlag ((presentation q).flagMap.r0 f) =
      A.core.retained.map.r0 (A.pullFlag f) := A.coreIso.symm.map0 f

@[simp] theorem pullFlag_r1 (f : (presentation q).Flag) :
    A.pullFlag ((presentation q).flagMap.r1 f) =
      A.core.retained.map.r1 (A.pullFlag f) := A.coreIso.symm.map1 f

@[simp] theorem pullFlag_r2 (f : (presentation q).Flag) :
    A.pullFlag ((presentation q).flagMap.r2 f) =
      A.core.retained.map.r2 (A.pullFlag f) := A.coreIso.symm.map2 f

theorem pullFlag_endpoint (f : (presentation q).Flag) :
    A.core.retained.orientation.endpoint (A.pullFlag f) =
      (markedPresentationOrientation q).endpoint f := by
  simpa only [coreIso_pullFlag] using (A.coreIso_endpoint (A.pullFlag f)).symm

/-- The canonical vertex colours are the original retained vertex levels. -/
def vertexColors (v : (presentation q).RotationOrbit) : Fin (K + 1) :=
  A.core.retainedVertexLevel
    (A.coreIso.vertexEquiv.symm ((presentation q).vertexEquiv.symm v))

theorem retainedVertexLevel_pullFlag (f : (presentation q).Flag) :
    A.core.retainedVertexLevel
        (Quotient.mk A.core.retained.map.vertexSetoid (A.pullFlag f)) =
      A.vertexColors (Quotient.mk (presentation q).rotationSetoid f.1) := by
  rcases f with ⟨d, b⟩
  rw [vertexColors, ← (presentation q).vertexEquiv_mk d b, Equiv.symm_apply_apply]
  have hv := A.coreIso.vertexEquiv_mk (A.pullFlag (d, b))
  rw [A.coreIso_pullFlag] at hv
  rw [← hv, Equiv.symm_apply_apply]

abbrev outwardLength (f : (presentation q).Flag) : ℕ :=
  A.core.outwardChainLength (A.pullFlag f)

theorem outwardLength_pos (f : (presentation q).Flag) : 0 < A.outwardLength f :=
  A.core.outwardChainLength_pos (A.pullFlag f)

/-- The direction may reverse: it is fixed by the actual raw endpoint role,
not by any assumed relation between a Boolean edge coordinate and a start. -/
def outwardWord (f : (presentation q).Flag) : Word K (A.outwardLength f) :=
  A.core.outwardChainWord (A.pullFlag f)

@[simp] theorem outwardWord_zero (f : (presentation q).Flag) :
    A.outwardWord f 0 =
      A.vertexColors (Quotient.mk (presentation q).rotationSetoid f.1) := by
  rw [outwardWord, A.core.outwardChainWord_zero, A.retainedVertexLevel_pullFlag]

@[simp] theorem outwardWord_last (f : (presentation q).Flag) :
    A.outwardWord f (Fin.last (A.outwardLength f)) =
      A.vertexColors
        (Quotient.mk (presentation q).rotationSetoid ((presentation q).partner f.1)) := by
  rw [outwardWord, A.core.outwardChainWord_last, ← A.pullFlag_r0]
  exact A.retainedVertexLevel_pullFlag ((presentation q).flagMap.r0 f)

def outwardUnitWord (f : (presentation q).Flag) :
    OpenChainBlocks.UnitWords K (A.outwardLength f) := A.core.outwardUnitWord (A.pullFlag f)


/-- Only one positive path per actual paired edge is part of the plan. -/
def wordPlan : EdgeSubdivisionColors.Plan (presentation q) K :=
  EdgeSubdivisionColors.Plan.ofPaths A.vertexColors
    (fun e => ⟨⟨A.outwardLength ((presentation q).pairEndpoint e false, false),
      A.outwardLength_pos _⟩, A.outwardUnitWord _⟩)
    (fun e => A.outwardWord_zero ((presentation q).pairEndpoint e false, false))
    (fun e => by
      change A.outwardWord ((presentation q).pairEndpoint e false, false)
        (Fin.last (A.outwardLength ((presentation q).pairEndpoint e false, false))) = _
      simpa only [VertexPresentation.Data.partner_pairEndpoint, Bool.not_false,
        VertexPresentation.Data.dartVertex] using
        A.outwardWord_last ((presentation q).pairEndpoint e false, false))

@[simp] theorem wordPlan_colors (v : (presentation q).RotationOrbit) :
    A.wordPlan.colors v = A.vertexColors v := rfl

@[simp] theorem wordPlan_length (e : (presentation q).Pair) :
    A.wordPlan.length e = A.outwardLength ((presentation q).pairEndpoint e false, false) := rfl

@[simp] theorem wordPlan_word (e : (presentation q).Pair) :
    A.wordPlan.word e = A.outwardUnitWord ((presentation q).pairEndpoint e false, false) := rfl

/-- This is the restriction of the same original individual trace roles. -/
def subdivisionRaw : RawEndpointColoring A.core.pruning.core.map :=
  A.core.pruning.transport.restrictRaw
    ((traceSignedPairing K n A.original.val.val.val).rawColoring (traceNext K n))

/-- The pullback of the auxiliary strip roles through the marked core chart. -/
def subdivisionReducedRaw : RawEndpointColoring A.core.retained.map where
  raw f := (RetainedTracePacket.auxiliaryRaw q A.wordPlan).raw (A.coreIso.equiv f)
  along f := by
    rw [A.coreIso.map0, (RetainedTracePacket.auxiliaryRaw q A.wordPlan).along]
  strip f := by
    rw [A.coreIso.map2, (RetainedTracePacket.auxiliaryRaw q A.wordPlan).strip]

private def pairedStart (a : A.core.retained.orientation.StartFlag) :
    A.core.retained.orientation.StartFlag :=
  (A.core.retained.orientation.startPairing A.subdivisionReducedRaw).partner a

private def pairHolonomy (a : A.core.retained.orientation.StartFlag) : Bool :=
  (A.core.retained.orientation.startPairing A.subdivisionReducedRaw).edgeHolonomy a

private theorem pairedWidth (a : A.core.retained.orientation.StartFlag) :
    A.core.openLength (A.pairedStart a) = A.core.openLength a :=
  A.core.partialTransport.extractedWidth_partner A.core.partialHistory.isSuppression
    A.subdivisionRaw A.subdivisionReducedRaw a

private theorem coreLevel_r2 (f : A.core.pruning.core.Flag) :
    A.core.coreFlagLevel (A.core.pruning.core.map.r2 f) = A.core.coreFlagLevel f := by
  exact congrArg (A.core.pruning.transport.traceVertexLevel A.core.pruning.compatible)
    (Quotient.sound (A.core.pruning.core.map.vertexSetoid.symm
      (A.core.pruning.core.map.vertex_r2 f)))

private def intervalIso :=
  A.core.partialTransport.intervalFlagIso A.core.partialHistory.isSuppression.firstReturnCompatible
    A.core.partialHistory.isSuppression.everyStartArrives A.subdivisionRaw

private theorem intervalLevel (x : EdgeSubdivisionSlots A.core.partialTransport.returnWidth)
    (b : Bool) :
    (A.core.coreFlagLevel (A.intervalIso.equiv (x, b))).val =
      (A.core.openLevelWord x.1).extend (x.2.val + b.toNat) := by
  rcases x with ⟨a, i⟩
  rw [A.core.openLevelWord_extend_endpoint a i.val i.isLt b]
  unfold intervalIso
  cases b
  · rw [A.core.partialTransport.intervalFlagIso_start, A.core.partialTransport.sideIntervalChart_apply]
    rfl
  · rw [A.core.partialTransport.intervalFlagIso_end, A.core.partialTransport.sideIntervalChart_apply]
    rfl

/-- Use a segment and its endpoint role to cover every vertex of a paired
chain, including the terminal vertex. -/
private theorem pairedHeight (a : A.core.retained.orientation.StartFlag) (i : ℕ)
    (hi : i ≤ A.core.openLength a) :
    (A.core.openLevelWord (A.pairedStart a)).extend
        (if A.pairHolonomy a then A.core.openLength a - i else i) =
      (A.core.openLevelWord a).extend i := by
  let t := A.core.partialTransport
  let ht := A.core.partialHistory.isSuppression
  let R := t.intervalPairing ht.firstReturnCompatible ht.everyStartArrives A.subdivisionRaw
  let P := A.core.retained.orientation.startPairing A.subdivisionReducedRaw
  let hw := t.extractedWidth_partner ht A.subdivisionRaw A.subdivisionReducedRaw
  have across (x : EdgeSubdivisionSlots t.returnWidth) (b : Bool) :
      R.across (x, b) =
        (P.edgeSubdivisionMate t.returnWidth hw x, Bool.xor b (P.edgeHolonomy x.1)) := by
    have hR : R = P.edgeSubdivisionPairing t.returnWidth hw R.transpose :=
      (t.extractedPairing_eq ht A.subdivisionRaw A.subdivisionReducedRaw).symm
    exact (congrArg (fun Q : SignedPairing (EdgeSubdivisionSlots t.returnWidth) =>
      (Q.across (x, b) : EdgeSubdivisionSlots t.returnWidth × Bool)) hR).trans
        (P.edgeSubdivisionPairing_across _ _ _
          (t.extractedSigns ht A.subdivisionRaw A.subdivisionReducedRaw) x b)
  have atSlot (k : Fin (A.core.openLength a)) (b : Bool) :
      (A.core.openLevelWord (A.pairedStart a)).extend
          (if A.pairHolonomy a then A.core.openLength a - (k.val + b.toNat) else k.val + b.toNat) =
        (A.core.openLevelWord a).extend (k.val + b.toNat) := by
    let x : EdgeSubdivisionSlots t.returnWidth := ⟨a, k⟩
    have h := A.intervalIso.map2 (x, b)
    change A.intervalIso.equiv (R.across (x, b)) = _ at h
    have h := congrArg (fun f => (A.core.coreFlagLevel f).val) h
    rw [across, A.coreLevel_r2, A.intervalLevel, A.intervalLevel] at h
    change (A.core.openLevelWord (A.pairedStart a)).extend
      ((if A.pairHolonomy a then A.core.openLength a - 1 - k.val else k.val) +
        (Bool.xor b (A.pairHolonomy a)).toNat) = _ at h
    rw [← h]
    congr 1
    have hk := k.isLt
    cases b <;> cases A.pairHolonomy a <;> simp <;> omega
  by_cases hlt : i < A.core.openLength a
  · exact atSlot ⟨i, hlt⟩ false
  · have hp := t.returnWidth_pos a
    change 0 < A.core.openLength a at hp
    have he : A.core.openLength a - 1 + 1 = i := by omega
    simpa only [Bool.toNat_true, he] using atSlot ⟨A.core.openLength a - 1, by omega⟩ true

private theorem normalizedStart_strip (f : A.core.retained.Flag) :
    A.core.retained.orientation.normalizedStart (A.core.retained.map.r2 f) =
      A.pairedStart (A.core.retained.orientation.normalizedStart f) :=
  congrArg Prod.fst
    ((A.core.retained.orientation.literalStartPairingFlagIso A.subdivisionReducedRaw).map2 f)

private theorem coreLength_r0 (f : A.core.retained.Flag) :
    A.core.outwardChainLength (A.core.retained.map.r0 f) = A.core.outwardChainLength f := by
  change A.core.openLength
    (A.core.retained.orientation.normalizedStart (A.core.retained.map.r0 f)) = _
  rw [A.core.retained.orientation.normalizedStart_r0]

private theorem coreLength_r2 (f : A.core.retained.Flag) :
    A.core.outwardChainLength (A.core.retained.map.r2 f) = A.core.outwardChainLength f := by
  change A.core.openLength
    (A.core.retained.orientation.normalizedStart (A.core.retained.map.r2 f)) = _
  rw [A.normalizedStart_strip]
  exact A.pairedWidth _

private theorem coreWord_extend (f : A.core.retained.Flag) (i : ℕ)
    (hi : i ≤ A.core.outwardChainLength f) :
    (A.core.outwardChainWord f).extend i =
      (A.core.openLevelWord (A.core.retained.orientation.normalizedStart f)).extend
        (if A.core.retained.orientation.endpoint f then A.core.outwardChainLength f - i else i) := by
  cases hf : A.core.retained.orientation.endpoint f with
  | false => simp only [TraceRetainedMarkedCore.outwardChainWord, hf, Bool.false_eq_true, if_false]
  | true =>
      simp only [TraceRetainedMarkedCore.outwardChainWord, hf, if_true]
      exact TraceRetainedMarkedCore.reverseLevelWord_extend _ i hi

private theorem coreWord_r0 (f : A.core.retained.Flag) (i : ℕ)
    (hi : i ≤ A.core.outwardChainLength f) :
    (A.core.outwardChainWord (A.core.retained.map.r0 f)).extend i =
      (A.core.outwardChainWord f).extend (A.core.outwardChainLength f - i) := by
  rw [A.coreWord_extend _ i (by rw [A.coreLength_r0]; exact hi),
    A.coreWord_extend _ _ (Nat.sub_le _ _), A.coreLength_r0,
    A.core.retained.orientation.normalizedStart_r0, A.core.retained.orientation.along]
  cases hf : A.core.retained.orientation.endpoint f <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true]
  congr 1
  omega

private theorem coreWord_r2 (f : A.core.retained.Flag) (i : ℕ)
    (hi : i ≤ A.core.outwardChainLength f) :
    (A.core.outwardChainWord (A.core.retained.map.r2 f)).extend i =
      (A.core.outwardChainWord f).extend i := by
  let O := A.core.retained.orientation
  let M := A.core.retained.map
  let a := O.normalizedStart f
  let L := A.core.openLength a
  have hrole : O.endpoint (M.r2 f) = Bool.xor (O.endpoint f) (A.pairHolonomy a) := by
    let P := O.startPairing A.subdivisionReducedRaw
    have h := congrArg Prod.snd ((O.literalStartPairingFlagIso A.subdivisionReducedRaw).map2 f)
    change O.endpoint (M.r2 f) =
      Bool.xor (Bool.xor (O.endpoint f) (P.transpose a)) (P.transpose (P.partner a)) at h
    simpa only [Bool.xor_assoc, pairHolonomy, SignedPairing.edgeHolonomy] using h
  rw [A.coreWord_extend _ i (by rwa [A.coreLength_r2]), A.coreWord_extend _ i hi,
    A.coreLength_r2, A.normalizedStart_strip, hrole]
  change (A.core.openLevelWord (A.pairedStart a)).extend
    (if Bool.xor (O.endpoint f) (A.pairHolonomy a) then L - i else i) =
      (A.core.openLevelWord a).extend (if O.endpoint f then L - i else i)
  refine (congrArg (A.core.openLevelWord (A.pairedStart a)).extend ?_).trans
    (A.pairedHeight a _ (by split <;> omega))
  change i ≤ L at hi
  cases O.endpoint f <;> cases A.pairHolonomy a <;> simp <;> omega

theorem outwardLength_bool (d : (representative q).map.Halfedge) (b : Bool) :
    A.outwardLength (d, b) = A.outwardLength (d, false) := by
  cases b with
  | false => rfl
  | true =>
      have h := A.coreLength_r2 (A.pullFlag (d, false))
      rw [← A.pullFlag_r2] at h
      exact h

theorem outwardWord_extend_bool (d : (representative q).map.Halfedge) (b : Bool) (i : ℕ)
    (hi : i ≤ A.outwardLength (d, false)) :
    (A.outwardWord (d, b)).extend i = (A.outwardWord (d, false)).extend i := by
  cases b with
  | false => rfl
  | true =>
      have h := A.coreWord_r2 (A.pullFlag (d, false)) i hi
      rw [← A.pullFlag_r2] at h
      exact h

theorem outwardLength_partner (d : (representative q).map.Halfedge) (b : Bool) :
    A.outwardLength ((presentation q).partner d, b) = A.outwardLength (d, false) := by
  have h := A.coreLength_r0 (A.pullFlag (d, false))
  rw [← A.pullFlag_r0] at h
  change A.outwardLength ((presentation q).partner d, Bool.xor false ((presentation q).twist d)) =
    A.outwardLength (d, false) at h
  rw [Bool.false_xor] at h
  exact (A.outwardLength_bool _ b).trans ((A.outwardLength_bool _ _).symm.trans h)

theorem outwardWord_extend_partner (d : (representative q).map.Halfedge) (b : Bool) (i : ℕ)
    (hi : i ≤ A.outwardLength (d, false)) :
    (A.outwardWord ((presentation q).partner d, b)).extend i =
      (A.outwardWord (d, false)).extend (A.outwardLength (d, false) - i) := by
  have h := A.coreWord_r0 (A.pullFlag (d, false)) i hi
  rw [← A.pullFlag_r0] at h
  change (A.outwardWord ((presentation q).partner d,
      Bool.xor false ((presentation q).twist d))).extend i = _ at h
  rw [Bool.false_xor] at h
  have hip : i ≤ A.outwardLength ((presentation q).partner d, false) := by
    rw [A.outwardLength_partner]
    exact hi
  exact (A.outwardWord_extend_bool _ b i hip).trans
    ((A.outwardWord_extend_bool _ _ i hip).symm.trans h)

theorem wordPlan_dartLength (d : (representative q).map.Halfedge) (b : Bool) :
    A.wordPlan.dartLength d = A.outwardLength (d, b) := by
  obtain ⟨⟨e, c⟩, hd⟩ := (presentation q).pairEndpoint_surjective d
  change (presentation q).pairEndpoint e c = d at hd
  subst d
  cases c with
  | false =>
      simp only [EdgeSubdivisionColors.Plan.dartLength,
        VertexPresentation.Data.pairOfDart_pairEndpoint, A.wordPlan_length]
      exact (A.outwardLength_bool _ b).symm
  | true =>
      simp only [EdgeSubdivisionColors.Plan.dartLength,
        VertexPresentation.Data.pairOfDart_pairEndpoint, A.wordPlan_length]
      simpa only [VertexPresentation.Data.partner_pairEndpoint, Bool.not_false] using
        (A.outwardLength_partner ((presentation q).pairEndpoint e false) b).symm

theorem wordPlan_dartHeight_eq_outwardWord (d : (representative q).map.Halfedge) (b : Bool) (i : ℕ)
    (hi : i ≤ A.wordPlan.dartLength d) :
    A.wordPlan.dartHeight d i = (A.outwardWord (d, b)).extend i := by
  obtain ⟨⟨e, c⟩, hd⟩ := (presentation q).pairEndpoint_surjective d
  change (presentation q).pairEndpoint e c = d at hd
  subst d
  have hie : i ≤ A.outwardLength ((presentation q).pairEndpoint e false, false) := by
    simpa only [EdgeSubdivisionColors.Plan.dartLength,
      VertexPresentation.Data.pairOfDart_pairEndpoint, A.wordPlan_length] using hi
  cases c with
  | false =>
      simp only [EdgeSubdivisionColors.Plan.dartHeight,
        A.wordPlan.endpointBit_pairEndpoint, Bool.false_eq_true, if_false]
      rw [VertexPresentation.Data.pairOfDart_pairEndpoint]
      change (A.outwardWord ((presentation q).pairEndpoint e false, false)).extend i = _
      exact (A.outwardWord_extend_bool _ b i hie).symm
  | true =>
      simp only [EdgeSubdivisionColors.Plan.dartHeight,
        A.wordPlan.endpointBit_pairEndpoint, if_true]
      rw [VertexPresentation.Data.pairOfDart_pairEndpoint]
      simp only [EdgeSubdivisionColors.Plan.dartLength,
        VertexPresentation.Data.pairOfDart_pairEndpoint, A.wordPlan_length]
      change (A.outwardWord ((presentation q).pairEndpoint e false, false)).extend
        (A.outwardLength ((presentation q).pairEndpoint e false, false) - i) = _
      have hp := A.outwardWord_extend_partner ((presentation q).pairEndpoint e false) b i hie
      have he : (presentation q).partner ((presentation q).pairEndpoint e false) =
          (presentation q).pairEndpoint e true :=
        (presentation q).partner_pairEndpoint e false
      exact hp.symm.trans (congrArg (fun d => (A.outwardWord (d, b)).extend i) he)

end
end GinibreProducts.Ribbon.TraceRetainedClassFibre.PresentedMatching
