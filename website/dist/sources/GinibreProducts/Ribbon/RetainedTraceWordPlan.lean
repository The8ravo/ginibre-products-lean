import GinibreProducts.Ribbon.RetainedTraceSideCharts
import GinibreProducts.Ribbon.EdgeSubdivisionEndpointColors
import GinibreProducts.Ribbon.SuppressionSubdivisionExtraction

/-!
# The independent edge words of an actual positive matching

One actual outward chain is selected per paired edge.  The same suppression
history forces the other raw-side word and the reversed word at the other
graph endpoint.  Consequently the independent subdivision recovers every
original chain height and every individual retained raw endpoint sign.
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

private def originalRaw : RawEndpointColoring (traceFlagMap K n A.original.val.val.val) :=
  (traceSignedPairing K n A.original.val.val.val).rawColoring (traceNext K n)

private def prunedRaw : RawEndpointColoring A.core.pruning.core.map :=
  A.core.pruning.transport.restrictRaw A.originalRaw

/-- This auxiliary core coloring only names the strip algebra. Its signs
are not substituted for the original individual trace signs. -/
private def auxiliaryRaw : RawEndpointColoring (presentation q).flagMap where
  raw f := A.wordPlan.endpointBit f.1
  along f := A.wordPlan.endpointBit_partner f.1
  strip _ := rfl

private def reducedRaw : RawEndpointColoring A.core.retained.map where
  raw f := A.auxiliaryRaw.raw (A.coreIso.equiv f)
  along f := by rw [A.coreIso.map0, A.auxiliaryRaw.along]
  strip f := by rw [A.coreIso.map2, A.auxiliaryRaw.strip]

private def pairedStart (a : A.core.retained.orientation.StartFlag) :
    A.core.retained.orientation.StartFlag :=
  (A.core.retained.orientation.startPairing A.reducedRaw).partner a

private def pairHolonomy (a : A.core.retained.orientation.StartFlag) : Bool :=
  (A.core.retained.orientation.startPairing A.reducedRaw).edgeHolonomy a

private theorem pairHolonomy_eq (a : A.core.retained.orientation.StartFlag) :
    A.pairHolonomy a = A.core.retained.orientation.endpoint (A.core.retained.map.r2 a.val) := by
  unfold pairHolonomy SignedPairing.edgeHolonomy
  rw [FaceOrientation.startPairing_transpose, FaceOrientation.startPairing_transpose,
    FaceOrientation.startPairing_partner_val]
  cases he : A.core.retained.orientation.endpoint (A.core.retained.map.r2 a.val) with
  | false =>
      rw [InvolutionPairColoring.start_of_false _ _ he, A.reducedRaw.strip]
      cases A.reducedRaw.raw a.val <;> rfl
  | true =>
      rw [InvolutionPairColoring.start_of_true _ _ he, A.reducedRaw.along,
        A.reducedRaw.strip]
      cases A.reducedRaw.raw a.val <;> rfl

private theorem pairedWidth (a : A.core.retained.orientation.StartFlag) :
    A.core.openLength (A.pairedStart a) = A.core.openLength a :=
  A.core.partialTransport.extractedWidth_partner A.core.partialHistory.isSuppression
    A.prunedRaw A.reducedRaw a

private theorem coreLevel_r2 (f : A.core.pruning.core.Flag) :
    A.core.coreFlagLevel (A.core.pruning.core.map.r2 f) = A.core.coreFlagLevel f := by
  exact congrArg (A.core.pruning.transport.traceVertexLevel A.core.pruning.compatible)
    (Quotient.sound (A.core.pruning.core.map.vertexSetoid.symm
      (A.core.pruning.core.map.vertex_r2 f)))

private theorem reducedLevel_r2 (f : A.core.retained.Flag) :
    A.core.retainedVertexLevel
        (Quotient.mk A.core.retained.map.vertexSetoid (A.core.retained.map.r2 f)) =
      A.core.retainedVertexLevel (Quotient.mk A.core.retained.map.vertexSetoid f) :=
  congrArg A.core.retainedVertexLevel
    (Quotient.sound (A.core.retained.map.vertexSetoid.symm (A.core.retained.map.vertex_r2 f)))

private def intervalIso :=
  A.core.partialTransport.intervalFlagIso A.core.partialHistory.isSuppression.firstReturnCompatible
    A.core.partialHistory.isSuppression.everyStartArrives A.prunedRaw

private theorem intervalLevel_start (a : A.core.retained.orientation.StartFlag)
    (i : Fin (A.core.openLength a)) :
    (A.core.coreFlagLevel (A.intervalIso.equiv (⟨a, i⟩, false))).val =
      (A.core.openLevelWord a).extend i.val := by
  unfold intervalIso
  rw [A.core.partialTransport.intervalFlagIso_start,
    A.core.partialTransport.sideIntervalChart_apply]
  exact (A.core.openLevelWord_extend a i.val (Nat.le_of_lt i.isLt)).symm

private theorem intervalLevel_end (a : A.core.retained.orientation.StartFlag)
    (i : Fin (A.core.openLength a)) :
    (A.core.coreFlagLevel (A.intervalIso.equiv (⟨a, i⟩, true))).val =
      (A.core.openLevelWord a).extend (i.val + 1) := by
  unfold intervalIso
  rw [A.core.partialTransport.intervalFlagIso_end,
    A.core.partialTransport.sideIntervalChart_apply]
  calc
    _ = (A.core.coreFlagLevel (A.core.openStart a (i.val + 1)).val).val := by
      rw [A.core.openStart_succ]
      exact (congrArg Fin.val (A.core.coreFlagLevel_boundaryStep (A.core.openStart a i.val))).symm
    _ = _ := (A.core.openLevelWord_extend a (i.val + 1) (by have := i.isLt; omega)).symm

private theorem pairedHeight (a : A.core.retained.orientation.StartFlag) (i : ℕ)
    (hi : i ≤ A.core.openLength a) :
    (A.core.openLevelWord (A.pairedStart a)).extend
        (if A.pairHolonomy a then A.core.openLength a - i else i) =
      (A.core.openLevelWord a).extend i := by
  by_cases hend : i = A.core.openLength a
  · subst i
    rw [Word.extend_last, A.core.openLevelWord_last]
    cases hb : A.pairHolonomy a with
    | false =>
        simp only [Bool.false_eq_true, if_false]
        have hp := A.pairedWidth a
        rw [← hp, Word.extend_last, A.core.openLevelWord_last]
        have he : A.core.retained.orientation.endpoint (A.core.retained.map.r2 a.val) = false :=
          (A.pairHolonomy_eq a).symm.trans hb
        have hv : (A.pairedStart a).val = A.core.retained.map.r2 a.val := by
          change InvolutionPairColoring.start A.core.retained.map.r0
            A.core.retained.orientation.endpoint (A.core.retained.map.r2 a.val) = _
          exact InvolutionPairColoring.start_of_false _ _ he
        rw [hv, A.core.retained.map.commute02]
        exact congrArg Fin.val (A.reducedLevel_r2 (A.core.retained.map.r0 a.val))
    | true =>
        simp only [if_true, Nat.sub_self, Word.extend_zero, A.core.openLevelWord_zero]
        have he : A.core.retained.orientation.endpoint (A.core.retained.map.r2 a.val) = true :=
          (A.pairHolonomy_eq a).symm.trans hb
        have hv : (A.pairedStart a).val =
            A.core.retained.map.r0 (A.core.retained.map.r2 a.val) := by
          change InvolutionPairColoring.start A.core.retained.map.r0
            A.core.retained.orientation.endpoint (A.core.retained.map.r2 a.val) = _
          exact InvolutionPairColoring.start_of_true _ _ he
        rw [hv, A.core.retained.map.commute02]
        exact congrArg Fin.val (A.reducedLevel_r2 (A.core.retained.map.r0 a.val))
  · have hlt : i < A.core.openLength a := by omega
    have hmate : i < A.core.openLength (A.pairedStart a) := by
      rw [A.pairedWidth]
      exact hlt
    have ha := (A.core.partialTransport.intervalEndpointAlgebra A.core.partialHistory.isSuppression
      A.prunedRaw A.reducedRaw).across_initial a i hlt hmate
    have hl := congrArg (fun f => (A.core.coreFlagLevel (A.intervalIso.equiv f)).val) ha
    change (A.core.coreFlagLevel (A.intervalIso.equiv
      (((A.core.partialTransport.intervalPairing A.core.partialHistory.isSuppression.firstReturnCompatible
        A.core.partialHistory.isSuppression.everyStartArrives A.prunedRaw).flagMap
          (edgeSubdivisionNext A.core.partialTransport.returnWidth
            A.core.partialTransport.returnWidth_pos A.core.retained.orientation.boundaryStep)).r2
              (⟨a, ⟨i, hlt⟩⟩, false)))).val = _ at hl
    rw [A.intervalIso.map2, A.coreLevel_r2, A.intervalLevel_start] at hl
    cases hb : A.pairHolonomy a with
    | false =>
        have hb' : (A.core.retained.orientation.startPairing A.reducedRaw).edgeHolonomy a = false := hb
        simp only [hb', Bool.false_eq_true, if_false] at hl
        simp only [Bool.false_eq_true, if_false]
        rw [A.intervalLevel_start] at hl
        exact hl.symm
    | true =>
        have hb' : (A.core.retained.orientation.startPairing A.reducedRaw).edgeHolonomy a = true := hb
        simp only [hb', if_true] at hl
        simp only [if_true]
        rw [A.intervalLevel_end] at hl
        have he : A.core.openLength (A.pairedStart a) - 1 - i + 1 =
            A.core.openLength a - i := by rw [A.pairedWidth]; omega
        change (A.core.openLevelWord a).extend i =
          (A.core.openLevelWord (A.pairedStart a)).extend
            (A.core.openLength (A.pairedStart a) - 1 - i + 1) at hl
        exact (congrArg (fun j => (A.core.openLevelWord (A.pairedStart a)).extend j)
          he.symm).trans hl.symm

private theorem normalizedStart_strip (f : A.core.retained.Flag) :
    A.core.retained.orientation.normalizedStart (A.core.retained.map.r2 f) =
      A.pairedStart (A.core.retained.orientation.normalizedStart f) := by
  apply Subtype.ext
  change InvolutionPairColoring.start A.core.retained.map.r0 A.core.retained.orientation.endpoint
      (A.core.retained.map.r2 f) =
    InvolutionPairColoring.start A.core.retained.map.r0 A.core.retained.orientation.endpoint
      (A.core.retained.map.r2 (InvolutionPairColoring.start A.core.retained.map.r0
        A.core.retained.orientation.endpoint f))
  cases hf : A.core.retained.orientation.endpoint f with
  | false => rw [InvolutionPairColoring.start_of_false _ _ hf]
  | true =>
      rw [InvolutionPairColoring.start_of_true _ _ hf, ← A.core.retained.map.commute02]
      exact (InvolutionPairColoring.start_flip _ A.core.retained.map.involutive0 _
        A.core.retained.orientation.along (A.core.retained.map.r2 f)).symm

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

private theorem coreWord_strip_start (a : A.core.retained.orientation.StartFlag) (i : ℕ)
    (hi : i ≤ A.core.openLength a) :
    (A.core.outwardChainWord (A.core.retained.map.r2 a.val)).extend i =
      (A.core.outwardChainWord a.val).extend i := by
  have hp := A.pairedHeight a i hi
  rw [A.coreWord_extend _ i (by
      rw [A.coreLength_r2]
      simpa only [TraceRetainedMarkedCore.outwardChainLength,
        A.core.retained.orientation.normalizedStart_start] using hi),
    A.coreWord_extend _ i (by
      simpa only [TraceRetainedMarkedCore.outwardChainLength,
        A.core.retained.orientation.normalizedStart_start] using hi)]
  rw [A.core.retained.orientation.normalizedStart_start, A.normalizedStart_strip,
    A.core.retained.orientation.normalizedStart_start]
  rw [← A.pairHolonomy_eq]
  change (A.core.openLevelWord (A.pairedStart a)).extend
    (if A.pairHolonomy a then A.core.openLength
      (A.core.retained.orientation.normalizedStart (A.core.retained.map.r2 a.val)) - i else i) = _
  rw [A.normalizedStart_strip, A.core.retained.orientation.normalizedStart_start]
  simp only [a.property, Bool.false_eq_true, if_false]
  have hidx := congrArg (fun L : ℕ => if A.pairHolonomy a then L - i else i) (A.pairedWidth a)
  exact (congrArg (fun j => (A.core.openLevelWord (A.pairedStart a)).extend j) hidx).trans hp

private theorem coreWord_r2 (f : A.core.retained.Flag) (i : ℕ)
    (hi : i ≤ A.core.outwardChainLength f) :
    (A.core.outwardChainWord (A.core.retained.map.r2 f)).extend i =
      (A.core.outwardChainWord f).extend i := by
  cases hf : A.core.retained.orientation.endpoint f with
  | false =>
      let a : A.core.retained.orientation.StartFlag := ⟨f, hf⟩
      apply A.coreWord_strip_start a i
      have ha : A.core.retained.orientation.normalizedStart f = a :=
        Subtype.ext (InvolutionPairColoring.start_of_false _ _ hf)
      simpa only [TraceRetainedMarkedCore.outwardChainLength, ha] using hi
  | true =>
      let a : A.core.retained.orientation.StartFlag :=
        ⟨A.core.retained.map.r0 f, by rw [A.core.retained.orientation.along, hf]; rfl⟩
      have haf : A.core.retained.map.r0 a.val = f := A.core.retained.map.involutive0 f
      have hia : i ≤ A.core.outwardChainLength a.val := by
        change i ≤ A.core.outwardChainLength (A.core.retained.map.r0 f)
        rw [A.coreLength_r0]
        exact hi
      have hflag : A.core.retained.map.r0 (A.core.retained.map.r2 a.val) =
          A.core.retained.map.r2 f :=
        (A.core.retained.map.commute02 a.val).trans (congrArg A.core.retained.map.r2 haf)
      calc
        _ = (A.core.outwardChainWord
            (A.core.retained.map.r0 (A.core.retained.map.r2 a.val))).extend i :=
          congrArg (fun g => (A.core.outwardChainWord g).extend i) hflag.symm
        _ = (A.core.outwardChainWord (A.core.retained.map.r2 a.val)).extend
            (A.core.outwardChainLength (A.core.retained.map.r2 a.val) - i) :=
          A.coreWord_r0 _ i (by rw [A.coreLength_r2]; exact hia)
        _ = (A.core.outwardChainWord a.val).extend (A.core.outwardChainLength a.val - i) := by
          have hidx := congrArg (fun L : ℕ => L - i) (A.coreLength_r2 a.val)
          exact (congrArg
            (fun j => (A.core.outwardChainWord (A.core.retained.map.r2 a.val)).extend j)
              hidx).trans (A.coreWord_strip_start a _ (by
                simpa only [TraceRetainedMarkedCore.outwardChainLength,
                  A.core.retained.orientation.normalizedStart_start] using
                    (Nat.sub_le (A.core.outwardChainLength a.val) i)))
        _ = (A.core.outwardChainWord (A.core.retained.map.r0 a.val)).extend i :=
          (A.coreWord_r0 a.val i hia).symm
        _ = _ := by rw [haf]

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

private theorem traceRaw_eq_levels (f : MixedTraceSlots K n × Bool) :
    A.originalRaw.raw f =
      decide (traceFlagLevelNat K n A.original.val.val.val
        ((traceFlagMap K n A.original.val.val.val).r0 f) <
          traceFlagLevelNat K n A.original.val.val.val f) := by
  rcases f with ⟨a, b⟩
  change Bool.xor b (traceTranspose K n a) =
    decide ((slotColor K n a).val + Bool.toNat (Bool.xor (!b) (traceTranspose K n a)) <
      (slotColor K n a).val + Bool.toNat (Bool.xor b (traceTranspose K n a)))
  cases b <;> cases traceTranspose K n a <;> simp

private theorem prunedRaw_eq_levels (f : A.core.pruning.core.Flag) :
    A.prunedRaw.raw f =
      decide ((A.core.coreFlagLevel (A.core.pruning.core.map.r0 f)).val <
        (A.core.coreFlagLevel f).val) := by
  change A.originalRaw.raw (A.core.pruning.transport.inclusion f) =
    decide ((A.core.pruning.transport.traceVertexLevel A.core.pruning.compatible
      (Quotient.mk _ (A.core.pruning.core.map.r0 f))).val <
        (A.core.pruning.transport.traceVertexLevel A.core.pruning.compatible
          (Quotient.mk _ f)).val)
  rw [A.core.pruning.transport.traceVertexLevel_mk,
    A.core.pruning.transport.traceVertexLevel_mk, A.core.pruning.transport.along]
  exact A.traceRaw_eq_levels (A.core.pruning.transport.inclusion f)

/-- The original individual raw sign is recovered from the actual outward
word at that same retained flag. -/
theorem originalRaw_eq_outwardWord (f : (presentation q).Flag) :
    ((traceSignedPairing K n A.original.val.val.val).rawColoring (traceNext K n)).raw
        (A.originalFlag f) =
      decide ((A.outwardWord f).extend 1 < (A.outwardWord f).extend 0) := by
  change A.prunedRaw.raw (A.core.partialTransport.inclusion (A.pullFlag f)) =
    decide ((A.core.outwardChainWord (A.pullFlag f)).extend 1 <
      (A.core.outwardChainWord (A.pullFlag f)).extend 0)
  rw [A.prunedRaw_eq_levels, A.core.outwardChainWord_one, Word.extend_zero,
    A.core.outwardChainWord_zero, A.core.retainedVertexLevel_mk]

/-- Every inserted raw endpoint equals the individual original raw role,
including either Boolean flag and either graph endpoint. -/
theorem wordPlan_raw_endpoint
    (O : FaceOrientation (presentation q).flagMap)
    (S : RawEndpointColoring (presentation q).flagMap)
    (d : (representative q).map.Halfedge) (b : Bool) :
    (A.wordPlan.levelData O S).rawColoring.raw (A.wordPlan.endpointEmbedding O S (d, b)) =
      ((traceSignedPairing K n A.original.val.val.val).rawColoring (traceNext K n)).raw
        (A.originalFlag (d, b)) := by
  rw [A.wordPlan.raw_eq_outwardSign O S]
  unfold EdgeSubdivisionColors.Plan.outwardSign
  have hpos : 0 < A.wordPlan.dartLength d := A.wordPlan.positive _
  rw [A.wordPlan_dartHeight_eq_outwardWord d b 1 hpos,
    A.wordPlan_dartHeight_eq_outwardWord d b 0 (Nat.zero_le _),
    ← A.originalRaw_eq_outwardWord (d, b)]

theorem wordPlan_endpoint_level
    (O : FaceOrientation (presentation q).flagMap)
    (S : RawEndpointColoring (presentation q).flagMap)
    (f : (presentation q).Flag) :
    (A.wordPlan.levelData O S).level
        (Quotient.mk (A.wordPlan.subdivision O S).map.vertexSetoid
          (A.wordPlan.endpointEmbedding O S f)) =
      A.core.retainedVertexLevel
        (Quotient.mk A.core.retained.map.vertexSetoid (A.pullFlag f)) := by
  rw [A.wordPlan.levelData_endpoint O S]
  exact (A.retainedVertexLevel_pullFlag f).symm

end
end GinibreProducts.Ribbon.TraceRetainedClassFibre.PresentedMatching
