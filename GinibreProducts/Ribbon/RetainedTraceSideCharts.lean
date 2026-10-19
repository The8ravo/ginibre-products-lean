import GinibreProducts.Ribbon.RetainedTracePresentation
import GinibreProducts.Ribbon.RetainedTraceSuppressionWords
import GinibreProducts.Ribbon.MarkedFlagIsoUniqueness

set_option autoImplicit false

namespace GinibreProducts.Ribbon.TraceRetainedClassFibre.PresentedMatching
noncomputable section
open TraceExpansion ColorChain RetainedTracePacket

variable {s K h : ℕ} {n : Fin s → ℕ}
    {hs : 0 < s} {hK : 0 < K} {hn : ∀ j, 0 < n j} {hh : 0 < h}
    {q : ActualMapClass.RetainedMapIndex s h} (A : PresentedMatching hs hK hn hh q)

abbrev core : TraceRetainedMarkedCore K n A.original.val.val.val hK hn :=
  reduction hs hK hn hh A.original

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
  have hf := A.coreIso_endpoint (A.pullFlag f)
  rw [A.coreIso_pullFlag] at hf
  exact hf.symm

/-- This flag is still a literal occurrence of the original trace matching. -/
def originalFlag (f : (presentation q).Flag) :
    (traceFiniteOrientedRibbon K n A.original.val.val.val).Flag :=
  A.core.pruning.transport.inclusion (A.core.partialTransport.inclusion (A.pullFlag f))

theorem originalFlag_endpoint (f : (presentation q).Flag) :
    (traceFiniteOrientedRibbon K n A.original.val.val.val).orientation.endpoint
        (A.originalFlag f) = (markedPresentationOrientation q).endpoint f := by
  change (traceFiniteOrientedRibbon K n A.original.val.val.val).orientation.endpoint
    (A.core.pruning.transport.inclusion (A.core.partialTransport.inclusion (A.pullFlag f))) = _
  rw [← A.core.pruning.transport.orientation, ← A.core.partialTransport.orientation]
  exact A.pullFlag_endpoint f

theorem originalFlag_role (f : (presentation q).Flag) :
    (A.originalFlag f).2 = (markedPresentationOrientation q).endpoint f :=
  A.originalFlag_endpoint f

/-- The canonical vertex colours are the original retained vertex levels. -/
def vertexColors (v : (presentation q).RotationOrbit) : Fin (K + 1) :=
  A.core.retainedVertexLevel
    (A.coreIso.vertexEquiv.symm ((presentation q).vertexEquiv.symm v))

theorem retainedVertexLevel_pullFlag (f : (presentation q).Flag) :
    A.core.retainedVertexLevel
        (Quotient.mk A.core.retained.map.vertexSetoid (A.pullFlag f)) =
      A.vertexColors (Quotient.mk (presentation q).rotationSetoid f.1) := by
  have hv := A.coreIso.vertexEquiv_mk (A.pullFlag f)
  rw [A.coreIso_pullFlag] at hv
  have hp : (presentation q).vertexEquiv
      (Quotient.mk (presentation q).flagMap.vertexSetoid f) =
      Quotient.mk (presentation q).rotationSetoid f.1 := by
    rcases f with ⟨d, b⟩
    exact (presentation q).vertexEquiv_mk d b
  change A.core.retainedVertexLevel _ = A.core.retainedVertexLevel
    (A.coreIso.vertexEquiv.symm ((presentation q).vertexEquiv.symm _))
  rw [← hp, Equiv.symm_apply_apply, ← hv, Equiv.symm_apply_apply]

abbrev outwardLength (f : (presentation q).Flag) : ℕ :=
  A.core.outwardChainLength (A.pullFlag f)

theorem outwardLength_pos (f : (presentation q).Flag) : 0 < A.outwardLength f :=
  A.core.outwardChainLength_pos (A.pullFlag f)

/-- The direction may reverse: it is fixed by the actual raw endpoint role,
not by any assumed relation between a Boolean edge coordinate and a start. -/
def outwardWord (f : (presentation q).Flag) : Word K (A.outwardLength f) :=
  A.core.outwardChainWord (A.pullFlag f)

theorem outwardWord_unitSteps (f : (presentation q).Flag) :
    UnitSteps (A.outwardWord f).extend (A.outwardLength f) :=
  A.core.outwardChainWord_unitSteps (A.pullFlag f)

@[simp] theorem outwardWord_zero (f : (presentation q).Flag) :
    A.outwardWord f 0 =
      A.vertexColors (Quotient.mk (presentation q).rotationSetoid f.1) := by
  change A.core.outwardChainWord (A.pullFlag f) 0 = _
  rw [A.core.outwardChainWord_zero]
  exact A.retainedVertexLevel_pullFlag f

@[simp] theorem outwardWord_last (f : (presentation q).Flag) :
    A.outwardWord f (Fin.last (A.outwardLength f)) =
      A.vertexColors
        (Quotient.mk (presentation q).rotationSetoid ((presentation q).partner f.1)) := by
  change A.core.outwardChainWord (A.pullFlag f) _ = _
  rw [A.core.outwardChainWord_last, ← A.pullFlag_r0]
  exact A.retainedVertexLevel_pullFlag ((presentation q).flagMap.r0 f)

theorem outwardWord_one (f : (presentation q).Flag) :
    (A.outwardWord f).extend 1 =
      (A.core.coreFlagLevel (A.core.pruning.core.map.r0
        (A.core.partialTransport.inclusion (A.pullFlag f)))).val :=
  A.core.outwardChainWord_one (A.pullFlag f)

theorem outwardWord_penultimate (f : (presentation q).Flag) :
    (A.outwardWord f).extend (A.outwardLength f - 1) =
      (A.core.coreFlagLevel (A.core.pruning.core.map.r0
        (A.core.partialTransport.inclusion (A.core.retained.map.r0 (A.pullFlag f))))).val :=
  A.core.outwardChainWord_penultimate (A.pullFlag f)

theorem outwardWord_initial_down_iff (f : (presentation q).Flag) :
    (A.outwardWord f).extend 0 = (A.outwardWord f).extend 1 + 1 ↔
      (A.core.coreFlagLevel (A.core.partialTransport.inclusion (A.pullFlag f))).val =
        (A.core.coreFlagLevel (A.core.pruning.core.map.r0
          (A.core.partialTransport.inclusion (A.pullFlag f)))).val + 1 :=
  A.core.outwardChainWord_initial_down_iff (A.pullFlag f)

theorem outwardWord_final_up_iff (f : (presentation q).Flag) :
    (A.outwardWord f).extend (A.outwardLength f) =
        (A.outwardWord f).extend (A.outwardLength f - 1) + 1 ↔
      (A.core.coreFlagLevel
          (A.core.partialTransport.inclusion (A.core.retained.map.r0 (A.pullFlag f)))).val =
        (A.core.coreFlagLevel (A.core.pruning.core.map.r0
          (A.core.partialTransport.inclusion (A.core.retained.map.r0 (A.pullFlag f))))).val + 1 :=
  A.core.outwardChainWord_final_up_iff (A.pullFlag f)

theorem outwardWord_apply_false (f : (presentation q).Flag)
    (hf : (markedPresentationOrientation q).endpoint f = false)
    (i : Fin (A.outwardLength f + 1)) :
    A.outwardWord f i = A.core.coreFlagLevel
      (A.core.openStart (A.core.retained.orientation.normalizedStart (A.pullFlag f)) i.val).val :=
  A.core.outwardChainWord_apply_false (A.pullFlag f) ((A.pullFlag_endpoint f).trans hf) i

theorem outwardWord_apply_true (f : (presentation q).Flag)
    (hf : (markedPresentationOrientation q).endpoint f = true)
    (i : Fin (A.outwardLength f + 1)) :
    A.outwardWord f i = A.core.coreFlagLevel
      (A.core.openStart (A.core.retained.orientation.normalizedStart (A.pullFlag f))
        (A.outwardLength f - i.val)).val :=
  A.core.outwardChainWord_apply_true (A.pullFlag f) ((A.pullFlag_endpoint f).trans hf) i

def outwardUnitWord (f : (presentation q).Flag) :
    OpenChainBlocks.UnitWords K (A.outwardLength f) := A.core.outwardUnitWord (A.pullFlag f)

def outwardCode (f : (presentation q).Flag) :
    OpenChainBlocks.DirectCode K (A.outwardLength f) ⊕
      OpenChainBlocks.ExteriorCode K (A.outwardLength f) := A.core.outwardCode (A.pullFlag f)

theorem outwardCode_decode_color (f : (presentation q).Flag)
    (i : Fin (A.outwardLength f + 1)) :
    ((A.core.outwardBlockEquiv (A.pullFlag f)).symm (A.outwardCode f)).val i =
      A.outwardWord f i := A.core.outwardCode_decode_color (A.pullFlag f) i

end
end GinibreProducts.Ribbon.TraceRetainedClassFibre.PresentedMatching
