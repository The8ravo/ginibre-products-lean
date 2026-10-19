import GinibreProducts.Ribbon.RetainedTraceContours
import GinibreProducts.Ribbon.RetainedTracePacket

set_option autoImplicit false

namespace GinibreProducts.Ribbon.TraceRetainedClassFibre.PresentedMatching
noncomputable section
open TraceExpansion Series.TreeContour RibbonColoredContours RetainedTracePacket

variable {s K h : ℕ} [NeZero K] {n : Fin s → ℕ}
    {hs : 0 < s} {hK : 0 < K} {hn : ∀ j, 0 < n j} {hh : 0 < h}
    {q : ActualMapClass.RetainedMapIndex s h} (A : PresentedMatching hs hK hn hh q)

theorem planStartEquiv_mark (j : Fin s) :
    A.planStartEquiv ((RetainedTracePacket.frame hs hh q A.wordPlan).mark j) =
      (A.core.pruning.expandedPeak hn j).1 := by
  apply Subtype.ext
  change A.subdivisionIso.equiv (RetainedTracePacket.endpointEmbedding q A.wordPlan
    (markedPresentationMarks q j)) = (A.core.pruning.expandedPeak hn j).1.val
  rw [A.subdivisionIso_endpointEmbedding]
  have hmark : A.pullFlag (markedPresentationMarks q j) = A.core.marks j := by
    apply A.coreIso.equiv.injective
    rw [A.coreIso_pullFlag, A.coreIso_mark]
  rw [hmark, A.core.partialMarks]
  exact (A.core.pruning.retainedCornerFrame_mark hn j).symm

theorem planLabel_eq
    (a : (RetainedTracePacket.ribbon q A.wordPlan).orientation.StartFlag) :
    (RetainedTracePacket.frame hs hh q A.wordPlan).label a =
      A.core.pruning.transport.traceExpansionLabel (A.planStartEquiv a) := by
  let B := RetainedTracePacket.frame hs hh q A.wordPlan
  let j := B.label a
  have hab : (RetainedTracePacket.ribbon q A.wordPlan).map.faceSetoid
      a.val (B.mark j).val := by
    apply ((RetainedTracePacket.ribbon q A.wordPlan).orientation.face_iff_boundaryStep_sameCycle
      a (B.mark j)).mpr
    apply B.label_cycle
    exact (B.mark_label j).symm
  have hf := congrArg A.subdivisionIso.faceEquiv (Quotient.sound hab)
  have hl := congrArg A.core.pruning.transport.traceFaceLabel hf
  change A.core.pruning.transport.traceExpansionLabel (A.planStartEquiv a) =
    A.core.pruning.transport.traceExpansionLabel (A.planStartEquiv (B.mark j)) at hl
  rw [A.planStartEquiv_mark, A.core.pruning.expandedPeak_label hn j] at hl
  exact hl.symm

/-- Each chosen mark is the same original first-block peak occurrence,
transported through the literal gap-coordinate equivalence. -/
def planMarks : SignedPairing.OwnedBoundaryMarkChoices
    (fun a => (RetainedTracePacket.levels q A.wordPlan).residualLength a (A.planPeriods a))
    (RetainedTracePacket.levels q A.wordPlan).incomingPhase
    (fun a => a)
    (RetainedTracePacket.frame hs hh q A.wordPlan).mark := by
  intro j
  let x := A.planOriginalSlots.symm (A.core.pruning.expandedPeak hn j)
  refine ⟨x, ?_, ?_⟩
  · apply A.planStartEquiv.injective
    rw [A.planStartEquiv_mark]
    exact congrArg Sigma.fst
      (A.planOriginalSlots.apply_symm_apply (A.core.pruning.expandedPeak hn j))
  · have hp := A.planOriginalSlots_phase x
    rw [A.planOriginalSlots.apply_symm_apply] at hp
    exact hp.trans (A.core.pruning.expandedPeak_phase hn j)

def packet : RetainedTracePacket.Packet hs hh q (K := K) where
  plan := A.wordPlan
  forests :=
    { periods := A.planPeriods
      contours := A.planContours
      marks := A.planMarks }

@[simp] theorem packet_plan : A.packet.plan = A.wordPlan := rfl

theorem packet_mark_original (j : Fin s) :
    A.planOriginalSlots (A.packet.forests.marks j).val = A.core.pruning.expandedPeak hn j :=
  A.planOriginalSlots.apply_symm_apply _

end
end GinibreProducts.Ribbon.TraceRetainedClassFibre.PresentedMatching
