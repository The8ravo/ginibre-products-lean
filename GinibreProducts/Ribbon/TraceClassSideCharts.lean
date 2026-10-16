import GinibreProducts.Ribbon.TraceClassFibrePresentation
import GinibreProducts.Limits.ActualMapSideIncidence
import GinibreProducts.Ribbon.TraceSuppressionWords

/-!
# Literal side and endpoint charts on an original matching fibre

The marked core chart of a presented matching preserves the actual face
orientation because it preserves every moved raw mark.  Its side chart
therefore sends each original assigned peak side to its marked coordinate.
The inverse flag chart also gives outward chain words at arbitrary raw
graph flags; their direction is determined by the actual endpoint role.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.TracePositiveClassFibre.PresentedMatching
noncomputable section

open TraceExpansion ColorChain
open Limits.ActualModerateGraphSum

variable {s K h : ℕ} {n : Fin s → ℕ}
    {hs : 0 < s} {hK : 0 < K} {hn : ∀ j, 0 < n j} {hh : 0 < h}
    {q : ClassIndex s h} (A : PresentedMatching hs hK hn hh q)

abbrev core : TraceReducedCore K n A.original.val.val.val :=
  reduction hs hK hn hh A.original

/-- The chart is the unique marked chart already carried by this original
matching; no new chart or reduction is chosen. -/
def coreIso : FlagIso A.core.reduced.map (presentation q.2).flagMap := A.chart.val

@[simp] theorem coreIso_mark (j : Fin s) :
    A.coreIso.equiv (A.core.mark hK hn j) = markedPresentationMarks q.2 j :=
  A.chart.property j

theorem coreIso_endpoint (f : A.core.reduced.Flag) :
    (markedPresentationOrientation q.2).endpoint (A.coreIso.equiv f) =
      A.core.reduced.orientation.endpoint f :=
  markedPresentationOrientation_compat q.2 A.core.reduced.map A.core.reduced.orientation
    (A.core.mark hK hn) (A.core.everyFace_marked hK hn)
    (A.core.mark_endpoint hK hn) A.coreIso A.coreIso_mark f

theorem coreIso_faceLabel (r : A.core.reduced.map.Face) :
    (markedSideData q.2).faceLabels (A.coreIso.faceEquiv r) = A.core.faceLabel r := by
  induction r using Quotient.inductionOn with
  | h f =>
      obtain ⟨j, hj⟩ := A.core.everyFace_marked hK hn f
      have hr : (Quotient.mk A.core.reduced.map.faceSetoid f : A.core.reduced.map.Face) =
          Quotient.mk A.core.reduced.map.faceSetoid (A.core.mark hK hn j) :=
        Quotient.sound hj
      rw [hr, A.coreIso.faceEquiv_mk, A.coreIso_mark]
      exact ((markedSideData q.2).faceLabels_markedFace j).trans
        (A.core.mark_face hK hn j).symm

/-- The actual reduced sides, transported to the fixed class coordinates. -/
def sideSlots : A.core.reduced.map.Side ≃ Estimates.FaceSide (markedSideData q.2).d :=
  A.coreIso.sideEquiv.trans (markedSideData q.2).sideSlots

@[simp] theorem sideSlots_face (a : A.core.reduced.map.Side) :
    (A.sideSlots a).1 = A.core.faceLabel (A.core.reduced.map.sideFace a) := by
  change ((markedSideData q.2).sideSlots (A.coreIso.sideEquiv a)).1 = _
  rw [(markedSideData q.2).sideSlots_face, ← A.coreIso.sideFace_compat,
    A.coreIso_faceLabel]

theorem markedSide_eq_mk_mark (j : Fin s) :
    A.core.markedSide hK hn j =
      Quotient.mk A.core.reduced.map.sideSetoid (A.core.mark hK hn j) := by
  have hside := A.core.reduced.orientation.sideStartEquiv.symm_apply_apply
    (A.core.markedSide hK hn j)
  exact hside.symm

@[simp] theorem sideSlots_mark (j : Fin s) :
    A.sideSlots (A.core.markedSide hK hn j) = ⟨j, none⟩ := by
  rw [A.markedSide_eq_mk_mark]
  change (markedSideData q.2).sideSlots
    (A.coreIso.sideEquiv
      (Quotient.mk A.core.reduced.map.sideSetoid (A.core.mark hK hn j))) = _
  rw [A.coreIso.sideEquiv_mk, A.coreIso_mark]
  exact (markedSideData q.2).sideSlots_mark j

/-- The mark is the actual assigned reduced side of the original peak. -/
theorem assignedReducedSide_peak (j : Fin s) :
    A.sideSlots (A.core.pruning.transport.assignedReducedSide A.core.suppression
      (A.core.peakCorner hK hn j)) = ⟨j, none⟩ := A.sideSlots_mark j

theorem assignedReducedSide_face
    (c : (traceFlagMap K n A.original.val.val.val).Corner) :
    (A.sideSlots
      (A.core.pruning.transport.assignedReducedSide A.core.suppression c)).1 =
        traceFlagFaceLabel K n A.original.val.val.val
          ((traceFlagMap K n A.original.val.val.val).cornerFace c) := by
  have hf := A.core.pruning.transport.assignedReducedSide_face A.core.suppression c
  change A.core.reduced.map.sideFace
      (A.core.pruning.transport.assignedReducedSide A.core.suppression c) =
    A.core.faces ((traceFlagMap K n A.original.val.val.val).cornerFace c) at hf
  rw [A.sideSlots_face, hf]
  exact congrArg (traceFlagFaceLabel K n A.original.val.val.val)
    (A.core.faces.symm_apply_apply _)

/-- The side also keeps the exact original paired-edge support. -/
def sidePairEquiv : A.core.reduced.map.Side ≃ (presentation q.2).Pair × Bool :=
  A.coreIso.sideEquiv.trans (MarkedSideIncidence.sideEquiv (presentation q.2)).symm

theorem sidePairEquiv_edge (a : A.core.reduced.map.Side) :
    (presentation q.2).edgeEquiv
        (A.coreIso.edgeEquiv (A.core.reduced.map.sideEdge a)) =
      (A.sidePairEquiv a).1 := by
  let p := A.sidePairEquiv a
  have hp : MarkedSideIncidence.sideEquiv (presentation q.2) p =
      A.coreIso.sideEquiv a :=
    (MarkedSideIncidence.sideEquiv (presentation q.2)).apply_symm_apply _
  change (presentation q.2).edgeEquiv
    (A.coreIso.edgeEquiv (A.core.reduced.map.sideEdge a)) = p.1
  rw [A.coreIso.sideEdge_compat, ← hp]
  exact MarkedSideIncidence.sideEquiv_edge (presentation q.2) p

/-- An arbitrary canonical raw flag has one actual reduced inverse image. -/
def pullFlag (f : (presentation q.2).Flag) : A.core.reduced.Flag :=
  A.coreIso.equiv.symm f

@[simp] theorem coreIso_pullFlag (f : (presentation q.2).Flag) :
    A.coreIso.equiv (A.pullFlag f) = f := A.coreIso.equiv.apply_symm_apply f

@[simp] theorem pullFlag_r0 (f : (presentation q.2).Flag) :
    A.pullFlag ((presentation q.2).flagMap.r0 f) =
      A.core.reduced.map.r0 (A.pullFlag f) := A.coreIso.symm.map0 f

@[simp] theorem pullFlag_r1 (f : (presentation q.2).Flag) :
    A.pullFlag ((presentation q.2).flagMap.r1 f) =
      A.core.reduced.map.r1 (A.pullFlag f) := A.coreIso.symm.map1 f

@[simp] theorem pullFlag_r2 (f : (presentation q.2).Flag) :
    A.pullFlag ((presentation q.2).flagMap.r2 f) =
      A.core.reduced.map.r2 (A.pullFlag f) := A.coreIso.symm.map2 f

theorem pullFlag_endpoint (f : (presentation q.2).Flag) :
    A.core.reduced.orientation.endpoint (A.pullFlag f) =
      (markedPresentationOrientation q.2).endpoint f := by
  have hf := A.coreIso_endpoint (A.pullFlag f)
  rw [A.coreIso_pullFlag] at hf
  exact hf.symm

@[simp] theorem sidePairEquiv_mk_pairRep (e : (presentation q.2).Pair) (b : Bool) :
    A.sidePairEquiv
      (Quotient.mk A.core.reduced.map.sideSetoid
        (A.pullFlag ((presentation q.2).pairRep e, b))) = (e, b) := by
  change (MarkedSideIncidence.sideEquiv (presentation q.2)).symm
    (A.coreIso.sideEquiv (Quotient.mk A.core.reduced.map.sideSetoid
      (A.pullFlag ((presentation q.2).pairRep e, b)))) = _
  rw [A.coreIso.sideEquiv_mk, A.coreIso_pullFlag]
  exact (MarkedSideIncidence.sideEquiv (presentation q.2)).symm_apply_apply (e, b)

@[simp] theorem sideSlots_mk_pairRep (e : (presentation q.2).Pair) (b : Bool) :
    A.sideSlots
      (Quotient.mk A.core.reduced.map.sideSetoid
        (A.pullFlag ((presentation q.2).pairRep e, b))) =
      (markedSideData q.2).incidence.sides (e, b) := by
  change (markedSideData q.2).sideSlots
    (A.coreIso.sideEquiv (Quotient.mk A.core.reduced.map.sideSetoid
      (A.pullFlag ((presentation q.2).pairRep e, b)))) = _
  rw [A.coreIso.sideEquiv_mk, A.coreIso_pullFlag]
  rfl

theorem pullFlag_pairRep_edge (e : (presentation q.2).Pair) (b : Bool) :
    (presentation q.2).edgeEquiv (A.coreIso.edgeEquiv
      (Quotient.mk A.core.reduced.map.edgeSetoid
        (A.pullFlag ((presentation q.2).pairRep e, b)))) = e := by
  rw [A.coreIso.edgeEquiv_mk, A.coreIso_pullFlag]
  change (presentation q.2).pairOfDart ((presentation q.2).pairRep e) = e
  exact (presentation q.2).pairOfDart_pairRep e

/-- This flag is still a literal occurrence of the original trace matching. -/
def originalFlag (f : (presentation q.2).Flag) :
    (traceFiniteOrientedRibbon K n A.original.val.val.val).Flag :=
  A.core.pruning.transport.inclusion (A.core.suppression.inclusion (A.pullFlag f))

theorem originalFlag_endpoint (f : (presentation q.2).Flag) :
    (traceFiniteOrientedRibbon K n A.original.val.val.val).orientation.endpoint
        (A.originalFlag f) = (markedPresentationOrientation q.2).endpoint f := by
  change (traceFiniteOrientedRibbon K n A.original.val.val.val).orientation.endpoint
    (A.core.pruning.transport.inclusion (A.core.suppression.inclusion (A.pullFlag f))) = _
  rw [← A.core.pruning.transport.orientation, ← A.core.suppression.orientation]
  exact A.pullFlag_endpoint f

theorem originalFlag_role (f : (presentation q.2).Flag) :
    (A.originalFlag f).2 = (markedPresentationOrientation q.2).endpoint f :=
  A.originalFlag_endpoint f

/-- The canonical vertex colours are the original retained vertex levels. -/
def vertexColors (v : (presentation q.2).RotationOrbit) : Fin (K + 1) :=
  A.core.reducedVertexLevel
    (A.coreIso.vertexEquiv.symm ((presentation q.2).vertexEquiv.symm v))

theorem reducedVertexLevel_pullFlag (f : (presentation q.2).Flag) :
    A.core.reducedVertexLevel
        (Quotient.mk A.core.reduced.map.vertexSetoid (A.pullFlag f)) =
      A.vertexColors (Quotient.mk (presentation q.2).rotationSetoid f.1) := by
  have hv := A.coreIso.vertexEquiv_mk (A.pullFlag f)
  rw [A.coreIso_pullFlag] at hv
  have hp : (presentation q.2).vertexEquiv
      (Quotient.mk (presentation q.2).flagMap.vertexSetoid f) =
      Quotient.mk (presentation q.2).rotationSetoid f.1 := by
    rcases f with ⟨d, b⟩
    exact (presentation q.2).vertexEquiv_mk d b
  change A.core.reducedVertexLevel _ = A.core.reducedVertexLevel
    (A.coreIso.vertexEquiv.symm ((presentation q.2).vertexEquiv.symm _))
  rw [← hp, Equiv.symm_apply_apply, ← hv, Equiv.symm_apply_apply]

abbrev outwardLength (f : (presentation q.2).Flag) : ℕ :=
  A.core.outwardChainLength (A.pullFlag f)

theorem outwardLength_pos (f : (presentation q.2).Flag) : 0 < A.outwardLength f :=
  A.core.outwardChainLength_pos (A.pullFlag f)

/-- The direction may reverse: it is fixed by the actual raw endpoint role,
not by any assumed relation between a Boolean edge coordinate and a start. -/
def outwardWord (f : (presentation q.2).Flag) : Word K (A.outwardLength f) :=
  A.core.outwardChainWord (A.pullFlag f)

theorem outwardWord_unitSteps (f : (presentation q.2).Flag) :
    UnitSteps (A.outwardWord f).extend (A.outwardLength f) :=
  A.core.outwardChainWord_unitSteps (A.pullFlag f)

@[simp] theorem outwardWord_zero (f : (presentation q.2).Flag) :
    A.outwardWord f 0 =
      A.vertexColors (Quotient.mk (presentation q.2).rotationSetoid f.1) := by
  change A.core.outwardChainWord (A.pullFlag f) 0 = _
  rw [A.core.outwardChainWord_zero]
  exact A.reducedVertexLevel_pullFlag f

@[simp] theorem outwardWord_last (f : (presentation q.2).Flag) :
    A.outwardWord f (Fin.last (A.outwardLength f)) =
      A.vertexColors
        (Quotient.mk (presentation q.2).rotationSetoid ((presentation q.2).partner f.1)) := by
  change A.core.outwardChainWord (A.pullFlag f) _ = _
  rw [A.core.outwardChainWord_last, ← A.pullFlag_r0]
  exact A.reducedVertexLevel_pullFlag ((presentation q.2).flagMap.r0 f)

theorem outwardWord_one (f : (presentation q.2).Flag) :
    (A.outwardWord f).extend 1 =
      (A.core.coreFlagLevel (A.core.pruning.core.map.r0
        (A.core.suppression.inclusion (A.pullFlag f)))).val :=
  A.core.outwardChainWord_one (A.pullFlag f)

theorem outwardWord_penultimate (f : (presentation q.2).Flag) :
    (A.outwardWord f).extend (A.outwardLength f - 1) =
      (A.core.coreFlagLevel (A.core.pruning.core.map.r0
        (A.core.suppression.inclusion (A.core.reduced.map.r0 (A.pullFlag f))))).val :=
  A.core.outwardChainWord_penultimate (A.pullFlag f)

theorem outwardWord_initial_down_iff (f : (presentation q.2).Flag) :
    (A.outwardWord f).extend 0 = (A.outwardWord f).extend 1 + 1 ↔
      (A.core.coreFlagLevel (A.core.suppression.inclusion (A.pullFlag f))).val =
        (A.core.coreFlagLevel (A.core.pruning.core.map.r0
          (A.core.suppression.inclusion (A.pullFlag f)))).val + 1 :=
  A.core.outwardChainWord_initial_down_iff (A.pullFlag f)

theorem outwardWord_final_up_iff (f : (presentation q.2).Flag) :
    (A.outwardWord f).extend (A.outwardLength f) =
        (A.outwardWord f).extend (A.outwardLength f - 1) + 1 ↔
      (A.core.coreFlagLevel
          (A.core.suppression.inclusion (A.core.reduced.map.r0 (A.pullFlag f)))).val =
        (A.core.coreFlagLevel (A.core.pruning.core.map.r0
          (A.core.suppression.inclusion (A.core.reduced.map.r0 (A.pullFlag f))))).val + 1 :=
  A.core.outwardChainWord_final_up_iff (A.pullFlag f)

theorem outwardWord_apply_false (f : (presentation q.2).Flag)
    (hf : (markedPresentationOrientation q.2).endpoint f = false)
    (i : Fin (A.outwardLength f + 1)) :
    A.outwardWord f i = A.core.coreFlagLevel
      (A.core.openStart (A.core.reduced.orientation.normalizedStart (A.pullFlag f)) i.val).val :=
  A.core.outwardChainWord_apply_false (A.pullFlag f) ((A.pullFlag_endpoint f).trans hf) i

theorem outwardWord_apply_true (f : (presentation q.2).Flag)
    (hf : (markedPresentationOrientation q.2).endpoint f = true)
    (i : Fin (A.outwardLength f + 1)) :
    A.outwardWord f i = A.core.coreFlagLevel
      (A.core.openStart (A.core.reduced.orientation.normalizedStart (A.pullFlag f))
        (A.outwardLength f - i.val)).val :=
  A.core.outwardChainWord_apply_true (A.pullFlag f) ((A.pullFlag_endpoint f).trans hf) i

def outwardUnitWord (f : (presentation q.2).Flag) :
    OpenChainBlocks.UnitWords K (A.outwardLength f) := A.core.outwardUnitWord (A.pullFlag f)

def outwardCode (f : (presentation q.2).Flag) :
    OpenChainBlocks.DirectCode K (A.outwardLength f) ⊕
      OpenChainBlocks.ExteriorCode K (A.outwardLength f) := A.core.outwardCode (A.pullFlag f)

theorem outwardCode_decode_color (f : (presentation q.2).Flag)
    (i : Fin (A.outwardLength f + 1)) :
    ((A.core.outwardBlockEquiv (A.pullFlag f)).symm (A.outwardCode f)).val i =
      A.outwardWord f i := A.core.outwardCode_decode_color (A.pullFlag f) i

end
end GinibreProducts.Ribbon.TracePositiveClassFibre.PresentedMatching
