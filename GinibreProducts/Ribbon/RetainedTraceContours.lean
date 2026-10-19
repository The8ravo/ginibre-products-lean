import GinibreProducts.Ribbon.RetainedTraceSubdivision
import GinibreProducts.Ribbon.RibbonContourNaturality
import GinibreProducts.Ribbon.TraceCornerRows
import GinibreProducts.Ribbon.TraceOwnedExpansionMarks

/-!
# The actual independent contours of a presented trace matching

The insertion chart reads the same original chain flags and vertex
levels. Pulling the extracted rows through that chart therefore retains
their complete finite matchings, phases and original positions.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.TraceRetainedClassFibre.PresentedMatching
noncomputable section

open TraceExpansion Series.TreeContour RibbonColoredContours RetainedTracePacket

private theorem levelData_ext {F : FiniteOrientedRibbon} {K : ℕ}
    (D E : LevelData F K)
    (hraw : ∀ f, D.rawColoring.raw f = E.rawColoring.raw f)
    (hlevel : ∀ v, D.level v = E.level v) : D = E := by
  cases D with
  | mk R level unit raw =>
    cases E with
    | mk R' level' unit' raw' =>
      have hR : R = R' := by
        cases R with
        | mk r ha hs =>
          cases R' with
          | mk r' ha' hs' =>
            have hr : r = r' := funext hraw
            cases hr
            rfl
      cases hR
      have hl : level = level' := funext hlevel
      cases hl
      rfl

def levelDataContoursCongr {F : FiniteOrientedRibbon} {K : ℕ} [NeZero K]
    {D E : LevelData F K} (hD : D = E) (m : F.orientation.StartFlag → ℕ)
    (T : D.IndependentContours m) : E.IndependentContours m := hD ▸ T

def levelDataWordChartCongr {F : FiniteOrientedRibbon} {K s : ℕ} [NeZero K]
    {D E : LevelData F K} (hD : D = E) (m : F.orientation.StartFlag → ℕ)
    (T : D.IndependentContours m) {n : Fin s → ℕ}
    (C : TraceWordChart (D.expandedPairing m T)
      (SignedPairing.boundaryExpandNext (fun a => D.residualLength a (m a))
        F.orientation.boundaryStep) K
      (SignedPairing.boundaryExpandColor (fun a => D.residualLength a (m a))
        D.incomingPhase D.coreColor) n) :
    TraceWordChart (E.expandedPairing m (levelDataContoursCongr hD m T))
      (SignedPairing.boundaryExpandNext (fun a => E.residualLength a (m a))
        F.orientation.boundaryStep) K
      (SignedPairing.boundaryExpandColor (fun a => E.residualLength a (m a))
        E.incomingPhase E.coreColor) n := by
  subst E
  exact C

theorem levelDataWordChartCongr_matching {F : FiniteOrientedRibbon} {K s : ℕ} [NeZero K]
    {D E : LevelData F K} (hD : D = E) (m : F.orientation.StartFlag → ℕ)
    (T : D.IndependentContours m) {n : Fin s → ℕ}
    (C : TraceWordChart (D.expandedPairing m T)
      (SignedPairing.boundaryExpandNext (fun a => D.residualLength a (m a))
        F.orientation.boundaryStep) K
      (SignedPairing.boundaryExpandColor (fun a => D.residualLength a (m a))
        D.incomingPhase D.coreColor) n) :
    (levelDataWordChartCongr hD m T C).matching = C.matching := by
  subst E
  rfl

variable {s K h : ℕ} [NeZero K] {n : Fin s → ℕ}
    {hs : 0 < s} {hK : 0 < K} {hn : ∀ j, 0 < n j} {hh : 0 < h}
    {q : ActualMapClass.RetainedMapIndex s h} (A : PresentedMatching hs hK hn hh q)

omit [NeZero K] in
theorem planLevelData_eq_pullback :
    RetainedTracePacket.levels q A.wordPlan =
      A.core.pruning.ribbonLevelData.pullback A.subdivisionIso := by
  apply levelData_ext
  · intro f
    exact A.subdivisionIso_raw f
  · intro v
    induction v using Quotient.inductionOn with
    | h f => exact A.subdivisionIso_level f

def planStartEquiv :
    (RetainedTracePacket.ribbon q A.wordPlan).orientation.StartFlag ≃
      A.core.pruning.core.orientation.StartFlag :=
  A.core.pruning.ribbonLevelData.startEquiv A.subdivisionIso A.subdivisionIso_endpoint

omit [NeZero K] in
theorem planStartEquiv_val
    (a : (RetainedTracePacket.ribbon q A.wordPlan).orientation.StartFlag) :
    (A.planStartEquiv a).val = A.subdivisionIso.equiv a.val := rfl

omit [NeZero K] in
theorem planStartEquiv_next
    (a : (RetainedTracePacket.ribbon q A.wordPlan).orientation.StartFlag) :
    A.planStartEquiv ((RetainedTracePacket.ribbon q A.wordPlan).orientation.boundaryStep a) =
      A.core.pruning.core.orientation.boundaryStep (A.planStartEquiv a) :=
  A.core.pruning.ribbonLevelData.pullback_boundaryStep
    A.subdivisionIso A.subdivisionIso_endpoint a

def planPeriods (a : (RetainedTracePacket.ribbon q A.wordPlan).orientation.StartFlag) : ℕ :=
  A.core.pruning.rowPeriods (A.planStartEquiv a)

omit [NeZero K] in
theorem planPhase_eq
    (a : (RetainedTracePacket.ribbon q A.wordPlan).orientation.StartFlag) :
    (RetainedTracePacket.levels q A.wordPlan).incomingPhase a =
      A.core.pruning.ribbonLevelData.incomingPhase (A.planStartEquiv a) := by
  rw [A.planLevelData_eq_pullback]
  exact A.core.pruning.ribbonLevelData.pullback_incomingPhase
    A.subdivisionIso A.subdivisionIso_endpoint a

omit [NeZero K] in
theorem planResidualLength_eq
    (a : (RetainedTracePacket.ribbon q A.wordPlan).orientation.StartFlag) :
    (RetainedTracePacket.levels q A.wordPlan).residualLength a (A.planPeriods a) =
      A.core.pruning.ribbonLevelData.residualLength (A.planStartEquiv a)
        (A.core.pruning.rowPeriods (A.planStartEquiv a)) := by
  rw [A.planLevelData_eq_pullback]
  exact A.core.pruning.ribbonLevelData.pullback_residualLength
    A.subdivisionIso A.subdivisionIso_endpoint a (A.planPeriods a)

def planPullbackContours :
    (A.core.pruning.ribbonLevelData.pullback A.subdivisionIso).IndependentContours A.planPeriods :=
  (A.core.pruning.ribbonLevelData.independentContoursEquiv
    A.subdivisionIso A.subdivisionIso_endpoint A.core.pruning.rowPeriods).symm
      A.core.pruning.rowContours

def planContours : (RetainedTracePacket.levels q A.wordPlan).IndependentContours A.planPeriods :=
  levelDataContoursCongr A.planLevelData_eq_pullback.symm A.planPeriods A.planPullbackContours

def planRowSlots :
    SignedPairing.BoundarySlots
      (fun a => (RetainedTracePacket.levels q A.wordPlan).residualLength a (A.planPeriods a)) ≃
    SignedPairing.BoundarySlots
      (fun b => A.core.pruning.ribbonLevelData.residualLength b (A.core.pruning.rowPeriods b)) :=
  Equiv.sigmaCongr A.planStartEquiv (fun a =>
    finCongr (congrArg (fun L => L + 1) (A.planResidualLength_eq a)))

omit [NeZero K] in
theorem planRowSlots_val
    (x : SignedPairing.BoundarySlots
      (fun a => (RetainedTracePacket.levels q A.wordPlan).residualLength a (A.planPeriods a))) :
    (A.planRowSlots x).2.val = x.2.val := rfl

theorem planOriginalLength_eq
    (a : (RetainedTracePacket.ribbon q A.wordPlan).orientation.StartFlag) :
    (RetainedTracePacket.levels q A.wordPlan).residualLength a (A.planPeriods a) =
      A.core.pruning.transport.expansionLength (A.planStartEquiv a) :=
  (A.planResidualLength_eq a).trans
    (A.core.pruning.rowLength_eq (A.planStartEquiv a)).symm

/-- The full original gap coordinates, including its retained last slot. -/
def planOriginalSlots :
    SignedPairing.BoundarySlots
      (fun a => (RetainedTracePacket.levels q A.wordPlan).residualLength a (A.planPeriods a)) ≃
      SignedPairing.BoundarySlots A.core.pruning.transport.expansionLength :=
  Equiv.sigmaCongr A.planStartEquiv (fun a =>
    finCongr (congrArg (fun L => L + 1) (A.planOriginalLength_eq a)))

theorem planOriginalSlots_block
    (x : SignedPairing.BoundarySlots
      (fun a => (RetainedTracePacket.levels q A.wordPlan).residualLength a (A.planPeriods a))) :
    (A.planOriginalSlots x).1 = A.planStartEquiv x.1 := rfl

theorem planOriginalSlots_val
    (x : SignedPairing.BoundarySlots
      (fun a => (RetainedTracePacket.levels q A.wordPlan).residualLength a (A.planPeriods a))) :
    (A.planOriginalSlots x).2.val = x.2.val := rfl

theorem planOriginalSlots_phase
    (x : SignedPairing.BoundarySlots
      (fun a => (RetainedTracePacket.levels q A.wordPlan).residualLength a (A.planPeriods a))) :
    SignedPairing.boundaryExpandPhase
        (fun a => (RetainedTracePacket.levels q A.wordPlan).residualLength a (A.planPeriods a))
        (RetainedTracePacket.levels q A.wordPlan).incomingPhase x =
      SignedPairing.boundaryExpandPhase A.core.pruning.transport.expansionLength
        A.core.pruning.transport.traceExpansionPhase (A.planOriginalSlots x) := by
  change (RetainedTracePacket.levels q A.wordPlan).incomingPhase x.1 +
      (x.2.val : ZMod (2 * K)) =
    A.core.pruning.transport.traceExpansionPhase (A.planStartEquiv x.1) +
      (x.2.val : ZMod (2 * K))
  rw [A.planPhase_eq, ← A.core.pruning.rowPhase_eq]

end
end GinibreProducts.Ribbon.TraceRetainedClassFibre.PresentedMatching
