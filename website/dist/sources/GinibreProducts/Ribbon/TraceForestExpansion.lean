import GinibreProducts.Ribbon.TraceOwnedExpansionMarks
import GinibreProducts.Ribbon.PruningPartialContour
import GinibreProducts.Ribbon.TraceCorePruning
import GinibreProducts.Ribbon.TracePruningWordChart
import GinibreProducts.Series.PartialContourGluing

/-!
# Reassembling the actual trace forests

Each contour is the original deleted corner interval, cast only along its
proved length equality. Its signed partner and transpose are exactly the
original restrictions. Expanding these contours therefore gives the same
signed pairing used by the original trace chart.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

open TraceExpansion Series.TreeContour

private theorem pairing_castPartialContour {K L L' : ℕ} [NeZero K]
    {phase : ZMod (2 * K)} (h : L = L') (T : PartialGinibreContour K phase L) :
    SignedPairing.partialContourPairing (castPartialContour h T) =
      (SignedPairing.partialContourPairing T).relabel (finCongr h) := by
  subst L'
  rfl

namespace TraceWordChart

def congrPairing {α : Type*} {s K : ℕ} {n : Fin s → ℕ}
    {P Q : SignedPairing α} {p : Equiv.Perm α} {color : α → Fin K}
    (h : P = Q) (C : TraceWordChart P p K color n) :
    TraceWordChart Q p K color n := h ▸ C

@[simp] theorem congrPairing_matching {α : Type*} {s K : ℕ} {n : Fin s → ℕ}
    {P Q : SignedPairing α} {p : Equiv.Perm α} {color : α → Fin K}
    (h : P = Q) (C : TraceWordChart P p K color n) :
    (congrPairing h C).matching = C.matching := by
  subst Q
  rfl

@[simp] theorem congrPairing_slots {α : Type*} {s K : ℕ} {n : Fin s → ℕ}
    {P Q : SignedPairing α} {p : Equiv.Perm α} {color : α → Fin K}
    (h : P = Q) (C : TraceWordChart P p K color n) :
    (congrPairing h C).slots = C.slots := by
  subst Q
  rfl

def congrColor {α : Type*} {s K : ℕ} {n : Fin s → ℕ}
    {P : SignedPairing α} {p : Equiv.Perm α} {color color' : α → Fin K}
    (h : color = color') (C : TraceWordChart P p K color n) :
    TraceWordChart P p K color' n := h ▸ C

@[simp] theorem congrColor_matching {α : Type*} {s K : ℕ} {n : Fin s → ℕ}
    {P : SignedPairing α} {p : Equiv.Perm α} {color color' : α → Fin K}
    (h : color = color') (C : TraceWordChart P p K color n) :
    (congrColor h C).matching = C.matching := by
  subst color'
  rfl

@[simp] theorem congrColor_slots {α : Type*} {s K : ℕ} {n : Fin s → ℕ}
    {P : SignedPairing α} {p : Equiv.Perm α} {color color' : α → Fin K}
    (h : color = color') (C : TraceWordChart P p K color n) :
    (congrColor h C).slots = C.slots := by
  subst color'
  rfl

end TraceWordChart

namespace RibbonPruningTransport

variable {F H : FiniteOrientedRibbon} (t : RibbonPruningTransport F H)

theorem expansionBlockLengthEq (a : H.orientation.StartFlag) :
    t.cornerGapLength
        (H.orientation.sideStartEquiv (H.orientation.sideStartEquiv.symm a)) - 1 =
      t.expansionLength a :=
  congrArg (fun z => t.cornerGapLength z - 1)
    (H.orientation.sideStartEquiv.apply_symm_apply a)

theorem expansionBlockPairing_eq_interval (hEdges : t.ContractsDeletedEdges)
    (hSides : t.ContractsDeletedSides) (R : RawEndpointColoring F.map)
    (a : H.orientation.StartFlag) :
    t.expansionBlockPairing hEdges hSides R a =
      (t.intervalPairing hEdges hSides R (H.orientation.sideStartEquiv.symm a)).relabel
        (finCongr (t.expansionBlockLengthEq a)) := by
  rfl

end RibbonPruningTransport

namespace TraceCorePruning

variable {s K : ℕ} [NeZero K] {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)} (D : TraceCorePruning K n M)

/-- The original whole-corner contour indexed by its retained start flag.
The cast preserves every finite position value. -/
def expansionContour (a : D.core.orientation.StartFlag) :
    PartialGinibreContour K (D.transport.traceExpansionPhase a)
      (D.transport.expansionLength a) :=
  castPartialContour (D.transport.expansionBlockLengthEq a)
    (D.transport.tracePartialGinibreContour D.incidence D.natural D.history
      D.original_connected D.core_nonempty D.compatible
      (D.core.orientation.sideStartEquiv.symm a))

/-- The forest reconstruction preserves the original individual signs and
the original matching on every deleted occurrence. -/
theorem expansionContour_pairing (a : D.core.orientation.StartFlag) :
    SignedPairing.partialContourPairing (D.expansionContour a) =
      D.transport.expansionBlockPairing D.history.contractsDeletedEdges
        D.history.contractsDeletedSides
        ((traceSignedPairing K n M).rawColoring (traceNext K n)) a := by
  rw [expansionContour, pairing_castPartialContour,
    D.transport.expansionBlockPairing_eq_interval]
  congr 1
  exact D.transport.intervalPartialGinibreContour_pairing D.incidence D.natural
    D.history D.original_connected D.core_nonempty
    ((traceSignedPairing K n M).rawColoring (traceNext K n))
    (traceSideColor K n M) (traceSideColor_partner K n M D.compatible)
    (D.core.orientation.sideStartEquiv.symm a)
    (D.transport.traceExpansionPhase a)
    (D.transport.traceIntervalLetter_eq_ginibreLetter D.history (NeZero.pos K)
      (D.core.orientation.sideStartEquiv.symm a))

/-- Reinsert the actual extracted forests without changing any original
signed pairing entry, including retained terminal entries. -/
theorem expansionContours_pairing :
    SignedPairing.boundaryExpandPartialPairing
        D.transport.traceExpansionCorePairing D.transport.expansionLength
        D.transport.traceExpansionPhase D.expansionContour =
      D.transport.expansionPairing D.history.contractsDeletedEdges
        D.history.contractsDeletedSides
        ((traceSignedPairing K n M).rawColoring (traceNext K n)) := by
  unfold SignedPairing.boundaryExpandPartialPairing
  have h := funext D.expansionContour_pairing
  rw [h]
  rfl

/-- A concrete trace chart on the pairing obtained by reinserting the
actual extracted colored contours. -/
def expansionContoursWordChart :
    TraceWordChart
      (SignedPairing.boundaryExpandPartialPairing
        D.transport.traceExpansionCorePairing D.transport.expansionLength
        D.transport.traceExpansionPhase D.expansionContour)
      (SignedPairing.boundaryExpandNext D.transport.expansionLength
        D.core.orientation.boundaryStep)
      K (D.transport.traceExpansionColor D.history.contractsDeletedSides) n :=
  TraceWordChart.congrPairing D.expansionContours_pairing.symm
    (D.transport.tracePruningWordChart D.history.contractsDeletedEdges
      D.history.contractsDeletedSides D.history.firstReturnCompatible)

/-- Reinserted actual forests decode to the original Wick matching. This
is an occurrence-level inverse on the concrete forest expansion pairing. -/
theorem expansionContours_original_matching :
    D.expansionContoursWordChart.matching = M := by
  rw [expansionContoursWordChart, TraceWordChart.congrPairing_matching]
  exact D.transport.tracePruningWordChart_matching D.history.contractsDeletedEdges
    D.history.contractsDeletedSides D.history.firstReturnCompatible

@[simp] theorem expansionContoursWordChart_slots :
    D.expansionContoursWordChart.slots =
      D.transport.traceExpansionSlots D.history.contractsDeletedSides := by
  rw [expansionContoursWordChart, TraceWordChart.congrPairing_slots]
  rfl

end TraceCorePruning
end
end GinibreProducts.Ribbon
