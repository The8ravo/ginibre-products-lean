import GinibreProducts.Ribbon.TraceBoundaryPhases
import GinibreProducts.Ribbon.TracePruning
import GinibreProducts.Ribbon.PruningPartialContour
import GinibreProducts.Ribbon.SignedStartNormalization

/-!
# Literal colored partial contours in actual trace corner fibres

The interval is the original ordered first-arrival fibre of the retained
corner.  Its phases and transpose signs are read from the original trace
occurrences.  Noncrossing is derived from the same actual pruning history;
neither a periodic-word nor a plane-tree premise is supplied.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

open TraceExpansion
open Series.TreeContour

/-- The color of an original side occurrence, before taking edge orbits. -/
def traceSideColor {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (a : (traceFlagMap K n M).Side) : Fin K :=
  slotColor K n ((traceSignedPairing K n M).sideEquiv (traceNext K n) a)

@[simp] theorem traceSideColor_mk {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (f : MixedTraceSlots K n × Bool) :
    traceSideColor K n M (Quotient.mk (traceFlagMap K n M).sideSetoid f) =
      slotColor K n f.1 := rfl

theorem traceSideColor_partner {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M)
    (a : (traceFlagMap K n M).Side) :
    traceSideColor K n M ((traceFlagMap K n M).stripSidePartner a) =
      traceSideColor K n M a := by
  induction a using Quotient.inductionOn with
  | h f => exact traceFlagColor_r2_of_compatible K n M h f

namespace RibbonPruningTransport

variable {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}
    {H : FiniteOrientedRibbon}
    (t : RibbonPruningTransport (traceFiniteOrientedRibbon K n M) H)

/-- The actual old retained side immediately preceding this corner fibre. -/
def tracePreviousRetained (a : H.map.Side) : TraceBoundaryStartFlag K n M :=
  (FirstReturn.previousRetained
    (traceFiniteOrientedRibbon K n M).orientation.boundaryStep
    (Set.range t.startFlagEmbedding)
    (t.retainedStart (H.orientation.sideStartEquiv a))).val

/-- The first deleted slot follows the previous retained occurrence.
This phase is defined even when the interval is empty. -/
def traceIntervalPhase (a : H.map.Side) : ZMod (2 * K) :=
  traceBoundaryPhase K n M (t.tracePreviousRetained a) + 1

/-- The complete original trace letter at every deleted interval position. -/
theorem traceIntervalLetter_eq_ginibreLetter [NeZero K] (history : t.IsLeafPruning)
    (hK : 0 < K) (a : H.map.Side)
    (i : Fin (t.cornerGapLength (H.orientation.sideStartEquiv a) - 1)) :
    t.intervalLetter history
        ((traceSignedPairing K n M).rawColoring (traceNext K n))
        (traceSideColor K n M) a i =
      ginibreLetter K (t.traceIntervalPhase a + (i.val : ZMod (2 * K))) := by
  rw [t.intervalLetter_old_iterate]
  let f : TraceBoundaryStartFlag K n M :=
    ((traceFiniteOrientedRibbon K n M).orientation.boundaryStep^[i.val + 1])
      (t.tracePreviousRetained a)
  change
    (traceSideColor K n M (Quotient.mk (traceFlagMap K n M).sideSetoid f.val),
      ((traceSignedPairing K n M).rawColoring (traceNext K n)).raw f.val) = _
  rw [traceSideColor_mk, SignedPairing.rawColoring_startFlag]
  have hletter := traceBoundaryColorTranspose_eq_ginibreLetter K n M hK f
  change (slotColor K n f.val.1, traceTranspose K n f.val.1) = _
  rw [hletter]
  apply congrArg (ginibreLetter K)
  change traceBoundaryPhase K n M
    (((traceFiniteOrientedRibbon K n M).orientation.boundaryStep^[i.val + 1])
      (t.tracePreviousRetained a)) = _
  calc
    _ = traceBoundaryPhase K n M (t.tracePreviousRetained a) +
        ((i.val + 1 : ℕ) : ZMod (2 * K)) :=
      traceBoundaryPhase_boundaryStep_iterate K n M hK (t.tracePreviousRetained a) (i.val + 1)
    _ = _ := by
      simp only [traceIntervalPhase, Nat.cast_add, Nat.cast_one]
      abel

/-- Every whole deleted corner fibre is an actual compatible noncrossing
partial Ginibre contour on its true original number of side occurrences. -/
def tracePartialGinibreContour [NeZero K]
    (e : FiniteMultigraph.IncidenceEquiv H.graph
      ((traceFiniteOrientedRibbon K n M).graph.inducedGraph
        (traceFiniteOrientedRibbon K n M).graph.twoCoreVertices))
    (hNatural : t.IncidenceNaturality (traceFiniteOrientedRibbon K n M).graph
      (FiniteMultigraph.IncidenceEquiv.induced_univ
        (traceFiniteOrientedRibbon K n M).graph) e)
    (history : t.IsLeafPruning)
    (hconn : (traceFiniteOrientedRibbon K n M).graph.Connected)
    (hcore : (traceFiniteOrientedRibbon K n M).graph.twoCoreVertices.Nonempty)
    (h : WickQuotient.traceColorCompatible K n M) (a : H.map.Side) :
    PartialGinibreContour K (t.traceIntervalPhase a)
      (t.cornerGapLength (H.orientation.sideStartEquiv a) - 1) :=
  t.intervalPartialGinibreContour e hNatural history hconn hcore
    ((traceSignedPairing K n M).rawColoring (traceNext K n))
    (traceSideColor K n M) (traceSideColor_partner K n M h) a
    (t.traceIntervalPhase a)
    (t.traceIntervalLetter_eq_ginibreLetter history (Nat.pos_of_ne_zero (NeZero.ne K)) a)

end RibbonPruningTransport
end
end GinibreProducts.Ribbon
