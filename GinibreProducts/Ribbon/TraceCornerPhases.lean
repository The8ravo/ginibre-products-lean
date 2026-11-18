import GinibreProducts.Ribbon.TraceBoundaryPhases
import GinibreProducts.Ribbon.TracePruning
import GinibreProducts.Ribbon.PruningPartialContour
import GinibreProducts.Ribbon.SignedStartNormalization
import GinibreProducts.Ribbon.PruningBoundaryCoordinates

/-!
# Literal colored contours in pruned trace corners

The previous and next retained occurrences bound each deleted interval.
Reading their phases in the original trace determines the interval length
modulo one Gram period. The pruning history makes every whole interval a
compatible noncrossing partial contour.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

open TraceExpansion
open Series.TreeContour

/-- A prescribed residue below one period determines the actual size
grading, including the zero-length interval. -/
theorem traceInterval_length_of_residue {K L r : ℕ} (hr : r < K)
    (hres : (L : ZMod (2 * K)) = ((2 * r : ℕ) : ZMod (2 * K))) :
    L = 2 * r + 2 * K * (L / (2 * K)) := by
  have hmod := congrArg (ZMod.val (n := 2 * K)) hres
  rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hmod
  simpa only [hmod] using (Nat.mod_add_div L (2 * K)).symm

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
  change (slotColor K n f.val.1, traceTranspose K n f.val.1) = _
  rw [traceBoundaryColorTranspose_eq_ginibreLetter K n M hK f]
  apply congrArg (ginibreLetter K)
  change traceBoundaryPhase K n M
    ((((traceSignedPairing K n M).faceOrientation (traceNext K n)).boundaryStep^[i.val + 1])
      (t.tracePreviousRetained a)) = _
  rw [traceBoundaryPhase_boundaryStep_iterate K n M hK, traceIntervalPhase, Nat.cast_succ,
    add_assoc, add_comm (1 : ZMod (2 * K))]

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

def traceIntervalLength (a : H.map.Side) : ℕ :=
  t.cornerGapLength (H.orientation.sideStartEquiv a) - 1

def traceIntervalPeriods (a : H.map.Side) : ℕ :=
  t.traceIntervalLength a / (2 * K)

def traceRetainedStart (a : H.map.Side) : TraceBoundaryStartFlag K n M :=
  t.startFlagEmbedding (H.orientation.sideStartEquiv a)

def traceRetainedLevel (h : WickQuotient.traceColorCompatible K n M)
    (a : H.map.Side) : Fin (K + 1) :=
  t.traceVertexLevel h
    (Quotient.mk H.map.vertexSetoid (H.orientation.sideStartEquiv a).val)

@[simp] theorem traceRetainedStart_level
    (h : WickQuotient.traceColorCompatible K n M) (a : H.map.Side) :
    traceBoundaryStartLevel K n M h (t.traceRetainedStart a) =
      (t.traceRetainedLevel h a).val := rfl

theorem tracePreviousRetained_eq (history : t.IsLeafPruning) (a : H.map.Side) :
    t.tracePreviousRetained a =
      t.startFlagEmbedding (H.orientation.boundaryStep.symm
        (H.orientation.sideStartEquiv a)) := by
  have hh := t.previousRetained_retainedStart history.firstReturnCompatible
    (H.orientation.boundaryStep.symm (H.orientation.sideStartEquiv a))
  rw [H.orientation.boundaryStep.apply_symm_apply] at hh
  exact congrArg Subtype.val hh

/-- The actual end of the previous retained side and start of the next
retained side occupy the same original quotient vertex. -/
theorem tracePreviousRetained_endLevel (history : t.IsLeafPruning)
    (h : WickQuotient.traceColorCompatible K n M) (a : H.map.Side) :
    traceBoundaryEndLevel K n M h (t.tracePreviousRetained a) =
      (t.traceRetainedLevel h a).val := by
  rw [t.tracePreviousRetained_eq history]
  let f := H.orientation.boundaryStep.symm (H.orientation.sideStartEquiv a)
  change (GinibreProducts.Ribbon.traceVertexLevel K n M h
    (Quotient.mk _ ((traceFlagMap K n M).r0 (t.inclusion f.val)))).val = _
  have halong : (traceFlagMap K n M).r0 (t.inclusion f.val) =
      t.inclusion (H.map.r0 f.val) := (t.along f.val).symm
  rw [halong]
  change (t.traceVertexLevel h (Quotient.mk _ (H.map.r0 f.val))).val = _
  apply congrArg (fun v => (t.traceVertexLevel h v).val)
  apply Quotient.sound
  simpa only [← FaceOrientation.boundaryStep_val, f, Equiv.apply_symm_apply] using
    H.map.vertex_r1 (H.map.r0 f.val)

/-- Walking the entire literal interval reaches the next retained side.
The interval can contain any number of full Gram periods. -/
theorem traceIntervalPhase_add_length (hK : 0 < K) (a : H.map.Side) :
    t.traceIntervalPhase a + (t.traceIntervalLength a : ZMod (2 * K)) =
      traceBoundaryPhase K n M (t.traceRetainedStart a) := by
  let f := H.orientation.sideStartEquiv a
  have hphase := congrArg (traceBoundaryPhase K n M) (FirstReturn.previousRetained_hit
    (traceFiniteOrientedRibbon K n M).orientation.boundaryStep
    (Set.range t.startFlagEmbedding) (t.retainedStart f))
  change traceBoundaryPhase K n M
    ((((traceSignedPairing K n M).faceOrientation (traceNext K n)).boundaryStep^[t.cornerGapLength f])
      (t.tracePreviousRetained a)) = traceBoundaryPhase K n M (t.traceRetainedStart a) at hphase
  have hlen : t.cornerGapLength f = t.traceIntervalLength a + 1 :=
    (Nat.sub_add_cancel (t.cornerGapLength_pos f)).symm
  rw [traceBoundaryPhase_boundaryStep_iterate K n M hK, hlen, Nat.cast_succ] at hphase
  simpa only [traceIntervalPhase, add_assoc, add_comm (1 : ZMod (2 * K))] using hphase

private theorem traceIntervalLength_eq_phase_sub (hK : 0 < K) (a : H.map.Side) :
    (t.traceIntervalLength a : ZMod (2 * K)) =
      traceBoundaryPhase K n M (t.traceRetainedStart a) - t.traceIntervalPhase a :=
  eq_sub_of_add_eq' (t.traceIntervalPhase_add_length hK a)

theorem traceIntervalPhase_of_incoming_up (history : t.IsLeafPruning)
    (h : WickQuotient.traceColorCompatible K n M) (a : H.map.Side)
    (hin : (t.traceRetainedLevel h a).val =
      traceBoundaryStartLevel K n M h (t.tracePreviousRetained a) + 1) :
    t.traceIntervalPhase a = ((t.traceRetainedLevel h a).val : ZMod (2 * K)) := by
  have he := t.tracePreviousRetained_endLevel history h a
  simpa only [traceIntervalPhase, he] using
    traceBoundaryPhase_add_one_eq_endLevel_of_ascending K n M h (t.tracePreviousRetained a)
      (he.trans hin)

theorem traceIntervalPhase_of_incoming_down (history : t.IsLeafPruning)
    (h : WickQuotient.traceColorCompatible K n M) (a : H.map.Side)
    (hin : traceBoundaryStartLevel K n M h (t.tracePreviousRetained a) =
      (t.traceRetainedLevel h a).val + 1) :
    t.traceIntervalPhase a = -((t.traceRetainedLevel h a).val : ZMod (2 * K)) := by
  have he := t.tracePreviousRetained_endLevel history h a
  simpa only [traceIntervalPhase, he] using
    traceBoundaryPhase_add_one_eq_neg_endLevel_of_descending K n M h (t.tracePreviousRetained a)
      (hin.trans (congrArg (· + 1) he.symm))

theorem traceRetainedPhase_of_outgoing_up
    (h : WickQuotient.traceColorCompatible K n M) (a : H.map.Side)
    (hout : traceBoundaryEndLevel K n M h (t.traceRetainedStart a) =
      (t.traceRetainedLevel h a).val + 1) :
    traceBoundaryPhase K n M (t.traceRetainedStart a) =
      ((t.traceRetainedLevel h a).val : ZMod (2 * K)) :=
  traceBoundaryPhase_eq_startLevel_of_ascending K n M h (t.traceRetainedStart a) hout

theorem traceRetainedPhase_of_outgoing_down
    (h : WickQuotient.traceColorCompatible K n M) (a : H.map.Side)
    (hout : (t.traceRetainedLevel h a).val =
      traceBoundaryEndLevel K n M h (t.traceRetainedStart a) + 1) :
    traceBoundaryPhase K n M (t.traceRetainedStart a) =
      -((t.traceRetainedLevel h a).val : ZMod (2 * K)) :=
  traceBoundaryPhase_eq_neg_startLevel_of_descending K n M h (t.traceRetainedStart a) hout

theorem traceInterval_lower_residue (history : t.IsLeafPruning)
    (hK : 0 < K) (h : WickQuotient.traceColorCompatible K n M) (a : H.map.Side)
    (hin : traceBoundaryStartLevel K n M h (t.tracePreviousRetained a) =
      (t.traceRetainedLevel h a).val + 1)
    (hout : traceBoundaryEndLevel K n M h (t.traceRetainedStart a) =
      (t.traceRetainedLevel h a).val + 1) :
    (t.traceIntervalLength a : ZMod (2 * K)) =
      ((2 * (t.traceRetainedLevel h a).val : ℕ) : ZMod (2 * K)) := by
  rw [t.traceIntervalLength_eq_phase_sub hK a, t.traceIntervalPhase_of_incoming_down history h a hin,
    t.traceRetainedPhase_of_outgoing_up h a hout]
  push_cast
  ring

theorem traceInterval_upper_residue (history : t.IsLeafPruning)
    (hK : 0 < K) (h : WickQuotient.traceColorCompatible K n M) (a : H.map.Side)
    (hin : (t.traceRetainedLevel h a).val =
      traceBoundaryStartLevel K n M h (t.tracePreviousRetained a) + 1)
    (hout : (t.traceRetainedLevel h a).val =
      traceBoundaryEndLevel K n M h (t.traceRetainedStart a) + 1) :
    (t.traceIntervalLength a : ZMod (2 * K)) =
      ((2 * (K - (t.traceRetainedLevel h a).val) : ℕ) : ZMod (2 * K)) := by
  rw [t.traceIntervalLength_eq_phase_sub hK a, t.traceIntervalPhase_of_incoming_up history h a hin,
    t.traceRetainedPhase_of_outgoing_down h a hout, Nat.mul_sub_left_distrib,
    Nat.cast_sub (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ (t.traceRetainedLevel h a).isLt)),
    ZMod.natCast_self, Nat.cast_mul]
  ring

theorem traceInterval_monotone_up_residue (history : t.IsLeafPruning)
    (hK : 0 < K) (h : WickQuotient.traceColorCompatible K n M) (a : H.map.Side)
    (hin : (t.traceRetainedLevel h a).val =
      traceBoundaryStartLevel K n M h (t.tracePreviousRetained a) + 1)
    (hout : traceBoundaryEndLevel K n M h (t.traceRetainedStart a) =
      (t.traceRetainedLevel h a).val + 1) :
    (t.traceIntervalLength a : ZMod (2 * K)) = 0 := by
  rw [t.traceIntervalLength_eq_phase_sub hK a, t.traceIntervalPhase_of_incoming_up history h a hin,
    t.traceRetainedPhase_of_outgoing_up h a hout, sub_self]

theorem traceInterval_monotone_down_residue (history : t.IsLeafPruning)
    (hK : 0 < K) (h : WickQuotient.traceColorCompatible K n M) (a : H.map.Side)
    (hin : traceBoundaryStartLevel K n M h (t.tracePreviousRetained a) =
      (t.traceRetainedLevel h a).val + 1)
    (hout : (t.traceRetainedLevel h a).val =
      traceBoundaryEndLevel K n M h (t.traceRetainedStart a) + 1) :
    (t.traceIntervalLength a : ZMod (2 * K)) = 0 := by
  rw [t.traceIntervalLength_eq_phase_sub hK a, t.traceIntervalPhase_of_incoming_down history h a hin,
    t.traceRetainedPhase_of_outgoing_down h a hout, sub_self]

theorem traceInterval_lower_level_lt (h : WickQuotient.traceColorCompatible K n M)
    (a : H.map.Side)
    (hin : traceBoundaryStartLevel K n M h (t.tracePreviousRetained a) =
      (t.traceRetainedLevel h a).val + 1) :
    (t.traceRetainedLevel h a).val < K := by
  have hb : traceBoundaryStartLevel K n M h (t.tracePreviousRetained a) ≤ K :=
    Nat.le_of_lt_succ (GinibreProducts.Ribbon.traceVertexLevel K n M h
      (Quotient.mk (traceFlagMap K n M).vertexSetoid
        (t.tracePreviousRetained a).val)).isLt
  omega

theorem traceInterval_upper_level_pos (h : WickQuotient.traceColorCompatible K n M)
    (a : H.map.Side)
    (hin : (t.traceRetainedLevel h a).val =
      traceBoundaryStartLevel K n M h (t.tracePreviousRetained a) + 1) :
    0 < (t.traceRetainedLevel h a).val := by omega

/-- The lower forced spine has length twice its actual lower color. -/
theorem traceInterval_lower_length (history : t.IsLeafPruning)
    (hK : 0 < K) (h : WickQuotient.traceColorCompatible K n M) (a : H.map.Side)
    (hin : traceBoundaryStartLevel K n M h (t.tracePreviousRetained a) =
      (t.traceRetainedLevel h a).val + 1)
    (hout : traceBoundaryEndLevel K n M h (t.traceRetainedStart a) =
      (t.traceRetainedLevel h a).val + 1) :
    t.traceIntervalLength a = 2 * (t.traceRetainedLevel h a).val +
      2 * K * t.traceIntervalPeriods a :=
  traceInterval_length_of_residue (t.traceInterval_lower_level_lt h a hin)
    (t.traceInterval_lower_residue history hK h a hin hout)

/-- The upper forced spine has length twice its distance from level `K`.
At level `K` it is empty, with its retained terminal corner still separate. -/
theorem traceInterval_upper_length (history : t.IsLeafPruning)
    (hK : 0 < K) (h : WickQuotient.traceColorCompatible K n M) (a : H.map.Side)
    (hin : (t.traceRetainedLevel h a).val =
      traceBoundaryStartLevel K n M h (t.tracePreviousRetained a) + 1)
    (hout : (t.traceRetainedLevel h a).val =
      traceBoundaryEndLevel K n M h (t.traceRetainedStart a) + 1) :
    t.traceIntervalLength a = 2 * (K - (t.traceRetainedLevel h a).val) +
      2 * K * t.traceIntervalPeriods a := by
  have hi := t.traceInterval_upper_level_pos h a hin
  have hr : K - (t.traceRetainedLevel h a).val < K := by omega
  exact traceInterval_length_of_residue hr
    (t.traceInterval_upper_residue history hK h a hin hout)

theorem traceInterval_monotone_up_length (history : t.IsLeafPruning)
    (hK : 0 < K) (h : WickQuotient.traceColorCompatible K n M) (a : H.map.Side)
    (hin : (t.traceRetainedLevel h a).val =
      traceBoundaryStartLevel K n M h (t.tracePreviousRetained a) + 1)
    (hout : traceBoundaryEndLevel K n M h (t.traceRetainedStart a) =
      (t.traceRetainedLevel h a).val + 1) :
    t.traceIntervalLength a = 2 * K * t.traceIntervalPeriods a := by
  simpa [traceIntervalPeriods] using traceInterval_length_of_residue (r := 0) hK
    (by simpa using t.traceInterval_monotone_up_residue history hK h a hin hout)

theorem traceInterval_monotone_down_length (history : t.IsLeafPruning)
    (hK : 0 < K) (h : WickQuotient.traceColorCompatible K n M) (a : H.map.Side)
    (hin : traceBoundaryStartLevel K n M h (t.tracePreviousRetained a) =
      (t.traceRetainedLevel h a).val + 1)
    (hout : (t.traceRetainedLevel h a).val =
      traceBoundaryEndLevel K n M h (t.traceRetainedStart a) + 1) :
    t.traceIntervalLength a = 2 * K * t.traceIntervalPeriods a := by
  simpa [traceIntervalPeriods] using traceInterval_length_of_residue (r := 0) hK
    (by simpa using t.traceInterval_monotone_down_residue history hK h a hin hout)

end RibbonPruningTransport
end
end GinibreProducts.Ribbon
