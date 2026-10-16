import GinibreProducts.Ribbon.TraceCornerPartial
import GinibreProducts.Ribbon.PruningBoundaryCoordinates

/-!
# Endpoint phases and the true lengths of pruned trace intervals

The previous retained occurrence and the next retained occurrence bound
the entire deleted corner interval.  Their literal trace phases determine
its length modulo one Gram period.  The resulting lower, upper and
monotone gradings use that actual length; repeated Gram blocks retain all
their original occurrences.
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
  have hlt : 2 * r < 2 * K := by omega
  have hmod := congrArg (ZMod.val (n := 2 * K)) hres
  rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hlt] at hmod
  simpa only [hmod] using (Nat.mod_add_div L (2 * K)).symm

namespace RibbonPruningTransport

variable {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}
    {H : FiniteOrientedRibbon}
    (t : RibbonPruningTransport (traceFiniteOrientedRibbon K n M) H)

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
  have hf : H.orientation.boundaryStep f = H.orientation.sideStartEquiv a :=
    H.orientation.boundaryStep.apply_symm_apply _
  change (GinibreProducts.Ribbon.traceVertexLevel K n M h
      (Quotient.mk (traceFlagMap K n M).vertexSetoid
        ((traceFlagMap K n M).r0 (t.inclusion f.val)))).val = _
  have halong : (traceFlagMap K n M).r0 (t.inclusion f.val) =
      t.inclusion (H.map.r0 f.val) := (t.along f.val).symm
  rw [halong]
  change (t.traceVertexLevel h (Quotient.mk H.map.vertexSetoid (H.map.r0 f.val))).val =
    (t.traceVertexLevel h
      (Quotient.mk H.map.vertexSetoid (H.orientation.sideStartEquiv a).val)).val
  apply congrArg (fun v : H.map.Vertex => (t.traceVertexLevel h v).val)
  apply Quotient.sound
  have hrel := H.map.vertex_r1 (H.map.r0 f.val)
  change H.map.vertexSetoid (H.map.r0 f.val) (H.orientation.boundaryStep f).val at hrel
  rwa [hf] at hrel

/-- Walking the entire literal interval reaches the next retained side.
The interval can contain any number of full Gram periods. -/
theorem traceIntervalPhase_add_length (hK : 0 < K) (a : H.map.Side) :
    t.traceIntervalPhase a + (t.traceIntervalLength a : ZMod (2 * K)) =
      traceBoundaryPhase K n M (t.traceRetainedStart a) := by
  let f := H.orientation.sideStartEquiv a
  have hh := FirstReturn.previousRetained_hit
    (traceFiniteOrientedRibbon K n M).orientation.boundaryStep
    (Set.range t.startFlagEmbedding) (t.retainedStart f)
  have hphase := congrArg (traceBoundaryPhase K n M) hh
  change traceBoundaryPhase K n M
      (((traceFiniteOrientedRibbon K n M).orientation.boundaryStep^[t.cornerGapLength f])
        (t.tracePreviousRetained a)) =
    traceBoundaryPhase K n M (t.traceRetainedStart a) at hphase
  have hphase' : traceBoundaryPhase K n M (t.tracePreviousRetained a) +
      (t.cornerGapLength f : ZMod (2 * K)) =
        traceBoundaryPhase K n M (t.traceRetainedStart a) :=
    (traceBoundaryPhase_boundaryStep_iterate K n M hK
      (t.tracePreviousRetained a) (t.cornerGapLength f)).symm.trans hphase
  have hlen : t.traceIntervalLength a + 1 = t.cornerGapLength f := by
    dsimp [traceIntervalLength, f]
    have := t.cornerGapLength_pos (H.orientation.sideStartEquiv a)
    omega
  rw [← hlen, Nat.cast_add, Nat.cast_one] at hphase'
  dsimp [traceIntervalPhase]
  exact (by abel :
    traceBoundaryPhase K n M (t.tracePreviousRetained a) + 1 +
        (t.traceIntervalLength a : ZMod (2 * K)) =
      traceBoundaryPhase K n M (t.tracePreviousRetained a) +
        ((t.traceIntervalLength a : ZMod (2 * K)) + 1)).trans hphase'

theorem traceIntervalPhase_of_incoming_up (history : t.IsLeafPruning)
    (h : WickQuotient.traceColorCompatible K n M) (a : H.map.Side)
    (hin : (t.traceRetainedLevel h a).val =
      traceBoundaryStartLevel K n M h (t.tracePreviousRetained a) + 1) :
    t.traceIntervalPhase a = ((t.traceRetainedLevel h a).val : ZMod (2 * K)) := by
  have hup : traceBoundaryEndLevel K n M h (t.tracePreviousRetained a) =
      traceBoundaryStartLevel K n M h (t.tracePreviousRetained a) + 1 := by
    rwa [t.tracePreviousRetained_endLevel history h a]
  have hh := traceBoundaryPhase_add_one_eq_endLevel_of_ascending
    K n M h (t.tracePreviousRetained a) hup
  rwa [t.tracePreviousRetained_endLevel history h a] at hh

theorem traceIntervalPhase_of_incoming_down (history : t.IsLeafPruning)
    (h : WickQuotient.traceColorCompatible K n M) (a : H.map.Side)
    (hin : traceBoundaryStartLevel K n M h (t.tracePreviousRetained a) =
      (t.traceRetainedLevel h a).val + 1) :
    t.traceIntervalPhase a = -((t.traceRetainedLevel h a).val : ZMod (2 * K)) := by
  have hdown : traceBoundaryStartLevel K n M h (t.tracePreviousRetained a) =
      traceBoundaryEndLevel K n M h (t.tracePreviousRetained a) + 1 := by
    rwa [t.tracePreviousRetained_endLevel history h a]
  have hh := traceBoundaryPhase_add_one_eq_neg_endLevel_of_descending
    K n M h (t.tracePreviousRetained a) hdown
  rwa [t.tracePreviousRetained_endLevel history h a] at hh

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
  have hh := t.traceIntervalPhase_add_length hK a
  rw [t.traceIntervalPhase_of_incoming_down history h a hin,
    t.traceRetainedPhase_of_outgoing_up h a hout] at hh
  calc
    _ = ((t.traceRetainedLevel h a).val : ZMod (2 * K)) +
        (-((t.traceRetainedLevel h a).val : ZMod (2 * K)) +
          (t.traceIntervalLength a : ZMod (2 * K))) := by abel
    _ = ((t.traceRetainedLevel h a).val : ZMod (2 * K)) +
        ((t.traceRetainedLevel h a).val : ZMod (2 * K)) := by rw [hh]
    _ = _ := by push_cast; ring

theorem traceInterval_upper_residue (history : t.IsLeafPruning)
    (hK : 0 < K) (h : WickQuotient.traceColorCompatible K n M) (a : H.map.Side)
    (hin : (t.traceRetainedLevel h a).val =
      traceBoundaryStartLevel K n M h (t.tracePreviousRetained a) + 1)
    (hout : (t.traceRetainedLevel h a).val =
      traceBoundaryEndLevel K n M h (t.traceRetainedStart a) + 1) :
    (t.traceIntervalLength a : ZMod (2 * K)) =
      ((2 * (K - (t.traceRetainedLevel h a).val) : ℕ) : ZMod (2 * K)) := by
  have hh := t.traceIntervalPhase_add_length hK a
  rw [t.traceIntervalPhase_of_incoming_up history h a hin,
    t.traceRetainedPhase_of_outgoing_down h a hout] at hh
  have hi : (t.traceRetainedLevel h a).val ≤ K := Nat.le_of_lt_succ (t.traceRetainedLevel h a).isLt
  have hle : 2 * (t.traceRetainedLevel h a).val ≤ 2 * K := by omega
  calc
    _ = -((t.traceRetainedLevel h a).val : ZMod (2 * K)) +
        (((t.traceRetainedLevel h a).val : ZMod (2 * K)) +
          (t.traceIntervalLength a : ZMod (2 * K))) := by abel
    _ = -((t.traceRetainedLevel h a).val : ZMod (2 * K)) +
        -((t.traceRetainedLevel h a).val : ZMod (2 * K)) := by rw [hh]
    _ = ((2 * K - 2 * (t.traceRetainedLevel h a).val : ℕ) : ZMod (2 * K)) := by
      rw [Nat.cast_sub hle, ZMod.natCast_self]
      push_cast
      ring
    _ = _ := by rw [Nat.mul_sub_left_distrib]

theorem traceInterval_monotone_up_residue (history : t.IsLeafPruning)
    (hK : 0 < K) (h : WickQuotient.traceColorCompatible K n M) (a : H.map.Side)
    (hin : (t.traceRetainedLevel h a).val =
      traceBoundaryStartLevel K n M h (t.tracePreviousRetained a) + 1)
    (hout : traceBoundaryEndLevel K n M h (t.traceRetainedStart a) =
      (t.traceRetainedLevel h a).val + 1) :
    (t.traceIntervalLength a : ZMod (2 * K)) = 0 := by
  have hh := t.traceIntervalPhase_add_length hK a
  rw [t.traceIntervalPhase_of_incoming_up history h a hin,
    t.traceRetainedPhase_of_outgoing_up h a hout] at hh
  exact (add_eq_left.mp hh)

theorem traceInterval_monotone_down_residue (history : t.IsLeafPruning)
    (hK : 0 < K) (h : WickQuotient.traceColorCompatible K n M) (a : H.map.Side)
    (hin : traceBoundaryStartLevel K n M h (t.tracePreviousRetained a) =
      (t.traceRetainedLevel h a).val + 1)
    (hout : (t.traceRetainedLevel h a).val =
      traceBoundaryEndLevel K n M h (t.traceRetainedStart a) + 1) :
    (t.traceIntervalLength a : ZMod (2 * K)) = 0 := by
  have hh := t.traceIntervalPhase_add_length hK a
  rw [t.traceIntervalPhase_of_incoming_down history h a hin,
    t.traceRetainedPhase_of_outgoing_down h a hout] at hh
  exact (add_eq_left.mp hh)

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
  have hh := traceInterval_length_of_residue (L := t.traceIntervalLength a) (r := 0) hK
    (by simpa only [Nat.mul_zero, Nat.cast_zero] using
      t.traceInterval_monotone_up_residue history hK h a hin hout)
  simpa only [Nat.mul_zero, Nat.zero_add, traceIntervalPeriods] using hh

theorem traceInterval_monotone_down_length (history : t.IsLeafPruning)
    (hK : 0 < K) (h : WickQuotient.traceColorCompatible K n M) (a : H.map.Side)
    (hin : traceBoundaryStartLevel K n M h (t.tracePreviousRetained a) =
      (t.traceRetainedLevel h a).val + 1)
    (hout : (t.traceRetainedLevel h a).val =
      traceBoundaryEndLevel K n M h (t.traceRetainedStart a) + 1) :
    t.traceIntervalLength a = 2 * K * t.traceIntervalPeriods a := by
  have hh := traceInterval_length_of_residue (L := t.traceIntervalLength a) (r := 0) hK
    (by simpa only [Nat.mul_zero, Nat.cast_zero] using
      t.traceInterval_monotone_down_residue history hK h a hin hout)
  simpa only [Nat.mul_zero, Nat.zero_add, traceIntervalPeriods] using hh

end RibbonPruningTransport
end
end GinibreProducts.Ribbon
