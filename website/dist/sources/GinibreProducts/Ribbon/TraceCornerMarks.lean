import GinibreProducts.Ribbon.TraceCornerPhases
import GinibreProducts.Ribbon.TraceBoundaryPeakPhase
import GinibreProducts.Ribbon.PruningCornerPositions
import GinibreProducts.Series.PartialContourMarks

/-!
# Original eligible marks in an actual extracted corner interval

Each mark is an original level-K corner occurrence.  The ordered fibre
splits into its deleted side-start positions and its one retained terminal
corner.  The latter is eligible exactly when its actual core level is K.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section
attribute [local instance] Classical.propDecidable

open TraceExpansion
open Series.TreeContour

/-- Splitting the last position keeps a terminal occurrence separate from
every side-start occurrence, including when the interval is empty. -/
def partialMarksWithTerminalEquiv (K L : ℕ) [NeZero K] (phase : ZMod (2 * K)) :
    PartialColorKMark K phase (L + 1) ≃
      PartialColorKMark K phase L ⊕
        {_u : PUnit.{1} // phase + (L : ZMod (2 * K)) = (K : ZMod (2 * K))} where
  toFun i := if hi : i.val.val < L then
      Sum.inl ⟨⟨i.val.val, hi⟩, i.property⟩
    else Sum.inr ⟨PUnit.unit, by
      have he : i.val.val = L := by have := i.val.isLt; omega
      simpa only [he] using i.property⟩
  invFun
    | .inl i => ⟨i.val.castSucc, i.property⟩
    | .inr u => ⟨Fin.last L, u.property⟩
  left_inv i := by
    dsimp only
    split_ifs with hi
    · rfl
    · apply Subtype.ext
      apply Fin.ext
      have := i.val.isLt
      change L = i.val.val
      omega
  right_inv i := by
    rcases i with i | u
    · dsimp only
      simp only [Fin.val_castSucc]
      rw [dif_pos i.val.isLt]
    · dsimp only
      simp only [Fin.val_last]
      rw [dif_neg (Nat.lt_irrefl L)]

namespace RibbonPruningTransport

variable {s K : ℕ} [NeZero K] {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}
    {H : FiniteOrientedRibbon}
    (t : RibbonPruningTransport (traceFiniteOrientedRibbon K n M) H)

def traceEligibleCornerFiberEquiv
    (h : WickQuotient.traceColorCompatible K n M) (a : H.map.Side) :
    CornerAssignment.CornersOn (t.tracePeakOwner h) a ≃
      {c : CornerAssignment.CornersOn t.assignedSide a //
        traceCornerLevelNat K n M h c.val = K} where
  toFun c := ⟨⟨c.val.val, c.property⟩, c.val.property⟩
  invFun c := ⟨⟨c.val.val, c.property⟩, c.val.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Subtype.ext rfl)

theorem traceCornerPosition_eligible_iff (history : t.IsLeafPruning)
    (h : WickQuotient.traceColorCompatible K n M) (a : H.map.Side)
    (i : Fin (t.cornerGapLength (H.orientation.sideStartEquiv a))) :
    traceCornerLevelNat K n M h
        (t.cornerGapCornerEquiv history.contractsDeletedSides a i).val = K ↔
      t.traceIntervalPhase a + (i.val : ZMod (2 * K)) = (K : ZMod (2 * K)) := by
  let f : TraceBoundaryStartFlag K n M :=
    ((((traceSignedPairing K n M).faceOrientation (traceNext K n)).boundaryStep^[i.val + 1])
      (t.tracePreviousRetained a))
  have hc : (t.cornerGapCornerEquiv history.contractsDeletedSides a i).val =
      Quotient.mk (traceFlagMap K n M).cornerSetoid f.val :=
    t.cornerGapCornerEquiv_val history.contractsDeletedSides a i
  have hp : traceBoundaryPhase K n M f =
      t.traceIntervalPhase a + (i.val : ZMod (2 * K)) := by
    calc
      _ = traceBoundaryPhase K n M (t.tracePreviousRetained a) +
          ((i.val + 1 : ℕ) : ZMod (2 * K)) :=
        traceBoundaryPhase_boundaryStep_iterate K n M
          (Nat.pos_of_ne_zero (NeZero.ne K)) (t.tracePreviousRetained a) (i.val + 1)
      _ = _ := by
        simp only [traceIntervalPhase, Nat.cast_add, Nat.cast_one]
        abel
  exact (Iff.of_eq (congrArg (fun c => traceCornerLevelNat K n M h c = K) hc)).trans
    ((traceCornerLevelNat_eq_top_iff_phase n M h f).trans
      (Iff.of_eq (congrArg (fun p : ZMod (2 * K) => p = (K : ZMod (2 * K))) hp)))

/-- This is an occurrence equivalence, not a bound on their number. -/
def traceWholeGapMarkEquiv (history : t.IsLeafPruning)
    (h : WickQuotient.traceColorCompatible K n M) (a : H.map.Side) :
    PartialColorKMark K (t.traceIntervalPhase a)
        (t.cornerGapLength (H.orientation.sideStartEquiv a)) ≃
      CornerAssignment.CornersOn (t.tracePeakOwner h) a :=
  (Equiv.subtypeEquiv
    (t.cornerGapCornerEquiv history.contractsDeletedSides a)
    (fun i => (t.traceCornerPosition_eligible_iff history h a i).symm)).trans
      (t.traceEligibleCornerFiberEquiv h a).symm

theorem traceInterval_terminal_eligible_iff
    (h : WickQuotient.traceColorCompatible K n M) (a : H.map.Side) :
    t.traceIntervalPhase a + (t.traceIntervalLength a : ZMod (2 * K)) =
        (K : ZMod (2 * K)) ↔
      (t.traceRetainedLevel h a).val = K := by
  rw [t.traceIntervalPhase_add_length (Nat.pos_of_ne_zero (NeZero.ne K))]
  exact (traceBoundaryStartLevel_eq_top_iff_phase n M h (t.traceRetainedStart a)).symm

/-- The actual original level-K ownership fibre is its literal partial
contour marks plus the separately retained terminal corner, if eligible. -/
def tracePeakCornerDecomposition (history : t.IsLeafPruning)
    (h : WickQuotient.traceColorCompatible K n M) (a : H.map.Side) :
    CornerAssignment.CornersOn (t.tracePeakOwner h) a ≃
      PartialColorKMark K (t.traceIntervalPhase a) (t.traceIntervalLength a) ⊕
        {_u : PUnit.{1} // (t.traceRetainedLevel h a).val = K} := by
  have hlen : t.traceIntervalLength a + 1 =
      t.cornerGapLength (H.orientation.sideStartEquiv a) := by
    dsimp [traceIntervalLength]
    have := t.cornerGapLength_pos (H.orientation.sideStartEquiv a)
    omega
  let e : PartialColorKMark K (t.traceIntervalPhase a) (t.traceIntervalLength a + 1) ≃
      PartialColorKMark K (t.traceIntervalPhase a)
        (t.cornerGapLength (H.orientation.sideStartEquiv a)) :=
    Equiv.subtypeEquiv (finCongr hlen) (fun _ => Iff.rfl)
  exact ((t.traceWholeGapMarkEquiv history h a).symm.trans e.symm).trans
    ((partialMarksWithTerminalEquiv K (t.traceIntervalLength a) (t.traceIntervalPhase a)).trans
      (Equiv.sumCongr (Equiv.refl _)
        (Equiv.subtypeEquiv (Equiv.refl PUnit.{1})
          (fun _ => t.traceInterval_terminal_eligible_iff h a))))

end RibbonPruningTransport
end
end GinibreProducts.Ribbon
