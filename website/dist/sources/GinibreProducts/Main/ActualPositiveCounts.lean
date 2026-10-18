import GinibreProducts.Limits.ActualClassCountSum
import GinibreProducts.Ribbon.TracePositivePacketEquiv
import GinibreProducts.Ribbon.PositiveTracePacketCounting
import GinibreProducts.Ribbon.MarkedReductionPushforward

/-!
# Exact positive-defect counts through the actual retained marked maps

The first finite partition uses the actual maps whose marked degree-two
vertices remain in their edge and vertex counts.  Regrouping their original
matching fibres gives the auxiliary fully suppressed side-mark classes.
The existing packet equivalence then evaluates the latter classes.  Thus
the analytic coefficient data and the target of `positiveDefectCounts`
remain the same, while its count proof uses the new actual graph partition.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators

namespace GinibreProducts.ActualPositiveCounts
noncomputable section

open Ribbon Limits.ActualClassCountSum Limits.ActualModerateGraphSum

def positiveDefectCounts (s : ℕ) (hs : 0 < s) :
    ExactCountReduction.PositiveDefectCounts s where
  cornerOwner := fun _ _ q => (markedSideData q).cornerOwner
  faceSizes := fun _ _ q => (markedSideData q).d
  sideIncidence := fun _ _ q => (markedSideData q).incidence
  count h K n hh hK hn := by
    letI : NeZero K := ⟨hK.ne'⟩
    calc
      (connectedGraphDefectCount K n (h : ℤ) : ℝ) =
          ∑ q : ActualMapClass.RetainedMapIndex s h,
            (Nat.card (TraceRetainedClassFibre.Fibre hs hK hn hh q) : ℝ) := by
        rw [TraceRetainedClassFibre.connectedGraphDefectCount_eq_sum_classFibres
          hs hK hn hh, Nat.cast_sum]
      _ = ∑ q : TracePositiveClassFibre.ClassIndex s h,
          (Nat.card (TracePositiveClassFibre.Fibre hs hK hn hh q) : ℝ) := by
        simpa only [Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℝ)
          (TraceRetainedClassFibre.sum_retainedFibres_eq_sum_fullySuppressedFibres
            hs hK hn hh)
      _ = ∑ q : TracePositiveClassFibre.ClassIndex s h,
          literalClassWeight K n q := by
        apply Finset.sum_congr rfl
        intro q _
        rw [TracePositiveClassFibre.card_fibre_eq_card_presented hs hK hn hh q]
        rw [Nat.card_congr
          (TracePositiveClassFibre.presentedMatchingEquivPacketAt
            (K := K) (n := n) hs hK hn hh q)]
        simpa only [literalClassWeight] using
          PositiveTracePacket.natCard_packetAt_eq_literalUnsplitGraphCount
            (K := K) (n := n) hs hK hn q
      _ = _ := sum_literalClassWeight K n

end
end GinibreProducts.ActualPositiveCounts
