import GinibreProducts.Limits.ActualClassCountSum
import GinibreProducts.Ribbon.TracePositivePacketEquiv
import GinibreProducts.Ribbon.PositiveTracePacketCounting

/-!
# Canonical exact counts of the original positive-defect matchings

The actual class-fibre equivalence and the packet cardinality supply every
finite identity required by the analytic reduction. No count or comparison
hypothesis is retained in the resulting data.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace GinibreProducts.ActualPositiveCounts
noncomputable section

open Ribbon Limits.ActualClassCountSum

def positiveDefectCounts (s : ℕ) (hs : 0 < s) :
    ExactCountReduction.PositiveDefectCounts s :=
  positiveDefectCounts_of_presented hs (by
    intro h K n hh hK hn q
    letI : NeZero K := ⟨hK.ne'⟩
    rw [Nat.card_congr
      (TracePositiveClassFibre.presentedMatchingEquivPacketAt (K := K) (n := n) hs hK hn hh q)]
    simpa only [literalClassWeight] using
      PositiveTracePacket.natCard_packetAt_eq_literalUnsplitGraphCount (K := K) (n := n) hs hK hn q)

end
end GinibreProducts.ActualPositiveCounts
