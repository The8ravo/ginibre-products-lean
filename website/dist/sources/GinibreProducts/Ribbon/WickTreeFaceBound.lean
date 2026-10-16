import GinibreProducts.Ribbon.Euler
import GinibreProducts.Ribbon.TraceConnected
import GinibreProducts.Ribbon.TraceWeight

/-!
# Defect minus one in the actual connected Wick sum has one trace face

The defect here is the exact matrix-index exponent: `K * sum n` minus the
number of endpoint quotient classes.  Its identification with the flag-map
defect and the actual original face count is used explicitly.
-/

noncomputable section

namespace GinibreProducts.Ribbon

open GinibreProducts.TraceExpansion
open GinibreProducts.Cumulants

theorem traceMatching_defect_neg_one_faces_eq_one {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (hs : 0 < s) (hK : 0 < K) (hn : ∀ j : Fin s, 0 < n j)
    (hconn : TraceMatchingConnected K n M)
    (hdefect : ((K * ∑ j : Fin s, n j : ℕ) : ℤ) -
      (WickQuotient.traceVertexCount K n M : ℤ) = -1) :
    s = 1 := by
  classical
  have hpos := traceWordLength_pos_of_pos K n hK hn
  let j : Fin s := ⟨0, hs⟩
  let x₀ : MixedTraceSlots K n × Bool := traceFaceMark K n j (hpos j)
  have hconnected :=
    (traceFlagMap_connected_iff_traceMatchingConnected K n M hpos).mpr hconn
  have hfaces : Nat.card (traceFlagMap K n M).Face = s := by
    rw [Nat.card_eq_fintype_card]
    exact traceGraph_faceCount K n M hK hn
  have hgraph : (traceFlagMap K n M).toMultigraph.defect = -1 := by
    change (traceGraph K n M).defect = -1
    rw [traceGraph_defect K n M hK hn]
    exact hdefect
  have hbound := (traceFlagMap K n M).faceIndex_le_one_of_defect_eq_neg_one
    hconnected x₀ hfaces hgraph
  omega

theorem traceMatching_defect_ne_neg_one_of_two_le_faces {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (hs : 2 ≤ s) (hK : 0 < K) (hn : ∀ j : Fin s, 0 < n j)
    (hconn : TraceMatchingConnected K n M) :
    ((K * ∑ j : Fin s, n j : ℕ) : ℤ) -
      (WickQuotient.traceVertexCount K n M : ℤ) ≠ -1 := by
  intro hdefect
  have hface := traceMatching_defect_neg_one_faces_eq_one K n M
    (by omega) hK hn hconn hdefect
  omega

/-- Thus the actual tree coefficient vanishes for two or more trace faces. -/
theorem connectedGraphDefectCount_neg_one_eq_zero_of_two_le {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (hs : 2 ≤ s) (hK : 0 < K) (hn : ∀ j : Fin s, 0 < n j) :
    connectedGraphDefectCount K n (-1) = 0 := by
  classical
  unfold connectedGraphDefectCount
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro M hM htree
  apply traceMatching_defect_ne_neg_one_of_two_le_faces K n M.1.1
    hs hK hn M.1.2
  have hnumeric := (traceGraph_defect K n M.1.1 hK hn).symm.trans htree
  simpa only [Nat.cast_mul] using hnumeric

end GinibreProducts.Ribbon
