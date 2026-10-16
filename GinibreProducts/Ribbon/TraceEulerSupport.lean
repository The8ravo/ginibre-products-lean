import GinibreProducts.Ribbon.Euler
import GinibreProducts.Ribbon.TraceConnected
import GinibreProducts.Ribbon.TraceWeight

/-!
# Euler support of the actual connected trace coefficients

The original positive trace words are the actual face orbits of their signed
Wick flag map. The connected flag-map Euler inequality therefore bounds every
occurring defect below by the number of original trace faces minus two.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

open GinibreProducts.TraceExpansion
open GinibreProducts.Cumulants

/-- The surface Euler inequality for the graph of an actual connected trace
matching, including twisted strips and loops. -/
theorem traceGraph_defect_ge_face_sub_two_of_traceMatchingConnected
    {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (hs : 0 < s) (hK : 0 < K) (hn : ∀ j : Fin s, 0 < n j)
    (hconn : TraceMatchingConnected K n M) :
    (s : ℤ) - 2 ≤ (traceGraph K n M).defect := by
  classical
  have hpos := traceWordLength_pos_of_pos K n hK hn
  let j : Fin s := ⟨0, hs⟩
  let x₀ : MixedTraceSlots K n × Bool := traceFaceMark K n j (hpos j)
  have hconnected :=
    traceFlagMap_connected_of_traceMatchingConnected K n M hpos hconn
  have hfaces : Nat.card (traceFlagMap K n M).Face = s := by
    rw [Nat.card_eq_fintype_card]
    exact traceGraph_faceCount K n M hK hn
  change (s : ℤ) - 2 ≤ (traceFlagMap K n M).toMultigraph.defect
  exact (traceFlagMap K n M).faceIndex_sub_two_le_defect
    hconnected x₀ hfaces rfl

/-- The exact finite defect image inherits the original-face Euler bound. -/
theorem connectedGraphDefectImage_ge_face_sub_two
    {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (hs : 0 < s) (hK : 0 < K) (hn : ∀ j : Fin s, 0 < n j)
    {h : ℤ} (hh : h ∈ connectedGraphDefectImage K n) :
    (s : ℤ) - 2 ≤ h := by
  unfold connectedGraphDefectImage at hh
  obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp hh
  exact traceGraph_defect_ge_face_sub_two_of_traceMatchingConnected
    K n M.1.1 hs hK hn M.1.2

/-- The actual connected coefficient is zero below its Euler support. -/
theorem connectedGraphDefectCount_eq_zero_of_lt_face_sub_two
    {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (hs : 0 < s) (hK : 0 < K) (hn : ∀ j : Fin s, 0 < n j)
    {h : ℤ} (hh : h < (s : ℤ) - 2) :
    connectedGraphDefectCount K n h = 0 := by
  by_contra hnonzero
  have hpos : 0 < connectedGraphDefectCount K n h := Nat.pos_of_ne_zero hnonzero
  have hmem := (connectedGraphDefectCount_pos_iff_mem_image K n h).mp hpos
  have hbound := connectedGraphDefectImage_ge_face_sub_two K n hs hK hn hmem
  omega

/-- A cycle coefficient can occur on at most two original trace faces. -/
theorem connectedGraphDefectCount_cycle_eq_zero_of_three_le_faces_euler
    {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (hs : 3 ≤ s) (hK : 0 < K) (hn : ∀ j : Fin s, 0 < n j) :
    connectedGraphDefectCount K n 0 = 0 := by
  apply connectedGraphDefectCount_eq_zero_of_lt_face_sub_two K n (by omega) hK hn
  omega

/-- A tree coefficient can occur on only one original trace face. -/
theorem connectedGraphDefectCount_tree_eq_zero_of_two_le_faces_euler
    {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (hs : 2 ≤ s) (hK : 0 < K) (hn : ∀ j : Fin s, 0 < n j) :
    connectedGraphDefectCount K n (-1) = 0 := by
  apply connectedGraphDefectCount_eq_zero_of_lt_face_sub_two K n (by omega) hK hn
  omega

end
end GinibreProducts.Ribbon
