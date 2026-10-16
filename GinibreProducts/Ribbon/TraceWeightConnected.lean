import GinibreProducts.Ribbon.TraceWeight
import GinibreProducts.Ribbon.TraceConnected
import Lean.Elab.Tactic.Omega

/-!
# Defect support of connected Ginibre Wick graphs

Connectivity of the actual signed flag graph bounds its defect below by
`-1`. Consequently, after the tree and cycle terms are removed, every
remaining exact dimension exponent is a negative power `N ^ (-h)` with
`h ≥ 1`.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon

noncomputable section

open GinibreProducts.TraceExpansion

/-- Every defect appearing in the exact connected, compatible trace sum is
at least `-1`, as a consequence of connectedness of its incidence graph. -/
theorem connectedGraphDefectImage_ge_neg_one
    {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (hs : 0 < s) (hK : 0 < K) (hn : ∀ j : Fin s, 0 < n j)
    {h : ℤ} (hh : h ∈ connectedGraphDefectImage K n) :
    -1 ≤ h := by
  unfold connectedGraphDefectImage at hh
  obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp hh
  exact traceGraph_defect_ge_neg_one_of_traceMatchingConnected
    K n M.1.1 hs (traceWordLength_pos_of_pos K n hK hn) M.1.2

/-- Any occurring defect other than a tree or cycle defect is positive. -/
theorem connectedGraphDefectImage_other_ge_one
    {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (hs : 0 < s) (hK : 0 < K) (hn : ∀ j : Fin s, 0 < n j)
    {h : ℤ}
    (hh : h ∈ (connectedGraphDefectImage K n).filter
      (fun h => h ≠ -1 ∧ h ≠ 0)) :
    1 ≤ h := by
  obtain ⟨hmem, hne1, hne0⟩ := Finset.mem_filter.mp hh
  have hlow := connectedGraphDefectImage_ge_neg_one K n hs hK hn hmem
  omega

/-- Within the actual connected graph-defect image, excluding `-1` and `0`
is equivalent to restricting to strictly positive defects. -/
theorem connectedGraphDefectImage_other_eq_positive
    {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (hs : 0 < s) (hK : 0 < K) (hn : ∀ j : Fin s, 0 < n j) :
    (connectedGraphDefectImage K n).filter
        (fun h => h ≠ -1 ∧ h ≠ 0) =
      (connectedGraphDefectImage K n).filter (fun h => 0 < h) := by
  ext h
  constructor
  · intro hh
    have hmem := (Finset.mem_filter.mp hh).1
    have hpos := connectedGraphDefectImage_other_ge_one K n hs hK hn hh
    exact Finset.mem_filter.mpr ⟨hmem, by omega⟩
  · intro hh
    obtain ⟨hmem, hpos⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_filter.mpr ⟨hmem, by omega, by omega⟩

/-- The exact connected cumulant has tree order `N`, cycle order `1`, and
only strictly negative dimension powers in the remaining finite sum. -/
theorem jointCumulant_eq_tree_cycle_positive_defects
    {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (hs : 0 < s) (hN : 0 < N) (hK : 0 < K)
    (hn : ∀ j : Fin s, 0 < n j) :
    GinibreProducts.Cumulants.jointCumulant
        (GinibreProducts.Cumulants.traceSubsetMoment N K n) Finset.univ =
      (lambda K)⁻¹ ^ (∑ j : Fin s, n j) *
        ((connectedGraphDefectCount K n (-1) : ℝ) * (N : ℝ) +
          (connectedGraphDefectCount K n 0 : ℝ) +
          ∑ h ∈ (connectedGraphDefectImage K n).filter (fun h => 0 < h),
            (connectedGraphDefectCount K n h : ℝ) * (N : ℝ) ^ (-h)) := by
  rw [jointCumulant_eq_tree_cycle_and_other_defects N K n hs hN hK hn,
    connectedGraphDefectImage_other_eq_positive K n hs hK hn]

end

end GinibreProducts.Ribbon
