import GinibreProducts.Ribbon.TraceGraph
import GinibreProducts.Cumulants.ConnectedQuotient
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum

/-!
# Dimension exponent of an actual Ginibre Wick graph

The exact endpoint quotient count contributes one factor of `N` per vertex,
while the normalized trace word contributes one inverse factor per Wick edge.
For a positive matrix dimension this product is the integer power `N ^ (-h)`,
where `h = E - V` is the defect of the actual incidence multigraph.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon

noncomputable section

open GinibreProducts.TraceExpansion GinibreProducts.WickQuotient

/-- The matrix-dimension part of the exact Wick term is the negative defect
power of its literal incidence graph. Positive trace powers ensure the graph
vertices are exactly the endpoint quotient classes counted by Wick's formula.
-/
theorem traceGraph_dimensionWeight_eq_zpow
    {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (hN : 0 < N) (hK : 0 < K) (hn : ∀ j : Fin s, 0 < n j) :
    (N : ℝ)⁻¹ ^ (K * ∑ j : Fin s, n j) *
        (N : ℝ) ^ WickQuotient.traceVertexCount K n M =
      (N : ℝ) ^ (-(traceGraph K n M).defect) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hnegative (e : ℕ) :
      (N : ℝ)⁻¹ ^ e = (N : ℝ) ^ (-(e : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [hnegative, ← zpow_natCast,
    ← zpow_add₀ hN0, traceGraph_defect K n M hK hn]
  congr 1
  omega

/-- For a tree defect `h = -1`, the dimension factor is precisely `N`. -/
theorem traceGraph_dimensionWeight_tree
    {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (hN : 0 < N) (hK : 0 < K) (hn : ∀ j : Fin s, 0 < n j)
    (htree : (traceGraph K n M).defect = -1) :
    (N : ℝ)⁻¹ ^ (K * ∑ j : Fin s, n j) *
        (N : ℝ) ^ WickQuotient.traceVertexCount K n M = (N : ℝ) := by
  rw [traceGraph_dimensionWeight_eq_zpow N K n M hN hK hn, htree]
  norm_num

/-- For a unicyclic defect `h = 0`, the dimension factor is `1`. -/
theorem traceGraph_dimensionWeight_cycle
    {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (hN : 0 < N) (hK : 0 < K) (hn : ∀ j : Fin s, 0 < n j)
    (hcycle : (traceGraph K n M).defect = 0) :
    (N : ℝ)⁻¹ ^ (K * ∑ j : Fin s, n j) *
        (N : ℝ) ^ WickQuotient.traceVertexCount K n M = 1 := by
  rw [traceGraph_dimensionWeight_eq_zpow N K n M hN hK hn, hcycle]
  simp

/-- The exact connected cumulant expressed as a sum over actual connected,
factor-compatible Wick pairings, with graph excess supplying every dimension
exponent. The scalar `lambda` normalization is kept literally as in the trace
definition. -/
theorem jointCumulant_eq_connected_graph_defect_sum
    {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (hs : 0 < s) (hN : 0 < N) (hK : 0 < K)
    (hn : ∀ j : Fin s, 0 < n j) :
    Cumulants.jointCumulant
        (Cumulants.traceSubsetMoment N K n) Finset.univ =
      (lambda K)⁻¹ ^ (∑ j : Fin s, n j) *
        ∑ M : Cumulants.CompatibleTraceConnectedMatching K n,
          (N : ℝ) ^ (-(traceGraph K n M.1.1).defect) := by
  rw [Cumulants.jointCumulant_traceSubsetMoment_univ_eq_compatible_connected_quotient_sum
    N K n hs]
  conv_lhs => rw [Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro M _
  rw [mul_assoc, traceGraph_dimensionWeight_eq_zpow N K n M.1.1 hN hK hn]

/-- The finite image of integer graph defects among the exact connected,
factor-compatible matchings. No bounded range is introduced artificially. -/
noncomputable def connectedGraphDefectImage {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) : Finset ℤ :=
  (Finset.univ : Finset (Cumulants.CompatibleTraceConnectedMatching K n)).image
    (fun M => (traceGraph K n M.1.1).defect)

/-- The exact number of connected compatible Wick matchings with graph defect
`h`. This is a finite fiber cardinality, not an asymptotic coefficient. -/
noncomputable def connectedGraphDefectCount {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (h : ℤ) : ℕ :=
  ((Finset.univ : Finset (Cumulants.CompatibleTraceConnectedMatching K n)).filter
    (fun M => (traceGraph K n M.1.1).defect = h)).card

theorem connectedGraphDefect_mem_image {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Cumulants.CompatibleTraceConnectedMatching K n) :
    (traceGraph K n M.1.1).defect ∈ connectedGraphDefectImage K n := by
  unfold connectedGraphDefectImage
  exact Finset.mem_image_of_mem _ (Finset.mem_univ M)

/-- A defect has a nonzero exact coefficient precisely when some connected,
factor-compatible matching realizes it. -/
theorem connectedGraphDefectCount_pos_iff_mem_image {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (h : ℤ) :
    0 < connectedGraphDefectCount K n h ↔
      h ∈ connectedGraphDefectImage K n := by
  classical
  unfold connectedGraphDefectCount connectedGraphDefectImage
  constructor
  · intro hc
    obtain ⟨M, hM⟩ := Finset.card_pos.mp hc
    obtain ⟨_, hdefect⟩ := Finset.mem_filter.mp hM
    exact Finset.mem_image.mpr ⟨M, Finset.mem_univ M, hdefect⟩
  · intro hh
    obtain ⟨M, _, hdefect⟩ := Finset.mem_image.mp hh
    apply Finset.card_pos.mpr
    exact ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ M, hdefect⟩⟩

/-- Fiberwise summation may use any finite set containing all occurring graph
defects. In particular, the set can include a missing tree or cycle defect;
its exact coefficient is then zero. -/
theorem connectedGraph_dimensionSum_grouped_on
    {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) (support : Finset ℤ)
    (hcover : ∀ M : Cumulants.CompatibleTraceConnectedMatching K n,
      (traceGraph K n M.1.1).defect ∈ support) :
    (∑ M : Cumulants.CompatibleTraceConnectedMatching K n,
        (N : ℝ) ^ (-(traceGraph K n M.1.1).defect)) =
      ∑ h ∈ support,
        (connectedGraphDefectCount K n h : ℝ) * (N : ℝ) ^ (-h) := by
  classical
  let d : Cumulants.CompatibleTraceConnectedMatching K n → ℤ :=
    fun M => (traceGraph K n M.1.1).defect
  change (∑ M : Cumulants.CompatibleTraceConnectedMatching K n,
      (N : ℝ) ^ (-d M)) =
    ∑ h ∈ support,
      (((Finset.univ : Finset
        (Cumulants.CompatibleTraceConnectedMatching K n)).filter
          (fun M => d M = h)).card : ℝ) * (N : ℝ) ^ (-h)
  calc
    (∑ M : Cumulants.CompatibleTraceConnectedMatching K n,
        (N : ℝ) ^ (-d M)) =
        ∑ h ∈ support,
          ∑ M ∈ (Finset.univ : Finset
            (Cumulants.CompatibleTraceConnectedMatching K n)) with d M = h,
              (N : ℝ) ^ (-h) := by
      exact (Finset.sum_fiberwise_of_maps_to'
        (s := Finset.univ) (t := support) (g := d)
        (by intro M _; exact hcover M)
        (fun h : ℤ => (N : ℝ) ^ (-h))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      simp only [Finset.sum_const, nsmul_eq_mul]

/-- Group the exact graph-weight sum by the actual finite defect image. -/
theorem connectedGraph_dimensionSum_grouped
    {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) :
    (∑ M : Cumulants.CompatibleTraceConnectedMatching K n,
        (N : ℝ) ^ (-(traceGraph K n M.1.1).defect)) =
      ∑ h ∈ connectedGraphDefectImage K n,
        (connectedGraphDefectCount K n h : ℝ) * (N : ℝ) ^ (-h) :=
  connectedGraph_dimensionSum_grouped_on N K n
    (connectedGraphDefectImage K n) (connectedGraphDefect_mem_image K n)

/-- The exact connected cumulant is a finite Laurent polynomial in `N` whose
coefficients are literal counts of the compatible connected Wick graphs at
each integer defect. -/
theorem jointCumulant_eq_grouped_graph_defect_sum
    {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (hs : 0 < s) (hN : 0 < N) (hK : 0 < K)
    (hn : ∀ j : Fin s, 0 < n j) :
    Cumulants.jointCumulant
        (Cumulants.traceSubsetMoment N K n) Finset.univ =
      (lambda K)⁻¹ ^ (∑ j : Fin s, n j) *
        ∑ h ∈ connectedGraphDefectImage K n,
          (connectedGraphDefectCount K n h : ℝ) * (N : ℝ) ^ (-h) := by
  rw [jointCumulant_eq_connected_graph_defect_sum N K n hs hN hK hn,
    connectedGraph_dimensionSum_grouped]

end

end GinibreProducts.Ribbon
