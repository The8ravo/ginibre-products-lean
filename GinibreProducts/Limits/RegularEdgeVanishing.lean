import GinibreProducts.Estimates.DefectScaling
import GinibreProducts.Main.UniformAssembly
import Mathlib.Data.Finset.Powerset
import Lean.Elab.Tactic.Omega

/-!
# Vanishing of fixed graph sectors with positive scaling defect

The exponent uses the genuine number of regular edges.  The finite sum over
regular-edge sets is taken only after proving a common moving-window bound
for each sector.  The local coefficient bound is an explicit input here.
-/

set_option autoImplicit false
open scoped BigOperators
open Filter Topology

namespace GinibreProducts.Limits
noncomputable section

open UniformAssembly Estimates

/-- A fixed coefficient sector with positive scaling defect vanishes on the
entire moving window in the full sublinear-factor regime. -/
theorem uniformly_zero_of_defect_bound {X : Type*} {K : ℕ → ℕ}
    (hK : sublinearFactors K) (h E j : ℕ) (hDef : E < 3 * h + j)
    (F : ℕ → X → ℝ) (window : ℕ → Set X) (C : ℝ)
    (hBound : ∀ᶠ N in atTop, ∀ x ∈ window N,
      |F N x| ≤ C * ((N : ℝ) ^ (-(h : ℝ)) * ((K N : ℝ) + 1) ^ h *
        edgeScale N (K N) ^ (((E : ℝ) - (j : ℝ)) / 2))) :
    UniformlyCloseOn atTop window F (fun _ _ => 0) := by
  have hMajor : Tendsto (fun N : ℕ => C *
      ((N : ℝ) ^ (-(h : ℝ)) * ((K N : ℝ) + 1) ^ h *
        edgeScale N (K N) ^ (((E : ℝ) - (j : ℝ)) / 2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (defect_scaling_tendsto_zero_of_lt hK h E j hDef).const_mul C
  intro ε hε
  filter_upwards [hBound, hMajor.eventually (gt_mem_nhds hε)] with N hN hSmall
  intro x hx
  simpa only [sub_zero, Real.norm_eq_abs] using (hN x hx).trans_lt hSmall

variable {Edge X : Type*} [Fintype Edge] [instEdgeDecidableEq : DecidableEq Edge]

/-- Every nonempty regular-edge sector vanishes on a graph with `E ≤ 3h`.
The number of regular-edge sets is fixed with the graph, independent of `K`. -/
theorem fixed_graph_regular_sectors_uniformly_zero {K : ℕ → ℕ}
    (hK : sublinearFactors K) (h : ℕ) (hEdges : Fintype.card Edge ≤ 3 * h)
    (F : Finset Edge → ℕ → X → ℝ) (window : ℕ → Set X)
    (C : Finset Edge → ℝ)
    (hBound : ∀ J ∈ (Finset.univ : Finset Edge).powerset.erase ∅,
      ∀ᶠ N in atTop, ∀ x ∈ window N,
      |F J N x| ≤ C J * ((N : ℝ) ^ (-(h : ℝ)) * ((K N : ℝ) + 1) ^ h *
        edgeScale N (K N) ^ (((Fintype.card Edge : ℝ) - (J.card : ℝ)) / 2))) :
    UniformlyCloseOn atTop window
      (fun N x => ∑ J ∈ (Finset.univ : Finset Edge).powerset.erase ∅, F J N x)
      (fun _ _ => 0) := by
  have hEach (J : Finset Edge)
      (hJ : J ∈ (Finset.univ : Finset Edge).powerset.erase ∅) :
      UniformlyCloseOn atTop window (F J) (fun _ _ => 0) := by
    have hJpos : 0 < J.card := Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hJ).1)
    exact uniformly_zero_of_defect_bound hK h (Fintype.card Edge) J.card
      (by omega) (F J) window (C J) (hBound J hJ)
  simpa only [Finset.sum_const_zero] using uniformlyCloseOn_finset_sum
    ((Finset.univ : Finset Edge).powerset.erase ∅) F (fun _ _ _ => (0 : ℝ)) hEach

include instEdgeDecidableEq in
/-- A nontrivalent reduced graph has strict edge deficit, so all its finitely
many regular-edge sectors, including the all-singular sector, vanish. -/
theorem fixed_graph_strict_deficit_uniformly_zero {K : ℕ → ℕ}
    (hK : sublinearFactors K) (h : ℕ) (hEdges : Fintype.card Edge < 3 * h)
    (F : Finset Edge → ℕ → X → ℝ) (window : ℕ → Set X)
    (C : Finset Edge → ℝ)
    (hBound : ∀ J ∈ (Finset.univ : Finset Edge).powerset,
      ∀ᶠ N in atTop, ∀ x ∈ window N,
      |F J N x| ≤ C J * ((N : ℝ) ^ (-(h : ℝ)) * ((K N : ℝ) + 1) ^ h *
        edgeScale N (K N) ^ (((Fintype.card Edge : ℝ) - (J.card : ℝ)) / 2))) :
    UniformlyCloseOn atTop window
      (fun N x => ∑ J ∈ (Finset.univ : Finset Edge).powerset, F J N x)
      (fun _ _ => 0) := by
  have hEach (J : Finset Edge) (hJ : J ∈ (Finset.univ : Finset Edge).powerset) :
      UniformlyCloseOn atTop window (F J) (fun _ _ => 0) :=
    uniformly_zero_of_defect_bound hK h (Fintype.card Edge) J.card
      (by omega) (F J) window (C J) (hBound J hJ)
  simpa only [Finset.sum_const_zero] using uniformlyCloseOn_finset_sum
    ((Finset.univ : Finset Edge).powerset) F (fun _ _ _ => (0 : ℝ)) hEach

end
end GinibreProducts.Limits
