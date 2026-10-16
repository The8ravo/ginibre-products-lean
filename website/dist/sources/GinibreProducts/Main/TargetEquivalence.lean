import GinibreProducts.Model.WindowAsymptotics
import GinibreProducts.Model.WindowSupremum

/-! Equivalent specifications of the full comparison.
This file proves their logical equivalence; `Main.Theorem` supplies closed
proofs of both specifications. -/

set_option autoImplicit false
open Filter
namespace GinibreProducts
noncomputable section

theorem wishartComparisonUniform_iff_supremum_of_sublinear
    {K : ℕ → ℕ} (hK : sublinearFactors K) (s : ℕ) (ε M : ℝ) :
    WishartComparisonUniform K s ε M ↔
      Tendsto (fun N : ℕ => uniformErrorSup (s := s) N (K N) ε M) atTop (nhds 0) := by
  apply wishartComparisonUniform_iff_uniformErrorSup_tendsto
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact edgeScale_pos hN (hK.1 N hN)

/-- The manuscript's finite-supremum statement, proved in `Main.Theorem`. -/
def MainSupremumStatement : Prop :=
  ∀ K : ℕ → ℕ, sublinearFactors K →
    ∀ s : ℕ, 0 < s → ∀ ε M : ℝ, 0 < ε → ε < M →
      Tendsto (fun N : ℕ => uniformErrorSup (s := s) N (K N) ε M) atTop (nhds 0)

theorem mainTheoremStatement_iff_mainSupremumStatement :
    MainTheoremStatement ↔ MainSupremumStatement := by
  constructor
  · intro h K hK s hs ε M hε hM
    exact (wishartComparisonUniform_iff_supremum_of_sublinear hK s ε M).mp
      (h K hK s hs ε M hε hM)
  · intro h K hK s hs ε M hε hM
    exact (wishartComparisonUniform_iff_supremum_of_sublinear hK s ε M).mpr
      (h K hK s hs ε M hε hM)

end
end GinibreProducts
