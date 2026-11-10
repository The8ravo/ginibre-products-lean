import GinibreProducts.Model.WindowSupremum
import GinibreProducts.Main.RetainedEndpointComparison

/-!
# The full uniform Gaussian comparison and its finite-supremum form

The positive defects use the endpoint kernel on retained marked diagrams.
The tree and cycle sectors and the complete defect tail enter the same
moving-window cumulant and moment comparison.
-/

set_option autoImplicit false
open Filter

namespace GinibreProducts

open RetainedDiagramComparison DefectTruncation

theorem mainTheorem : MainTheoremStatement := by
  intro K hK s hs ε M hε hεM
  have hsector (r : ℕ) (hr : 0 < r) (h : ℤ) (hh : -1 ≤ h) :=
    fixedDefect_matched_bounds hK hr hε hεM h hh
  exact wishartComparisonUniform_of_fixedDefects hK s hε
    (fun r hr _ h hh => (hsector r hr h hh).1)
    (fun r hr _ h hh => (hsector r hr h hh).2)
    (fun _ hr _ => retainedEndpointUniformImageTails hK hr hε hεM)
    (fun _ hr _ => retainedEndpointUniformImageTails sublinearFactors_one hr
      (half_pos hε) (by linarith))

/-- The comparison written using the maximum error over admissible powers. -/
def MainSupremumStatement : Prop :=
  ∀ K : ℕ → ℕ, sublinearFactors K →
    ∀ s : ℕ, 0 < s → ∀ ε M : ℝ, 0 < ε → ε < M →
      Tendsto (fun N : ℕ => uniformErrorSup (s := s) N (K N) ε M) atTop (nhds 0)

theorem mainSupremum : MainSupremumStatement := by
  intro K hK s hs ε M hε hεM
  have hscale : ∀ᶠ N : ℕ in atTop, 0 < edgeScale N (K N) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact edgeScale_pos hN (hK.1 N hN)
  exact (wishartComparisonUniform_iff_uniformErrorSup_tendsto K s ε M hscale).mp
    (mainTheorem K hK s hs ε M hε hεM)

end GinibreProducts
