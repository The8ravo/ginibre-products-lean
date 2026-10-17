import GinibreProducts.Estimates.DefectScaling
import GinibreProducts.Main.UniformAssembly

/-!
# Vanishing of fixed graph sectors with positive scaling defect

A single moving-window bound handles both regular-edge sectors and
nontrivalent graphs. The concrete finite coefficient arrays apply it in
`LiteralFixedGraphBound`; their finite sums are assembled there.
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

end
end GinibreProducts.Limits
