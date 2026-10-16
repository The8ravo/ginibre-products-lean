import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar factors in uniform convergence

A real scalar factor tending to one preserves uniform convergence to a
continuous function on a compact parameter space.
-/

set_option autoImplicit false
open scoped Topology
open Filter

namespace GinibreProducts.Estimates

/-- A scalar tending to one preserves a uniform limit on a compact parameter
space. The required bound is obtained from the continuous limit function. -/
theorem tendstoUniformly_scalar_mul_one
    {P J : Type*} [MetricSpace P] [CompactSpace P]
    {l : Filter J} {F : J → P → ℝ} {B : P → ℝ}
    (hB : Continuous B) (hF : TendstoUniformly F B l)
    {c : J → ℝ} (hc : Tendsto c l (𝓝 1)) :
    TendstoUniformly (fun j p => c j * F j p) B l := by
  obtain ⟨C₀, hC₀⟩ := isCompact_univ.exists_bound_of_continuousOn hB.continuousOn
  let C : ℝ := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hBound (p : P) : |B p| ≤ C := by
    have hp : |B p| ≤ C₀ := by
      simpa only [Real.norm_eq_abs] using hC₀ p (Set.mem_univ p)
    exact hp.trans (le_max_left _ _)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hDenom : 0 < C + 3 := by linarith
  let δ : ℝ := ε / (C + 3)
  have hδ : 0 < δ := div_pos hε hDenom
  have hFδ := Metric.tendstoUniformly_iff.mp hF δ hδ
  have hcδ := Metric.tendsto_nhds.mp hc δ hδ
  have hcOne := Metric.tendsto_nhds.mp hc 1 zero_lt_one
  filter_upwards [hFδ, hcδ, hcOne] with j hjF hjcδ hjcOne
  intro p
  have hError : |F j p - B p| < δ := by
    have hp := hjF p
    rwa [Real.dist_eq, abs_sub_comm] at hp
  have hcError : |c j - 1| < δ := by
    simpa only [Real.dist_eq] using hjcδ
  have hcSmall : |c j - 1| < 1 := by
    simpa only [Real.dist_eq] using hjcOne
  have hcBound : |c j| ≤ 2 := by
    have hTriangle : |c j| ≤ |c j - 1| + 1 := by
      simpa only [sub_add_cancel, abs_one] using (abs_add_le (c j - 1) (1 : ℝ))
    linarith
  have hCancel : δ * (C + 3) = ε :=
    div_mul_cancel₀ ε (ne_of_gt hDenom)
  rw [Real.dist_eq, abs_sub_comm]
  calc
    |c j * F j p - B p| =
        |c j * (F j p - B p) + (c j - 1) * B p| := by
      congr 1
      ring
    _ ≤ |c j * (F j p - B p)| + |(c j - 1) * B p| := abs_add_le _ _
    _ = |c j| * |F j p - B p| + |c j - 1| * |B p| := by
      rw [abs_mul, abs_mul]
    _ ≤ 2 * δ + δ * C :=
      add_le_add
        (mul_le_mul hcBound hError.le (abs_nonneg _) (by norm_num))
        (mul_le_mul hcError.le (hBound p) (abs_nonneg _) hδ.le)
    _ < ε := by nlinarith

end GinibreProducts.Estimates
