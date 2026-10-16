import GinibreProducts.Estimates.BinomialWindow
import GinibreProducts.Estimates.BinomialCenterMass
import GinibreProducts.Estimates.BinomialRadius
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
The special binomial CDF limit used for one-face cycles.  The proof compares
equal-distance atoms on either side of the central two-point plateau.  A
radius `⌊n^(3/5)⌋` makes both the cubic pairing discrepancy and the
quadratic-moment tail vanish.  Every bound holds for all positive `K` at the
same `n`, including sequences of factor counts that grow with `n`.
-/

set_option autoImplicit false

open Filter Topology

namespace GinibreProducts

noncomputable section

/-- The central binomial CDF converges to one half uniformly over all
positive factor counts, including factor counts varying with `n`. -/
theorem uniform_cycle_binomial_half : UniformCycleBinomialHalf := by
  unfold UniformCycleBinomialHalf
  intro ε hε
  have hthird : 0 < ε / 3 := by positivity
  have hcenter := cycleBinomialMass_two_central_uniform_vanish (ε / 3) hthird
  have hpairLimit :
      Tendsto (fun n : ℕ =>
        cyclePairedCubicAllowance n (binomialRadius n + 1) / 2)
        atTop (𝓝 0) := by
    have h : Tendsto
        (fun n : ℕ => 2 * (((binomialRadius n : ℝ) + 1) ^ 3 / (n : ℝ) ^ 2))
        atTop (𝓝 0) := by
      simpa using binomialRadius_add_one_cube_div_sq_tendsto_zero.const_mul (2 : ℝ)
    convert h using 1
    ext n
    simp only [cyclePairedCubicAllowance, Nat.cast_add, Nat.cast_one]
    ring
  have htailLimit :
      Tendsto (fun n : ℕ =>
        ((n : ℝ) / (((binomialRadius n + 1 : ℕ) : ℝ) ^ 2)) / 2)
        atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one, zero_div] using
      binomialRadius_variance_tail_tendsto_zero.div_const 2
  filter_upwards [hcenter, hpairLimit.eventually_lt_const hthird,
    htailLimit.eventually_lt_const hthird,
    binomialRadius_eventually_le_half,
    eventually_gt_atTop 0] with n hc hp ht hrad hn
  intro K hK
  have hR : binomialRadius n ≤ n - 1 := by omega
  have hfinite := cycleBinomialCDF_half_error_bound
    (K := K) (n := n) (R := binomialRadius n) hK hn hR
  have hcent := (hc K hK).1
  linarith

end

end GinibreProducts
