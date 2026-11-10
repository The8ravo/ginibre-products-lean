import GinibreProducts.Estimates.BinomialPairing
import GinibreProducts.Estimates.BinomialTail
import Mathlib.Algebra.BigOperators.Intervals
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

/-- Split the finite law into the two equal central atoms, paired windows,
and tails controlled by the second moment. -/
private lemma cycleBinomialCDF_half_error_bound {K n R : ℕ}
    (hK : 0 < K) (hn : 0 < n) (hR : R ≤ n - 1) :
    |cycleBinomialCDF K n - 1 / 2| ≤
      cycleBinomialMass K n (n - 1) + cyclePairedCubicAllowance n (R + 1) / 2 +
      ((n : ℝ) / (((R + 1 : ℕ) : ℝ) ^ 2)) / 2 := by
  let f := cycleBinomialMass K n
  let a := n - 1 - R
  let e := n + R + 1
  let t := cycleTrials K n + 1
  let pairs := Finset.Ico 1 (R + 1)
  let L := ∑ j ∈ Finset.range a, f j
  let U := ∑ j ∈ Finset.Ico e t, f j
  let l := ∑ r ∈ pairs, f (n - 1 - r)
  let r := ∑ i ∈ pairs, f (n + i)
  let E := cyclePairedCubicAllowance n (R + 1)
  have ha : a ≤ n - 1 := Nat.sub_le _ _
  have hb : n - 1 + 1 = n := by omega
  have he : n + 1 ≤ e := by dsimp [e]; omega
  have het : e ≤ t := by
    have hmul : 2 * n ≤ (K + 1) * n := Nat.mul_le_mul_right n (by omega)
    dsimp [e, t, cycleTrials]
    omega
  have hl : l = ∑ j ∈ Finset.Ico a (n - 1), f j := by
    have h := Finset.sum_Ico_reflect f 1 (by omega : R + 1 ≤ (n - 1) + 1)
    simpa only [l, pairs, a, show n - 1 + 1 - (R + 1) = n - 1 - R by omega,
      Nat.add_sub_cancel] using h
  have hr : r = ∑ j ∈ Finset.Ico (n + 1) e, f j := by
    simpa only [r, pairs, e, show 1 + n = n + 1 by omega,
      show R + 1 + n = n + R + 1 by omega] using Finset.sum_Ico_add f 1 (R + 1) n
  have hcdf : cycleBinomialCDF K n = L + l := by
    rw [cycleBinomialCDF_eq_sum, hl]
    exact (Finset.sum_range_add_sum_Ico f ha).symm
  have hprefix : (∑ j ∈ Finset.range n, f j) = L + l + f (n - 1) := by
    conv_lhs => rw [← hb, Finset.sum_range_succ]
    rw [← Finset.sum_range_add_sum_Ico f ha, ← hl]
  have hfcenter : f (n - 1) = f n := cycleBinomialMass_central_eq K n hK hn
  have hpart : 1 = L + l + 2 * f (n - 1) + r + U := by
    rw [← cycleBinomialMass_sum K n]
    change (∑ j ∈ Finset.range t, f j) = _
    rw [← Finset.sum_range_add_sum_Ico f het, ← Finset.sum_range_add_sum_Ico f he,
      Finset.sum_range_succ, hprefix, ← hr, ← hfcenter]
    change L + l + f (n - 1) + f (n - 1) + r + U = _
    ring
  have hL : 0 ≤ L := Finset.sum_nonneg fun j _ => cycleBinomialMass_nonneg K n j
  have hU : 0 ≤ U := Finset.sum_nonneg fun j _ => cycleBinomialMass_nonneg K n j
  have hl₀ : 0 ≤ l := Finset.sum_nonneg fun j _ => cycleBinomialMass_nonneg K n _
  have hcenter : 0 ≤ f (n - 1) := cycleBinomialMass_nonneg K n _
  have hr₁ : r ≤ 1 := by linarith
  have hE : 0 ≤ E := cyclePairedCubicAllowance_nonneg n (R + 1)
  have hskew : |l - r| ≤ E := calc
    _ = |∑ i ∈ pairs, (f (n + i) - f (n - 1 - i))| := by
      rw [Finset.sum_sub_distrib]
      exact abs_sub_comm _ _
    _ ≤ ∑ i ∈ pairs, |f (n + i) - f (n - 1 - i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ pairs, E * f (n + i) := by
      apply Finset.sum_le_sum
      intro i hi
      have hiR : i ≤ R := by have := Finset.mem_Ico.mp hi; omega
      have hallowance : cyclePairedCubicAllowance n i ≤ E := by
        have hi' : (i : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := by exact_mod_cast (show i ≤ R + 1 by omega)
        dsimp [E, cyclePairedCubicAllowance]
        gcongr
      exact (cycleBinomialMass_paired_abs_bound K n i hK hn (by omega)).trans
        (mul_le_mul_of_nonneg_right hallowance (cycleBinomialMass_nonneg K n _))
    _ = E * r := by rw [Finset.mul_sum]
    _ ≤ E := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr₁ hE
  have htail := cycleBinomialMass_interval_tails_le (R := R) hK hn
  change L + U ≤ _ at htail
  rw [hcdf, abs_le]
  obtain ⟨hskewLo, hskewHi⟩ := abs_le.mp hskew
  change -(f (n - 1) + E / 2 + ((n : ℝ) / (((R + 1 : ℕ) : ℝ) ^ 2)) / 2) ≤
      L + l - 1 / 2 ∧ L + l - 1 / 2 ≤
        f (n - 1) + E / 2 + ((n : ℝ) / (((R + 1 : ℕ) : ℝ) ^ 2)) / 2
  constructor <;> linarith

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
