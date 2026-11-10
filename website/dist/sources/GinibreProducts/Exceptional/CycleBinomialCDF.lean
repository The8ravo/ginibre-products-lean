import GinibreProducts.Exceptional.CycleCoefficients
import GinibreProducts.Estimates.BinomialCDF
import GinibreProducts.Model.Definitions
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The normalized one-face cycle coefficient is half a binomial lower tail. -/

set_option autoImplicit false

namespace GinibreProducts

noncomputable section

/-- The exceptional one-face cycle coefficient is exactly half the measured
binomial lower tail, with the manuscript's edge normalization. -/
theorem oneFaceCycleCoefficient_eq_half_binomialCDF (K n : ℕ)
    (hK : 0 < K) :
    (lambda K)⁻¹ ^ n * (oneFaceCycleCoefficient K n : ℝ) =
      (1 / 2 : ℝ) * cycleBinomialCDF K n := by
  by_cases hn : 2 ≤ n
  · let a : ℝ := (K : ℝ) + 1
    let t := cycleTrials K n
    have ha : a ≠ 0 := ne_of_gt (add_pos (Nat.cast_pos.mpr hK) zero_lt_one)
    have ht : t + 1 = (K + 1) * n := by
      have hpos : 0 < (K + 1) * n := Nat.mul_pos (Nat.succ_pos K) (by omega)
      exact Nat.sub_add_cancel hpos
    have hprob : 1 - 1 / a = (K : ℝ) / a := by
      field_simp [ha]
      simp [a]
    have hlam : (lambda K)⁻¹ ^ n = (K : ℝ) ^ (K * n) / a ^ (t + 1) := by
      rw [ht]
      simp only [lambda, a, inv_div, div_pow, ← pow_mul]
    rw [cycleBinomialCDF_eq_sum,
      ← Finset.sum_range_reflect (cycleBinomialMass K n) (n - 1),
      oneFaceCycleCoefficient]
    push_cast
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    let i := n - 2 - j
    have hi : n - 1 - 1 - j = i := by dsimp [i]; omega
    have hit : i ≤ t := by dsimp [i, t, cycleTrials]; rw [Nat.add_mul]; omega
    have hexp : t - i = K * n + j + 1 := by
      dsimp [i, t, cycleTrials]
      rw [Nat.add_mul]
      omega
    have hden : a ^ i * a ^ (t - i) = a ^ t := by
      rw [← pow_add, Nat.add_sub_of_le hit]
    rw [hi]
    change ((lambda K)⁻¹ ^ n * ((K : ℝ) * a / 2)) *
        ((K : ℝ) ^ j * (t.choose i : ℝ)) = (1 / 2 : ℝ) * cycleBinomialMass K n i
    calc
      _ = (1 / 2 : ℝ) * ((t.choose i : ℝ) * (K : ℝ) ^ (t - i) / a ^ t) := by
        rw [hlam, hexp, pow_succ a, pow_succ (K : ℝ), pow_add (K : ℝ)]
        field_simp [ha]
      _ = _ := by
        unfold cycleBinomialMass
        rw [cycleSuccessProb_coe]
        change _ = (1 / 2 : ℝ) * ((t.choose i : ℝ) * (1 / a) ^ i *
          (1 - 1 / a) ^ (t - i))
        rw [hprob, div_pow, div_pow, one_pow, ← hden]
        field_simp [ha]
  · have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl | rfl <;>
      simp [oneFaceCycleCoefficient, cycleBinomialCDF_eq_sum]

/-- The direct cycle consequence of a uniform half-CDF theorem. The
exceptional coefficient tends to one quarter of the edge normalization. -/
theorem oneFaceCycleCoefficient_uniform_quarter
    (hHalf : UniformCycleBinomialHalf) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in Filter.atTop, ∀ K : ℕ, 0 < K →
        |(lambda K)⁻¹ ^ n * (oneFaceCycleCoefficient K n : ℝ) -
          (1 / 4 : ℝ)| < ε := by
  intro ε hε
  filter_upwards [hHalf (2 * ε) (by positivity)] with n hn K hK
  rw [oneFaceCycleCoefficient_eq_half_binomialCDF K n hK]
  have hlin :
      (1 / 2 : ℝ) * cycleBinomialCDF K n - 1 / 4 =
        (1 / 2 : ℝ) * (cycleBinomialCDF K n - 1 / 2) := by ring
  rw [hlin, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc
    (1 / 2 : ℝ) * |cycleBinomialCDF K n - 1 / 2| <
        (1 / 2 : ℝ) * (2 * ε) :=
      mul_lt_mul_of_pos_left (hn K hK) (by norm_num)
    _ = ε := by ring

end

end GinibreProducts
