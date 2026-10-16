import GinibreProducts.Model.ScaleComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Dimension suppression at fixed defect

The exponents below use subtraction in the real numbers.  Thus the estimates
remain valid without an ordering assumption on the natural edge and weight
counts.  Positive scaling defect implies decay in the sublinear factor regime.
-/

set_option autoImplicit false
open Filter Topology

namespace GinibreProducts.Estimates
noncomputable section

/-- Raising the dimension-to-factor ratio estimate to a natural power and
multiplying by an arbitrary real power of the edge scale. -/
theorem factorRatio_pow_mul_edgeScale_rpow_le {N K : ℕ}
    (hN : 0 < N) (hK : 0 < K) (h : ℕ) (p : ℝ) :
    ((((K : ℝ) + 1) / (N : ℝ)) ^ h) * edgeScale N K ^ p ≤
      (4 : ℝ) ^ h * edgeScale N K ^ ((-3 / 2 : ℝ) * (h : ℝ) + p) := by
  have hs := edgeScale_pos hN hK
  have hratio : 0 ≤ ((K : ℝ) + 1) / (N : ℝ) := by positivity
  have hb := pow_le_pow_left₀ hratio (factorRatio_edgeScale_bounds hN hK).2 h
  calc
    _ ≤ (4 * edgeScale N K ^ (-3 / 2 : ℝ)) ^ h * edgeScale N K ^ p :=
      mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hs.le _)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast (edgeScale N K ^ (-3 / 2 : ℝ)) h,
        ← Real.rpow_mul hs.le, mul_assoc, ← Real.rpow_add hs]

/-- Fixed-defect scale estimate, with all differences in the exponents taken
in `ℝ` rather than truncated natural subtraction. -/
theorem defect_scaling_le {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    (h E J : ℕ) :
    (N : ℝ) ^ (-(h : ℝ)) * ((K : ℝ) + 1) ^ h *
        edgeScale N K ^ (((E : ℝ) - (J : ℝ)) / 2) ≤
      (4 : ℝ) ^ h *
        edgeScale N K ^ (-((3 : ℝ) * (h : ℝ) - (E : ℝ) + (J : ℝ)) / 2) := by
  have hdim :
      (N : ℝ) ^ (-(h : ℝ)) * ((K : ℝ) + 1) ^ h =
        (((K : ℝ) + 1) / (N : ℝ)) ^ h := by
    rw [Real.rpow_neg (Nat.cast_nonneg N), Real.rpow_natCast, div_pow]
    ring
  calc
    _ = ((((K : ℝ) + 1) / (N : ℝ)) ^ h) *
        edgeScale N K ^ (((E : ℝ) - (J : ℝ)) / 2) := by rw [hdim]
    _ ≤ (4 : ℝ) ^ h *
        edgeScale N K ^ ((-3 / 2 : ℝ) * (h : ℝ) +
          ((E : ℝ) - (J : ℝ)) / 2) :=
      factorRatio_pow_mul_edgeScale_rpow_le hN hK h _
    _ = _ := by
      congr 2
      ring

/-- A positive real scaling defect forces the fixed term to vanish whenever
`K(N)/N` tends to zero. -/
theorem defect_scaling_tendsto_zero {K : ℕ → ℕ}
    (hK : sublinearFactors K) (h E J : ℕ)
    (hdef : 0 < (3 : ℝ) * (h : ℝ) - (E : ℝ) + (J : ℝ)) :
    Tendsto (fun N : ℕ =>
      (N : ℝ) ^ (-(h : ℝ)) * ((K N : ℝ) + 1) ^ h *
        edgeScale N (K N) ^ (((E : ℝ) - (J : ℝ)) / 2))
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun N : ℕ =>
      edgeScale N (K N) ^
        (-((3 : ℝ) * (h : ℝ) - (E : ℝ) + (J : ℝ)) / 2))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (half_pos hdef)).comp (edgeScale_tendsto_atTop hK)
  have hmajor : Tendsto (fun N : ℕ =>
      (4 : ℝ) ^ h * edgeScale N (K N) ^
        (-((3 : ℝ) * (h : ℝ) - (E : ℝ) + (J : ℝ)) / 2))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul ((4 : ℝ) ^ h)
  apply squeeze_zero' _ _ hmajor
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hs := edgeScale_pos hN (hK.1 N hN)
    exact mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
        (pow_nonneg (by positivity : (0 : ℝ) ≤ (K N : ℝ) + 1) h))
      (Real.rpow_nonneg hs.le _)
  · filter_upwards [eventually_gt_atTop 0] with N hN
    exact defect_scaling_le hN (hK.1 N hN) h E J

/-- Natural-number form of strict scaling defect. -/
theorem defect_scaling_tendsto_zero_of_lt {K : ℕ → ℕ}
    (hK : sublinearFactors K) (h E J : ℕ) (hdef : E < 3 * h + J) :
    Tendsto (fun N : ℕ =>
      (N : ℝ) ^ (-(h : ℝ)) * ((K N : ℝ) + 1) ^ h *
        edgeScale N (K N) ^ (((E : ℝ) - (J : ℝ)) / 2))
      atTop (𝓝 0) := by
  apply defect_scaling_tendsto_zero hK h E J
  have hcast : (E : ℝ) < (3 : ℝ) * (h : ℝ) + (J : ℝ) := by
    exact_mod_cast hdef
  linarith

end
end GinibreProducts.Estimates

