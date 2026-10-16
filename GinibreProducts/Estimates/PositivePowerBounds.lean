import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Elementary power bounds used to make simplex boundary estimates uniform
over a compact interval of positive side lengths. -/

set_option autoImplicit false

namespace GinibreProducts.Estimates

/-- A real power on a positive interval is bounded by its endpoint values. -/
theorem rpow_le_max_endpoints {ε M L : ℝ} (e : ℝ)
    (hε : 0 < ε) (hL : ε ≤ L) (hM : L ≤ M) :
    L ^ e ≤ max (ε ^ e) (M ^ e) := by
  rcases le_total (0 : ℝ) e with he | he
  · exact (Real.rpow_le_rpow (hε.le.trans hL) hM he).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hε hL he).trans (le_max_left _ _)

/-- Rescaling a boundary width costs at most a uniform fourth-root factor. -/
theorem quarter_div_le_uniform {ε L η : ℝ}
    (hε : 0 < ε) (hL : ε ≤ L) (hη : 0 ≤ η) :
    (2 * η / L) ^ ((1 : ℝ) / 4) ≤
      2 * ε ^ (-((1 : ℝ) / 4)) * η ^ ((1 : ℝ) / 4) := by
  have hLpos : 0 < L := hε.trans_le hL
  have htwo : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 :=
    Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have hscale : L ^ (-((1 : ℝ) / 4)) ≤ ε ^ (-((1 : ℝ) / 4)) :=
    Real.rpow_le_rpow_of_nonpos hε hL (by norm_num)
  have hηpow : 0 ≤ η ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hη _
  calc
    (2 * η / L) ^ ((1 : ℝ) / 4) =
        ((2 : ℝ) ^ ((1 : ℝ) / 4) * η ^ ((1 : ℝ) / 4)) *
          L ^ (-((1 : ℝ) / 4)) := by
      rw [Real.div_rpow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hη) hLpos.le,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hη,
        Real.rpow_neg hLpos.le, div_eq_mul_inv]
    _ ≤ (2 * η ^ ((1 : ℝ) / 4)) * ε ^ (-((1 : ℝ) / 4)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right htwo hηpow) hscale
        (Real.rpow_nonneg hLpos.le _) (mul_nonneg (by norm_num) hηpow)
    _ = 2 * ε ^ (-((1 : ℝ) / 4)) * η ^ ((1 : ℝ) / 4) := by ring

/-- The global cutoff keeps every rescaled boundary width below the pivot. -/
theorem small_cutoff_div_lt_pivot {ε L η B D : ℝ}
    (hε : 0 < ε) (hL : ε ≤ L) (hB : 0 < B) (hD : 0 < D)
    (hDB : D ≤ B) (hη : 0 ≤ η) (hηB : η ≤ ε / (4 * B)) :
    2 * η / L < D⁻¹ := by
  have hLpos : 0 < L := hε.trans_le hL
  have hfourB : 0 < 4 * B := mul_pos (by norm_num) hB
  have hcut : η * (4 * B) ≤ ε := (le_div_iff₀ hfourB).mp hηB
  have hdim : η * D ≤ η * B := mul_le_mul_of_nonneg_left hDB hη
  rw [← one_div, div_lt_div_iff₀ hLpos hD]
  nlinarith [hcut, hdim]

end GinibreProducts.Estimates
