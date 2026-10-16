import GinibreProducts.Series.ChainCriticalMass
import Mathlib.Analysis.Complex.Exponential

/-! Uniform bounds for actual critical tree powers with exponents of order K. -/

set_option autoImplicit false

namespace GinibreProducts.Decorations

theorem rho_le_inverse_colorCount {K : ℕ} (hK : 0 < K) :
    rho K ≤ 1 / ((K : ℝ) + 1) := by
  calc
    rho K = rho K * 1 := (mul_one _).symm
    _ ≤ rho K * tau K ^ K :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ (one_le_tau hK)) (rho_pos hK).le
    _ = _ := rho_mul_tau_pow_K hK

theorem tau_eq_one_add_inv {K : ℕ} (hK : 0 < K) :
    tau K = 1 + (K : ℝ)⁻¹ := by
  have hk : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  unfold tau
  field_simp [hk]

theorem tau_le_exp_inv {K : ℕ} (hK : 0 < K) :
    tau K ≤ Real.exp (K : ℝ)⁻¹ := by
  rw [tau_eq_one_add_inv hK, add_comm]
  exact Real.add_one_le_exp _

/-- The bound is uniform in the product length K and in the actual
integer exponent, provided the latter is at most C(K+1). -/
theorem tau_pow_le_exp_two_mul {K C ν : ℕ} (hK : 0 < K)
    (hν : ν ≤ C * (K + 1)) :
    tau K ^ ν ≤ Real.exp (2 * (C : ℝ)) := by
  have hk : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hk1 : (1 : ℝ) ≤ K := by exact_mod_cast (Nat.succ_le_of_lt hK)
  have hνR : (ν : ℝ) ≤ (C : ℝ) * ((K : ℝ) + 1) := by exact_mod_cast hν
  have hdiv : (ν : ℝ) / K ≤ 2 * (C : ℝ) := by
    apply (div_le_iff₀ hk).mpr
    nlinarith [mul_nonneg (Nat.cast_nonneg C) (sub_nonneg.mpr hk1)]
  calc
    tau K ^ ν ≤ (Real.exp (K : ℝ)⁻¹) ^ ν :=
      pow_le_pow_left₀ (tau_pos hK).le (tau_le_exp_inv hK) _
    _ = Real.exp ((ν : ℝ) / K) := by
      rw [← Real.exp_nat_mul]
      congr 1
    _ ≤ Real.exp (2 * (C : ℝ)) := Real.exp_le_exp.mpr hdiv

end GinibreProducts.Decorations
