import GinibreProducts.Decorations.CriticalCornerMatrix
import GinibreProducts.Decorations.CriticalTreeBounds
import GinibreProducts.Estimates.EndpointKernelBounds

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations

theorem endpointCriticalMass_bound {K c : ℕ} (hK : 0 < K) (hc : c ≤ K) (i : Fin 2) :
    endpointCriticalMass K c i ≤ Real.exp 2 * (if i = 0 then (K : ℝ) + 1 else 1) := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  by_cases hi : i = 0
  · simp only [endpointCriticalMass, if_pos hi]
    have hτ : tau K ^ c ≤ Real.exp 2 := by
      simpa using (tau_pow_le_exp_two_mul (C := 1) hK (by omega : c ≤ 1 * (K + 1)))
    have hc' : (c : ℝ) ≤ K := Nat.cast_le.mpr hc
    calc
      _ ≤ ((K : ℝ) + 1) * Real.exp 2 :=
        mul_le_mul (by linarith) hτ (pow_nonneg (tau_pos hK).le _) (by positivity)
      _ = _ := mul_comm _ _
  · simp only [endpointCriticalMass, if_neg hi, mul_one]
    have hτ : 1 ≤ tau K ^ (c + 1) := one_le_pow₀ (one_le_tau hK)
    have hratio : ((K : ℝ) - c) / K ≤ 1 :=
      (div_le_one hK').mpr (sub_le_self _ (Nat.cast_nonneg c))
    exact ((div_le_one (zero_lt_one.trans_le hτ)).mpr (hratio.trans hτ)).trans
      (Real.one_le_exp (by norm_num))

end GinibreProducts.Decorations

namespace GinibreProducts.Estimates

/-- The coefficient asymptotic and vertex matrix use the same endpoint mass. -/
theorem edgeEndpointMass_eq_endpointCriticalMass {K : ℕ} (hK : 0 < K) (s : EdgeState K) :
    edgeEndpointMass K s = if s.2 then Decorations.endpointCriticalMass K s.1.val 1
      else Decorations.endpointCriticalMass K (s.1.val + 1) 0 := by
  rcases s with ⟨i, b⟩
  cases b
  · simpa [Decorations.endpointCriticalMass] using edgeEndpointMass_decreasing hK i
  · simp only [if_true]
    rw [edgeEndpointMass_increasing_sum hK]
    calc
      _ = tau K * ((rho K * rho K) * (tau K * tau K) ^ (K - i.val) *
            ∑ j ∈ Finset.Ici i, thetaLower (j.val + 1) (tau K) (tau K)) := by
        simp_rw [thetaLower_self, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        simp only [pow_mul, pow_two]
        ring
      _ = _ := Decorations.endpointCriticalMass_up_eval hK i

theorem edgeEndpointMass_nonneg {K : ℕ} (hK : 0 < K) (s : EdgeState K) :
    0 ≤ edgeEndpointMass K s := by
  rw [edgeEndpointMass_eq_endpointCriticalMass hK]
  rcases s with ⟨i, b⟩
  cases b
  · simpa using Decorations.endpointCriticalMass_nonneg hK (Nat.succ_le_of_lt i.isLt) 0
  · simpa using Decorations.endpointCriticalMass_nonneg hK i.isLt.le 1

theorem edgeEndpointMass_bound {K : ℕ} (hK : 0 < K) (s : EdgeState K) :
    edgeEndpointMass K s ≤ Real.exp 2 * (if s.2 then 1 else (K : ℝ) + 1) := by
  rw [edgeEndpointMass_eq_endpointCriticalMass hK]
  rcases s with ⟨i, b⟩
  cases b
  · simpa using Decorations.endpointCriticalMass_bound hK (Nat.succ_le_of_lt i.isLt) 0
  · simpa using Decorations.endpointCriticalMass_bound hK i.isLt.le 1

end GinibreProducts.Estimates
