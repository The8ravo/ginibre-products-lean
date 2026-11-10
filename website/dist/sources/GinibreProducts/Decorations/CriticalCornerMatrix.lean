import GinibreProducts.Decorations.TwoStateColorSum
import GinibreProducts.Ribbon.EndpointCorner
import GinibreProducts.Series.CriticalMass
import GinibreProducts.Series.Theta
import Mathlib.Order.Interval.Finset.Fin

/-! Critical corner factors in the endpoint-state reconstruction. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations
noncomputable section

open Ribbon.CornerFactors

/-- Critical endpoint masses in decreasing, increasing order. At an extreme
color the forbidden direction has weight zero. -/
def endpointCriticalMass (K c : ℕ) (i : Fin 2) : ℝ :=
  if i = 0 then (c : ℝ) * tau K ^ c
  else (((K : ℝ) - c) / K) / tau K ^ (c + 1)

@[simp] theorem endpointCriticalMass_forbidden_decreasing (K : ℕ) :
    endpointCriticalMass K 0 0 = 0 := by
  simp [endpointCriticalMass]

@[simp] theorem endpointCriticalMass_forbidden_increasing (K : ℕ) :
    endpointCriticalMass K K 1 = 0 := by
  simp [endpointCriticalMass]

theorem endpointCriticalMass_nonneg {K c : ℕ} (hK : 0 < K) (hc : c ≤ K) (i : Fin 2) :
    0 ≤ endpointCriticalMass K c i := by
  have hc' : (c : ℝ) ≤ K := Nat.cast_le.mpr hc
  unfold endpointCriticalMass
  split
  · exact mul_nonneg (Nat.cast_nonneg c) (pow_nonneg (tau_pos hK).le c)
  · exact div_nonneg (div_nonneg (sub_nonneg.mpr hc') (Nat.cast_nonneg K))
      (pow_nonneg (tau_pos hK).le _)

/-- The passage at a vertex specified by two outward signs. -/
def signedCorner (c : ℕ) (i j : Fin 2) : Corner :=
  fromOutward c (decide (i = 0)) (decide (j = 0))

/-- The tail of the endpoint polynomial telescopes at the critical tree value. -/
theorem endpoint_critical_tail_sum {K : ℕ} (hK : 0 < K) (i : Fin K) :
    (∑ j ∈ Finset.Ici i, ((j.val : ℝ) + 1) * tau K ^ j.val) =
      (K : ℝ) * ((K : ℝ) - i.val) * tau K ^ i.val := by
  let f (j : ℕ) := (K : ℝ) * ((K : ℝ) - j) * tau K ^ j
  have hstep (j : ℕ) :
      ((j : ℝ) + 1) * tau K ^ j = (-f (j + 1)) - (-f j) := by
    have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    have htau : (K : ℝ) * tau K = (K : ℝ) + 1 := by
      change (K : ℝ) * (((K : ℝ) + 1) / K) = _
      field_simp
    simp only [f, Nat.cast_add, Nat.cast_one, pow_succ]
    calc
      _ = ((K : ℝ) * ((K : ℝ) - j) -
          ((K : ℝ) - (j + 1)) * ((K : ℝ) + 1)) * tau K ^ j := by ring
      _ = _ := by rw [← htau]; ring
  calc
    _ = ∑ j ∈ Finset.Ico i.val K, ((j : ℝ) + 1) * tau K ^ j := by
      rw [← Fin.map_valEmbedding_Ici, Finset.sum_map]
      rfl
    _ = ∑ j ∈ Finset.Ico i.val K, ((-f (j + 1)) - (-f j)) := by
      simp only [hstep]
    _ = _ := by
      rw [Finset.sum_Ico_sub (f := fun j => -f j) i.isLt.le]
      simp [f]

/-- Substitute the critical values into the increasing endpoint polynomial. -/
theorem endpointCriticalMass_up_eval {K : ℕ} (hK : 0 < K) (i : Fin K) :
    tau K * ((rho K * rho K) * (tau K * tau K) ^ (K - i.val) *
      ∑ j ∈ Finset.Ici i, thetaLower (j.val + 1) (tau K) (tau K)) =
      endpointCriticalMass K i.val 1 := by
  have hτ : tau K ^ (i.val + 1) ≠ 0 := pow_ne_zero _ (tau_pos hK).ne'
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hExp : 1 + 2 * (K - i.val) + i.val + (i.val + 1) = (K + 1) * 2 := by
    have := i.isLt
    omega
  simp only [endpointCriticalMass, show (1 : Fin 2) ≠ 0 by decide, if_false]
  apply (eq_div_iff hτ).mpr
  simp_rw [thetaLower_self, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [endpoint_critical_tail_sum hK]
  calc
    _ = rho K ^ 2 * ((K : ℝ) * ((K : ℝ) - i.val)) *
          (tau K ^ 1 * tau K ^ (2 * (K - i.val)) * tau K ^ i.val *
            tau K ^ (i.val + 1)) := by
      simp only [pow_one, pow_mul, pow_two]
      ring
    _ = (rho K * tau K ^ (K + 1)) ^ 2 * ((K : ℝ) * ((K : ℝ) - i.val)) := by
      rw [← pow_add, ← pow_add, ← pow_add, hExp, pow_mul, mul_pow]
      ring
    _ = _ := by rw [rho_mul_tau_pow hK]; field_simp

private theorem upper_factor_critical {K c : ℕ} (hK : 0 < K) (hc : c ≤ K) :
    rho K * tau K ^ (K - c + 1) = (K : ℝ)⁻¹ / tau K ^ c := by
  apply (eq_div_iff (pow_ne_zero _ (tau_pos hK).ne')).mpr
  rw [mul_assoc, ← pow_add, show K - c + 1 + c = K + 1 by omega]
  simpa only [one_div] using rho_mul_tau_pow hK

private theorem criticalVertexMatrix_nonneg {K c : ℕ} (hc : c ≤ K) (i j : Fin 2) :
    0 ≤ criticalVertexMatrix K c i j := by
  have hc' : (c : ℝ) ≤ K := Nat.cast_le.mpr hc
  fin_cases i <;> fin_cases j <;> simp [criticalVertexMatrix] <;> positivity

/-- Distributing the square roots of adjacent endpoint masses turns the
critical corner table into the two-state matrix. -/
theorem sideFactor_mul_sqrt_endpointCriticalMass {K c : ℕ}
    (hK : 0 < K) (hc : c ≤ K) (i j : Fin 2) :
    sideFactor K (rho K) (tau K) (signedCorner c i j) *
      Real.sqrt (endpointCriticalMass K c i) * Real.sqrt (endpointCriticalMass K c j) =
      criticalVertexMatrix K c i j := by
  have hτ : 0 < tau K := tau_pos hK
  have hρ : 0 < rho K := rho_pos hK
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hc' : (c : ℝ) ≤ K := Nat.cast_le.mpr hc
  have hi := endpointCriticalMass_nonneg hK hc i
  have hj := endpointCriticalMass_nonneg hK hc j
  have hC : 0 ≤ sideFactor K (rho K) (tau K) (signedCorner c i j) := by
    unfold sideFactor
    positivity
  have hleft := mul_nonneg
    (mul_nonneg hC (Real.sqrt_nonneg (endpointCriticalMass K c i)))
    (Real.sqrt_nonneg (endpointCriticalMass K c j))
  apply (sq_eq_sq₀ hleft (criticalVertexMatrix_nonneg hc i j)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hi, Real.sq_sqrt hj]
  have htau : tau K = ((K : ℝ) + 1) / K := rfl
  have htau_mul : (K : ℝ) * tau K = (K : ℝ) + 1 := by
    rw [htau]
    field_simp
  have hoff : 0 ≤ ((K : ℝ) + 1) * c * ((K : ℝ) - c) := by positivity
  fin_cases i <;> fin_cases j <;>
    simp [sideFactor, signedCorner, fromOutward, upperIndicator, exposed, endpointCriticalMass,
      criticalVertexMatrix, div_pow, Real.sq_sqrt hoff, upper_factor_critical hK hc]
  · field_simp [hK'.ne', hτ.ne']
  · rw [pow_succ (tau K) c, ← htau_mul]
    field_simp [hK'.ne', hτ.ne']
  · rw [pow_succ (tau K) c, ← htau_mul]
    field_simp [hK'.ne', hτ.ne']
  · field_simp [hK'.ne', hτ.ne']

/-- The critical product at an unmarked trivalent vertex, after summing its
three independent outward signs. -/
theorem trivalent_endpointColorSum {K c : ℕ} (hK : 0 < K) (hc : c ≤ K) :
    (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
      endpointCriticalMass K c i * endpointCriticalMass K c j * endpointCriticalMass K c k *
        (sideFactor K (rho K) (tau K) (signedCorner c i j) *
          sideFactor K (rho K) (tau K) (signedCorner c j k) *
          sideFactor K (rho K) (tau K) (signedCorner c k i))) =
      criticalVertexSignSum K c false := by
  simp only [criticalVertexSignSum, Bool.false_eq_true, if_false]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [← sideFactor_mul_sqrt_endpointCriticalMass hK hc i j,
    ← sideFactor_mul_sqrt_endpointCriticalMass hK hc j k,
    ← sideFactor_mul_sqrt_endpointCriticalMass hK hc k i]
  conv_lhs =>
    rw [← Real.sq_sqrt (endpointCriticalMass_nonneg hK hc i),
      ← Real.sq_sqrt (endpointCriticalMass_nonneg hK hc j),
      ← Real.sq_sqrt (endpointCriticalMass_nonneg hK hc k)]
  ring

/-- The critical product at a bivalent vertex with one specified mark. -/
theorem markedBivalent_endpointColorSum {K c : ℕ} (hK : 0 < K) (hc : c ≤ K) :
    (∑ i : Fin 2, ∑ j : Fin 2, endpointCriticalMass K c i * endpointCriticalMass K c j *
      ((exposed K (signedCorner c i j) : ℝ) *
        sideFactor K (rho K) (tau K) (signedCorner c i j) *
        sideFactor K (rho K) (tau K) (signedCorner c j i))) =
      criticalVertexSignSum K c true := by
  simp only [criticalVertexSignSum, if_true]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hslot : (cornerSlotMatrix K c i j : ℝ) = exposed K (signedCorner c i j) := by
    fin_cases i <;> fin_cases j <;> simp [signedCorner, fromOutward, exposed, cornerSlotMatrix]
  rw [hslot, ← sideFactor_mul_sqrt_endpointCriticalMass hK hc i j,
    ← sideFactor_mul_sqrt_endpointCriticalMass hK hc j i]
  conv_lhs =>
    rw [← Real.sq_sqrt (endpointCriticalMass_nonneg hK hc i),
      ← Real.sq_sqrt (endpointCriticalMass_nonneg hK hc j)]
  ring

end
end GinibreProducts.Decorations
