import Mathlib.Analysis.Complex.Exponential
import GinibreProducts.Series.FussCoefficients
import GinibreProducts.Model.Scales
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Critical value of the Fuss--Catalan series

The coefficients used here are the recursively constructed coefficients, whose
closed binomial formula is proved in `FussCoefficients`.  Bounded nonnegative
partial sums prove convergence at the critical point.  The Cauchy product then
transports the formal tree equation to an actual equation for the convergent
sum.  Its unique solution below the critical supersolution is `tau K`.
-/

set_option autoImplicit false
open scoped BigOperators
namespace GinibreProducts
noncomputable section
open PowerSeries

lemma rho_mul_tau_pow {K : ℕ} (hK : 0 < K) :
    rho K * tau K ^ (K + 1) = 1 / (K : ℝ) := by
  have hk : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  have hkp : (K : ℝ) + 1 ≠ 0 := by positivity
  simp only [rho, lambda, tau, inv_div, div_pow]
  rw [pow_succ (K : ℝ) K]
  field_simp [hk, hkp]

lemma rho_mul_tau_pow_K {K : ℕ} (hK : 0 < K) :
    rho K * tau K ^ K = 1 / ((K : ℝ) + 1) := by
  have hk : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  have hkp : (K : ℝ) + 1 ≠ 0 := by positivity
  simp only [rho, lambda, tau, inv_div, div_pow]
  rw [pow_succ ((K : ℝ) + 1) K]
  field_simp [hk, hkp]

lemma tau_fixedpoint {K : ℕ} (hK : 0 < K) :
    tau K = 1 + rho K * tau K ^ (K + 1) := by
  rw [rho_mul_tau_pow hK]
  have hk : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  unfold tau
  field_simp [hk]

/-- Actual weighted coefficients of a power of the formal tree series. -/
def criticalPowerTerm (K ν n : ℕ) : ℝ :=
  ((coeff n (fussCatalanSeries K ^ ν) : ℕ) : ℝ) * rho K ^ n

@[simp] lemma criticalPowerTerm_zero_index (K ν : ℕ) :
    criticalPowerTerm K ν 0 = 1 := by
  simp [criticalPowerTerm, coeff_zero_eq_constantCoeff_apply]

lemma criticalPowerTerm_nonneg {K : ℕ} (hK : 0 < K) (ν n : ℕ) :
    0 ≤ criticalPowerTerm K ν n := by
  unfold criticalPowerTerm
  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (rho_pos hK).le _)

lemma criticalPowerTerm_succ_exp (K ν n : ℕ) :
    criticalPowerTerm K (ν + 1) (n + 1) =
      criticalPowerTerm K ν (n + 1) +
        rho K * criticalPowerTerm K (ν + (K + 1)) n := by
  unfold criticalPowerTerm
  rw [coeff_fussCatalanSeries_pow_recurrence]
  push_cast
  rw [pow_succ (rho K) n]
  ring

lemma criticalPowerTerm_partial_recurrence (K ν n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), criticalPowerTerm K (ν + 1) i) =
      (∑ i ∈ Finset.range (n + 1), criticalPowerTerm K ν i) +
        rho K * ∑ i ∈ Finset.range n, criticalPowerTerm K (ν + (K + 1)) i := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp_rw [criticalPowerTerm_succ_exp]
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  simp only [criticalPowerTerm_zero_index]
  ring

/-- A finite truncation of every power is dominated by the corresponding power
of the critical supersolution.  Both induction parameters are essential. -/
theorem criticalPowerTerm_partial_le {K : ℕ} (hK : 0 < K) (n ν : ℕ) :
    (∑ i ∈ Finset.range n, criticalPowerTerm K ν i) ≤ tau K ^ ν := by
  induction n generalizing ν with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact pow_nonneg (tau_pos hK).le ν
  | succ n ihn =>
    induction ν with
    | zero =>
      simp [criticalPowerTerm, coeff_one, ite_mul]
    | succ ν ihν =>
      rw [criticalPowerTerm_partial_recurrence]
      calc
        _ ≤ tau K ^ ν + rho K * tau K ^ (ν + (K + 1)) :=
          add_le_add ihν (mul_le_mul_of_nonneg_left (ihn (ν + (K + 1))) (rho_pos hK).le)
        _ = tau K ^ ν * (1 + rho K * tau K ^ (K + 1)) := by
          rw [pow_add]
          ring
        _ = tau K ^ ν * tau K := by rw [← tau_fixedpoint hK]
        _ = tau K ^ (ν + 1) := (pow_succ _ _).symm

/-- Convergence at the critical point follows from bounded nonnegative partial
sums, rather than from a presumed evaluation of the series. -/
theorem summable_criticalPowerTerm {K : ℕ} (hK : 0 < K) (ν : ℕ) :
    Summable (criticalPowerTerm K ν) :=
  summable_of_sum_range_le (criticalPowerTerm_nonneg hK ν)
    (fun n => criticalPowerTerm_partial_le hK n ν)

theorem tsum_criticalPowerTerm_le {K : ℕ} (hK : 0 < K) (ν : ℕ) :
    (∑' n, criticalPowerTerm K ν n) ≤ tau K ^ ν :=
  Real.tsum_le_of_sum_range_le (criticalPowerTerm_nonneg hK ν)
    (fun n => criticalPowerTerm_partial_le hK n ν)

lemma criticalPowerTerm_cauchy (K ν n : ℕ) :
    criticalPowerTerm K (ν + 1) n =
      ∑ p ∈ Finset.antidiagonal n,
        criticalPowerTerm K ν p.1 * criticalPowerTerm K 1 p.2 := by
  unfold criticalPowerTerm
  simp only [pow_one]
  rw [pow_succ, coeff_mul, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Nat.cast_mul]
  have hn : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  rw [← hn, pow_add]
  ring

/-- Evaluating a power agrees with the power of the convergent evaluation. -/
theorem tsum_criticalPowerTerm_pow {K : ℕ} (hK : 0 < K) (ν : ℕ) :
    (∑' n, criticalPowerTerm K ν n) =
      (∑' n, criticalPowerTerm K 1 n) ^ ν := by
  induction ν with
  | zero => simp [criticalPowerTerm, coeff_one, ite_mul]
  | succ ν ih =>
    have hf := summable_criticalPowerTerm hK ν
    have hg := summable_criticalPowerTerm hK 1
    have hfg := hf.mul_of_nonneg hg (criticalPowerTerm_nonneg hK ν)
      (criticalPowerTerm_nonneg hK 1)
    calc
      _ = (∑' n, criticalPowerTerm K ν n) *
          (∑' n, criticalPowerTerm K 1 n) := by
        rw [hf.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg hfg]
        exact tsum_congr (fun n => criticalPowerTerm_cauchy K ν n)
      _ = _ := by rw [ih, pow_succ]

lemma criticalPowerTerm_one_succ (K n : ℕ) :
    criticalPowerTerm K 1 (n + 1) = rho K * criticalPowerTerm K (K + 1) n := by
  unfold criticalPowerTerm
  simp only [pow_one, coeff_fussCatalanSeries]
  rw [fussCatalanCoefficient_succ, pow_succ (rho K) n]
  ring

/-- The formal fixed point equation holds for the actual convergent critical
sum. -/
theorem tsum_criticalPowerTerm_fixedpoint {K : ℕ} (hK : 0 < K) :
    (∑' n, criticalPowerTerm K 1 n) =
      1 + rho K * (∑' n, criticalPowerTerm K 1 n) ^ (K + 1) := by
  have hs := summable_criticalPowerTerm hK 1
  calc
    _ = criticalPowerTerm K 1 0 + ∑' n, criticalPowerTerm K 1 (n + 1) :=
      hs.tsum_eq_zero_add
    _ = 1 + ∑' n, rho K * criticalPowerTerm K (K + 1) n := by
      simp_rw [criticalPowerTerm_zero_index, criticalPowerTerm_one_succ]
    _ = 1 + rho K * ∑' n, criticalPowerTerm K (K + 1) n := by
      rw [(summable_criticalPowerTerm hK (K + 1)).tsum_mul_left]
    _ = _ := by rw [tsum_criticalPowerTerm_pow hK]

/-- Strict form of the tangent-line bound below the critical point. -/
lemma strictCriticalTangent (k : ℕ) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ((k : ℝ) + 2) * y < ((k : ℝ) + 1) + y ^ (k + 2) := by
  have hBernoulli := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ y by linarith) (k + 1)
  have hweighted := mul_le_mul_of_nonneg_right hBernoulli hy0
  rw [← pow_succ y (k + 1)] at hweighted
  push_cast at hweighted
  have hsquare : 0 < ((k : ℝ) + 1) * (1 - y) ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_pos (sub_pos.mpr hy1))
  nlinarith only [hweighted, hsquare]

lemma normalizedCritical_unique (K : ℕ) (hK : 0 < K) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (heq : ((K : ℝ) + 1) * y = (K : ℝ) + y ^ (K + 1)) :
    y = 1 := by
  by_contra hne
  have hlt : y < 1 := lt_of_le_of_ne hy1 hne
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  have hstrict := strictCriticalTangent k hy0 hlt
  have heq' : ((k : ℝ) + 2) * y =
      ((k : ℝ) + 1) + y ^ (k + 2) := by
    have hexp : k + 1 + 1 = k + 2 := by omega
    rw [hexp] at heq
    push_cast at heq
    nlinarith only [heq]
  exact (ne_of_lt hstrict) heq'

/-- The actual real fixed point below the critical supersolution is unique. -/
theorem critical_fixedpoint_unique {K : ℕ} (hK : 0 < K) {x : ℝ}
    (hx0 : 0 ≤ x) (hxt : x ≤ tau K)
    (heq : x = 1 + rho K * x ^ (K + 1)) : x = tau K := by
  let y : ℝ := x / tau K
  have ht := tau_pos hK
  have hy0 : 0 ≤ y := div_nonneg hx0 ht.le
  have hy1 : y ≤ 1 := (div_le_one ht).mpr hxt
  have hyx : y * tau K = x := div_mul_cancel₀ x ht.ne'
  have hEq : y * tau K = 1 + (1 / (K : ℝ)) * y ^ (K + 1) := by
    calc
      _ = x := hyx
      _ = 1 + rho K * x ^ (K + 1) := heq
      _ = 1 + (rho K * tau K ^ (K + 1)) * y ^ (K + 1) := by
        rw [← hyx, mul_pow]
        ring
      _ = _ := by rw [rho_mul_tau_pow hK]
  have hk : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  have hnorm : ((K : ℝ) + 1) * y = (K : ℝ) + y ^ (K + 1) := by
    dsimp only [tau] at hEq
    field_simp [hk] at hEq
    nlinarith only [hEq]
  have hy : y = 1 := normalizedCritical_unique K hK hy0 hy1 hnorm
  rw [hy, one_mul] at hyx
  exact hyx.symm

/-- Critical mass of the convergent Fuss--Catalan coefficient series.  In
particular, this is an evaluation theorem rather than a definition of mass. -/
theorem tsum_fussCatalan_critical {K : ℕ} (hK : 0 < K) :
    (∑' n : ℕ, (fussCatalanCoefficient K n : ℝ) * rho K ^ n) = tau K := by
  have hmass : (∑' n, criticalPowerTerm K 1 n) = tau K :=
    critical_fixedpoint_unique hK (tsum_nonneg (criticalPowerTerm_nonneg hK 1))
      (by simpa only [pow_one] using tsum_criticalPowerTerm_le hK 1)
      (tsum_criticalPowerTerm_fixedpoint hK)
  simpa [criticalPowerTerm] using hmass

/-- Every formal power has the corresponding actual critical mass. -/
theorem tsum_fussCatalan_pow_critical {K : ℕ} (hK : 0 < K) (ν : ℕ) :
    (∑' n : ℕ, ((coeff n (fussCatalanSeries K ^ ν) : ℕ) : ℝ) * rho K ^ n) =
      tau K ^ ν := by
  change (∑' n, criticalPowerTerm K ν n) = tau K ^ ν
  rw [tsum_criticalPowerTerm_pow hK]
  congr 1
  simpa [criticalPowerTerm] using tsum_fussCatalan_critical hK

theorem tsum_fussCatalanSeriesOver_pow_critical {K : ℕ} (hK : 0 < K) (ν : ℕ) :
    (∑' n : ℕ, coeff n (fussCatalanSeriesOver ℝ K ^ ν) * rho K ^ n) =
      tau K ^ ν := by
  simpa only [coeff_fussCatalanSeriesOver_pow] using
    tsum_fussCatalan_pow_critical hK ν

end
end GinibreProducts

namespace GinibreProducts.Decorations

theorem tau_eq_one_add_inv {K : ℕ} (hK : 0 < K) :
    tau K = 1 + (K : ℝ)⁻¹ := by
  rw [tau_fixedpoint hK, rho_mul_tau_pow hK, one_div]

theorem rho_le_inverse_colorCount {K : ℕ} (hK : 0 < K) :
    rho K ≤ 1 / ((K : ℝ) + 1) := by
  rw [← rho_mul_tau_pow_K hK]
  refine le_mul_of_one_le_right (rho_pos hK).le (one_le_pow₀ ?_)
  rw [tau_eq_one_add_inv hK]
  exact le_add_of_nonneg_right (by positivity)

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
    _ = Real.exp ((ν : ℝ) / K) := by rw [← Real.exp_nat_mul, div_eq_mul_inv]
    _ ≤ Real.exp (2 * (C : ℝ)) := Real.exp_le_exp.mpr hdiv

end GinibreProducts.Decorations
