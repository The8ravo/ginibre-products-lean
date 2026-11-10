import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Formal logarithm over rational algebras

These identities apply in particular when the coefficients of the outer power
series are themselves formal power series or Laurent series over `ℚ`.  All
substitutions are formal; the constant-coefficient hypotheses guarantee their
validity.
-/

namespace GinibreProducts.Series

noncomputable section

open PowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The formal derivative of `log(1+X)` is the inverse geometric series. -/
theorem derivative_log_mul_one_add_X_general :
    (d⁄dX R (PowerSeries.log R)) * (1 + X : R⟦X⟧) = 1 := by
  rw [PowerSeries.deriv_log]
  ext n
  cases n with
  | zero => simp
  | succ n =>
      simp only [mul_add, mul_one, map_add, coeff_succ_mul_X, coeff_mk]
      simp [pow_succ]

/-- Logarithmic differentiation over an arbitrary rational algebra. -/
theorem derivative_logOf_mul_self_general (f : R⟦X⟧)
    (hf : constantCoeff f = 1) :
    (d⁄dX R (PowerSeries.logOf f)) * f = d⁄dX R f := by
  have hs : PowerSeries.HasSubst (f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hf])
  have hone : (1 + X : R⟦X⟧).subst (f - 1) = f := by
    simp only [PowerSeries.subst_add hs, PowerSeries.subst_X hs,
      ← PowerSeries.coe_substAlgHom hs, map_one]
    ring
  have hsubst : (d⁄dX R (PowerSeries.log R)).subst (f - 1) * f = 1 := by
    have hbase := congrArg (fun p : R⟦X⟧ => p.subst (f - 1))
      (derivative_log_mul_one_add_X_general (R := R))
    rw [PowerSeries.subst_mul hs, hone] at hbase
    simpa only [← PowerSeries.coe_substAlgHom hs, map_one] using hbase
  have hderiv : d⁄dX R (f - 1) = d⁄dX R f := by simp
  rw [PowerSeries.logOf_eq, PowerSeries.derivative_subst R hs, hderiv, mul_right_comm, hsubst, one_mul]

/-- The formal logarithm commutes with a coefficient homomorphism preserving `ℚ`. -/
theorem map_logOf_general {T : Type*} [CommRing T] [Algebra ℚ T]
    (h : R →+* T) (f : R⟦X⟧) (hf : constantCoeff f = 1) :
    (PowerSeries.logOf f).map h = PowerSeries.logOf (f.map h) := by
  have hs : PowerSeries.HasSubst (f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hf])
  calc
    (PowerSeries.logOf f).map h = ((PowerSeries.log R).subst (f - 1)).map h := rfl
    _ = ((PowerSeries.log R).map h).subst ((f - 1).map h) :=
      PowerSeries.map_subst hs (PowerSeries.log R)
    _ = (PowerSeries.log T).subst (f.map h - 1) := by
      rw [PowerSeries.map_log, map_sub, map_one]
    _ = PowerSeries.logOf (f.map h) := rfl

/-- Substitution at a zero-constant series commutes with the formal logarithm. -/
theorem logOf_subst_general (f a : R⟦X⟧)
    (hf : constantCoeff f = 1) (ha : constantCoeff a = 0) :
    PowerSeries.logOf (f.subst a) = (PowerSeries.logOf f).subst a := by
  have hsa : PowerSeries.HasSubst a :=
    PowerSeries.HasSubst.of_constantCoeff_zero' ha
  have hsf : PowerSeries.HasSubst (f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hf])
  have hsub : f.subst a - 1 = (f - 1).subst a := by
    simp only [← PowerSeries.coe_substAlgHom hsa, map_sub, map_one]
  rw [PowerSeries.logOf_eq, PowerSeries.logOf_eq, hsub]
  exact (PowerSeries.subst_comp_subst_apply hsf hsa (PowerSeries.log R)).symm
omit [Algebra ℚ R] in

private theorem coeff_pow_eq_zero_of_lt_general
    {a : R⟦X⟧} (ha : constantCoeff a = 0) {n r : ℕ} (hnr : n < r) :
    coeff n (a ^ r) = 0 := by
  apply PowerSeries.coeff_of_lt_order
  exact lt_of_lt_of_le (by exact_mod_cast hnr)
    (PowerSeries.le_order_pow_of_constantCoeff_eq_zero r ha)

private theorem coeff_logOf_one_sub_finite_general
    (a : R⟦X⟧) (ha : constantCoeff a = 0) (n : ℕ) :
    coeff n (PowerSeries.logOf (1 - a)) =
      ∑ r ∈ Finset.Icc 1 n, coeff r (PowerSeries.log R) * coeff n ((-a) ^ r) := by
  have hzero : constantCoeff (-a) = 0 := by simp [ha]
  have hsub : (1 - a : R⟦X⟧) - 1 = -a := by ring
  rw [PowerSeries.logOf_eq, hsub,
    PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hzero)
      (PowerSeries.log R) n]
  have hsupp :
      Function.support (fun r : ℕ =>
        coeff r (PowerSeries.log R) • coeff n ((-a) ^ r)) ⊆
          (Finset.Icc 1 n : Set ℕ) := by
    intro r hr
    change (coeff r (PowerSeries.log R) • coeff n ((-a) ^ r)) ≠ 0 at hr
    by_cases hr0 : r = 0
    · simp [hr0] at hr
    have hrn : r ≤ n := by
      by_contra h
      exact hr (by simp [coeff_pow_eq_zero_of_lt_general hzero (Nat.lt_of_not_ge h)])
    exact Finset.mem_Icc.mpr ⟨by omega, hrn⟩
  rw [finsum_eq_finsetSum_of_support_subset _ hsupp]
  simp only [smul_eq_mul]
omit [Algebra ℚ R] in

private theorem coeff_neg_pow_general (a : R⟦X⟧) (n r : ℕ) :
    coeff n ((-a) ^ r) = (-1 : R) ^ r * coeff n (a ^ r) := by
  rw [show -a = PowerSeries.C (-1 : R) * a by simp, mul_pow, ← map_pow, PowerSeries.coeff_C_mul]

/-- Coefficientwise finite form of `-log(1-a) = ∑_{r≥1} a^r/r`. -/
theorem neg_logOf_one_sub_eq_cycle_sum_general
    (a : R⟦X⟧) (ha : constantCoeff a = 0) :
    -PowerSeries.logOf (1 - a) =
      PowerSeries.mk (fun n =>
        ∑ r ∈ Finset.Icc 1 n,
          algebraMap ℚ R (1 / (r : ℚ)) * coeff n (a ^ r)) := by
  ext n
  rw [map_neg, PowerSeries.coeff_mk,
    coeff_logOf_one_sub_finite_general a ha n, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  have hr0 : r ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hr).1
  rw [PowerSeries.coeff_log, if_neg hr0, coeff_neg_pow_general]
  have hsign : (-1 : ℚ) ^ (r + 1) * (-1 : ℚ) ^ r = -1 := by
    rw [← pow_add, show r + 1 + r = 2 * r + 1 by omega]
    simp [pow_add, pow_mul]
  have hrat : -(((-1 : ℚ) ^ (r + 1) / (r : ℚ)) * (-1 : ℚ) ^ r) = 1 / (r : ℚ) := by
    rw [div_mul_eq_mul_div, hsign]
    ring
  rw [show (-1 : R) ^ r = algebraMap ℚ R ((-1 : ℚ) ^ r) by simp,
    ← mul_assoc, ← map_mul, ← neg_mul, ← map_neg, hrat]

variable [IsAddTorsionFree R] [IsDomain R]

/-- `logOf` is additive on products with constant coefficient one. -/
theorem logOf_mul_general (f g : R⟦X⟧)
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    PowerSeries.logOf (f * g) =
      PowerSeries.logOf f + PowerSeries.logOf g := by
  have hfg : constantCoeff (f * g) = 1 := by simp [hf, hg]
  have hne : f * g ≠ 0 := by
    intro h
    simpa [hfg] using congrArg (PowerSeries.constantCoeff : R⟦X⟧ →+* R) h
  apply PowerSeries.derivative.ext
  · apply mul_right_cancel₀ hne
    rw [map_add, derivative_logOf_mul_self_general (f * g) hfg]
    have hderiv : d⁄dX R (f * g) = (d⁄dX R f) * g + f * (d⁄dX R g) := by
      simpa only [smul_eq_mul, mul_comm, add_comm] using (d⁄dX R).leibniz f g
    rw [hderiv]
    symm
    calc
      (d⁄dX R (PowerSeries.logOf f) + d⁄dX R (PowerSeries.logOf g)) * (f * g) =
          ((d⁄dX R (PowerSeries.logOf f)) * f) * g +
            f * ((d⁄dX R (PowerSeries.logOf g)) * g) := by ring
      _ = _ := by rw [derivative_logOf_mul_self_general f hf, derivative_logOf_mul_self_general g hg]
  · simp [PowerSeries.constantCoeff_logOf, hfg, hf, hg]

/-- Natural powers become repeated addition under the formal logarithm. -/
theorem logOf_pow_general (f : R⟦X⟧) (hf : constantCoeff f = 1) (K : ℕ) :
    PowerSeries.logOf (f ^ K) = K • PowerSeries.logOf f := by
  induction K with
  | zero =>
      simp [PowerSeries.logOf_eq, PowerSeries.subst_zero_of_constantCoeff_zero]
  | succ K ih =>
      rw [pow_succ, logOf_mul_general (f ^ K) f (by simp [hf]) hf, ih, succ_nsmul]

/-- The same power identity with the rational scalar action. -/
theorem logOf_pow_general_rat (f : R⟦X⟧) (hf : constantCoeff f = 1) (K : ℕ) :
    PowerSeries.logOf (f ^ K) = (K : ℚ) • PowerSeries.logOf f := by
  rw [logOf_pow_general f hf K]
  exact (Nat.cast_smul_eq_nsmul ℚ K (PowerSeries.logOf f)).symm

end

end GinibreProducts.Series
