import GinibreProducts.Series.ChainMatrix
import GinibreProducts.Series.CycleLog
import GinibreProducts.Exceptional.CycleCoefficients
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import GinibreProducts.Series.FussCoefficients
import Mathlib.Tactic.LinearCombination

/-!
# Lagrange coefficients for the constructed Fuss--Catalan tree series

This proof uses the established coefficients of every power of the actual
tree series.  Substitution is expanded into a finite sum at each degree; the
monomial identity then follows by cancelling the positive integer `K + 1` in
the denominator-free Fuss coefficient formula.
-/

set_option autoImplicit false

namespace GinibreProducts
noncomputable section
open PowerSeries

/-- The constructed tree series over rational coefficients. -/
def cycleTreeSeries (K : ℕ) : PowerSeries ℚ :=
  fussCatalanSeriesOver ℚ K

theorem cycleTreeSeries_equation (K : ℕ) :
    cycleTreeSeries K =
      1 + PowerSeries.X * cycleTreeSeries K ^ (K + 1) := by
  exact fussCatalanSeriesOver_equation ℚ K

private lemma cycleTreeSeries_sub_one (K : ℕ) :
    cycleTreeSeries K - 1 =
      PowerSeries.X * cycleTreeSeries K ^ (K + 1) := by
  have h := cycleTreeSeries_equation K
  linear_combination h

private lemma cycleTreeSeries_sub_one_constantCoeff (K : ℕ) :
    PowerSeries.constantCoeff (cycleTreeSeries K - 1) = 0 := by
  rw [cycleTreeSeries_sub_one]
  simp

private lemma coeff_cycleTreeSeries_sub_one_pow (K m j : ℕ) :
    coeff (m + j) ((cycleTreeSeries K - 1) ^ j) =
      coeff m (cycleTreeSeries K ^ ((K + 1) * j)) := by
  rw [cycleTreeSeries_sub_one, mul_pow, ← pow_mul]
  simpa only [Nat.add_comm] using
    (PowerSeries.coeff_X_pow_mul (cycleTreeSeries K ^ ((K + 1) * j)) j m)

private lemma cycleTreeSeries_monomial_lagrange (K m j : ℕ) :
    ((m + j : ℕ) : ℚ) * coeff (m + j) ((cycleTreeSeries K - 1) ^ j) =
      (j : ℚ) * (Nat.choose ((K + 1) * (m + j)) m : ℚ) := by
  rw [coeff_cycleTreeSeries_sub_one_pow]
  have hw := coeff_fussCatalanSeriesOver_pow_weighted ℚ K m ((K + 1) * j)
  change (((K + 1) * m + (K + 1) * j : ℕ) : ℚ) *
      coeff m (cycleTreeSeries K ^ ((K + 1) * j)) =
      (((K + 1) * j : ℕ) : ℚ) *
        (Nat.choose ((K + 1) * m + (K + 1) * j) m : ℚ) at hw
  have hi : (K + 1) * m + (K + 1) * j = (K + 1) * (m + j) := by ring
  rw [hi] at hw
  have hq : ((K + 1 : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero K)
  apply mul_left_cancel₀ hq
  calc
    ((K + 1 : ℕ) : ℚ) *
        (((m + j : ℕ) : ℚ) *
          coeff m (cycleTreeSeries K ^ ((K + 1) * j))) =
      (((K + 1) * (m + j) : ℕ) : ℚ) *
        coeff m (cycleTreeSeries K ^ ((K + 1) * j)) := by
          push_cast
          ring
    _ = (((K + 1) * j : ℕ) : ℚ) *
        (Nat.choose ((K + 1) * (m + j)) m : ℚ) := hw
    _ = ((K + 1 : ℕ) : ℚ) *
        ((j : ℚ) * (Nat.choose ((K + 1) * (m + j)) m : ℚ)) := by
          push_cast
          ring

private lemma coeff_one_add_X_pow (d m : ℕ) :
    coeff m ((1 + PowerSeries.X : PowerSeries ℚ) ^ d) =
      (Nat.choose d m : ℚ) := by
  have hp := PowerSeries.binomialSeries_nat (R := ℚ) (A := ℚ) d
  rw [← hp, PowerSeries.binomialSeries_coeff]
  simp [Ring.choose_natCast]

private lemma coeff_subst_cycleTreeSeries_range (K n : ℕ) (H : PowerSeries ℚ) :
    coeff n (H.subst (cycleTreeSeries K - 1)) =
      ∑ j ∈ Finset.range (n + 1),
        coeff j H * coeff n ((cycleTreeSeries K - 1) ^ j) := by
  let T := cycleTreeSeries K - 1
  have hzero : constantCoeff T = 0 := cycleTreeSeries_sub_one_constantCoeff K
  have hsubst : HasSubst T := HasSubst.of_constantCoeff_zero' hzero
  change coeff n (H.subst T) = _
  rw [PowerSeries.coeff_subst' hsubst H n]
  have hsupp :
      Function.support (fun j : ℕ => coeff j H • coeff n (T ^ j)) ⊆
        (Finset.range (n + 1) : Set ℕ) := by
    intro j hj
    by_contra hnot
    have hlt : n < j := by
      have hnotlt : ¬ j < n + 1 := by
        intro hjlt
        exact hnot (Finset.mem_range.mpr hjlt)
      omega
    have hz : coeff n (T ^ j) = 0 := by
      change coeff n ((cycleTreeSeries K - 1) ^ j) = 0
      rw [cycleTreeSeries_sub_one, mul_pow, ← pow_mul,
        PowerSeries.coeff_X_pow_mul']
      simp [not_le.mpr hlt]
    simp [hz] at hj
  rw [finsum_eq_finsetSum_of_support_subset _ hsupp]
  simp only [smul_eq_mul, T]

/-- Lagrange's coefficient identity for substitution at the *constructed*
Fuss--Catalan tree series.  The coefficient on the right is a polynomial
coefficient, so the formula also applies to nonpolynomial `H` degree by
degree. -/
theorem lagrange_cycleTreeSeries (K n : ℕ) (H : PowerSeries ℚ) (hn : 0 < n) :
    (n : ℚ) * coeff n (H.subst (cycleTreeSeries K - 1)) =
      coeff (n - 1)
        ((PowerSeries.derivative ℚ H) *
          (1 + PowerSeries.X) ^ ((K + 1) * n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [coeff_subst_cycleTreeSeries_range]
  have hleft :
      ((m + 1 : ℕ) : ℚ) *
          (∑ j ∈ Finset.range (m + 1 + 1),
            coeff j H * coeff (m + 1) ((cycleTreeSeries K - 1) ^ j)) =
        ∑ i ∈ Finset.range (m + 1),
          coeff (i + 1) H *
            ((i + 1 : ℕ) : ℚ) *
              (Nat.choose ((K + 1) * (m + 1)) (m - i) : ℚ) := by
    rw [Finset.sum_range_succ']
    have hzero : coeff (m + 1) ((cycleTreeSeries K - 1) ^ 0) = 0 := by
      simp
    rw [hzero]
    simp only [mul_zero, add_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have heq : (m - i) + (i + 1) = m + 1 := by omega
    have hm := cycleTreeSeries_monomial_lagrange K (m - i) (i + 1)
    rw [heq] at hm
    calc
      ((m + 1 : ℕ) : ℚ) *
          (coeff (i + 1) H * coeff (m + 1) ((cycleTreeSeries K - 1) ^ (i + 1))) =
        coeff (i + 1) H *
          (((m + 1 : ℕ) : ℚ) *
            coeff (m + 1) ((cycleTreeSeries K - 1) ^ (i + 1))) := by ring
      _ = _ := by rw [hm]; ring
  rw [hleft, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  rw [PowerSeries.coeff_derivative, coeff_one_add_X_pow]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]

end
end GinibreProducts

/-!
# The diagonal cycle logarithm and its binomial coefficient

This file connects the determinant of the actual diagonal block-chain matrix
to the independent finite binomial expression for the one-face exceptional
cycle.  The Fuss--Catalan series used here is the constructed fixed point;
the coefficient formula is derived through formal Lagrange inversion.
-/

set_option autoImplicit false

namespace GinibreProducts

noncomputable section

open PowerSeries

/-- Exact diagonal form of the block-chain determinant:
`F_K(z)^K ((K+1)-K F_K(z))`. -/
theorem cycleDiagonal_chainDet (K : ℕ) :
    (1 -
      chainTurningMatrix K (cycleTreeSeries K * cycleTreeSeries K) *
        chainBlockMatrix K
          (PowerSeries.X * PowerSeries.X)
          (cycleTreeSeries K * cycleTreeSeries K)).det =
      cycleTreeSeries K ^ K *
        (((K + 1 : ℕ) : PowerSeries ℚ) -
          (K : PowerSeries ℚ) * cycleTreeSeries K) := by
  have he : X * cycleTreeSeries K ^ (K + 1) = cycleTreeSeries K - 1 := by
    linear_combination -(cycleTreeSeries_equation K)
  rw [chainResolvent_det K _ _ _
    (chainBlock_scalar_of_tree_equations K _ _ _ _ he he)]
  exact chainContinuant_self (cycleTreeSeries K) K

/-- The formal series with coefficient `K^j` at degree `j`. -/
private def cycleGeometricSeries (K : ℕ) : PowerSeries ℚ :=
  PowerSeries.rescale (K : ℚ) (PowerSeries.mk 1)

private theorem coeff_cycleGeometricSeries (K j : ℕ) :
    PowerSeries.coeff j (cycleGeometricSeries K) = (K : ℚ) ^ j := by
  simp [cycleGeometricSeries]

/-- The geometric series is exactly the inverse of `1-KX`. -/
private theorem cycleGeometricSeries_eq_inv (K : ℕ) :
    cycleGeometricSeries K =
      (1 - PowerSeries.C (K : ℚ) * PowerSeries.X : PowerSeries ℚ)⁻¹ := by
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).2
  simpa only [cycleGeometricSeries, map_mul, map_sub, map_one, PowerSeries.rescale_X] using
    congrArg (PowerSeries.rescale (K : ℚ)) (PowerSeries.mk_one_mul_one_sub_eq_one ℚ)

/-- The Cauchy product gives the finite coefficient sum used in the cycle
formula. -/
private theorem coeff_cycle_binomial_mul_geometric (K a m : ℕ) :
    PowerSeries.coeff m
      (((1 + PowerSeries.X : PowerSeries ℚ) ^ a) * cycleGeometricSeries K) =
      ∑ j ∈ Finset.range (m + 1),
        (K : ℚ) ^ j * (Nat.choose a (m - j) : ℚ) := by
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_cycleGeometricSeries, coeff_one_add_X_pow]

/-- Exact formal-series version of the exceptional one-face cycle coefficient.
The degree is `n-2`, so this formula is stated only for `n≥2`. -/
theorem oneFaceCycleCoefficient_eq_generatingFunction
    (K n : ℕ) (hn : 2 ≤ n) :
    oneFaceCycleCoefficient K n =
      (K : ℚ) * (K + 1 : ℚ) / 2 *
        PowerSeries.coeff (n - 2)
          (((1 + PowerSeries.X : PowerSeries ℚ) ^ ((K + 1) * n - 1)) *
            (1 - PowerSeries.C (K : ℚ) * PowerSeries.X : PowerSeries ℚ)⁻¹) := by
  have hrange : n - 1 = (n - 2) + 1 := by omega
  rw [← cycleGeometricSeries_eq_inv,
    coeff_cycle_binomial_mul_geometric, oneFaceCycleCoefficient, hrange]

/-- The scalar logarithm after the change of variable `T = F_K - 1`. -/
private def cycleOneFaceKernel (K : ℕ) : PowerSeries ℚ :=
  -logOf ((1 + X) ^ K * (1 - C (K : ℚ) * X))

private theorem cycleOneFaceKernel_derivative_times (K : ℕ) :
    (PowerSeries.derivative ℚ (cycleOneFaceKernel K)) *
        (1 + PowerSeries.X) *
        (1 - PowerSeries.C (K : ℚ) * PowerSeries.X) =
      PowerSeries.C (K : ℚ) *
        (PowerSeries.C (K : ℚ) + 1) * PowerSeries.X := by
  let f : PowerSeries ℚ := 1 + X
  let g : PowerSeries ℚ := 1 - C (K : ℚ) * X
  have hf : derivative ℚ (logOf f) * f = 1 := by
    rw [Series.derivative_logOf_mul_self_general f (by simp [f])]
    simp [f]
  have hg : derivative ℚ (logOf g) * g = -C (K : ℚ) := by
    rw [Series.derivative_logOf_mul_self_general g (by simp [g])]
    simp [g, smul_eq_mul]
  change derivative ℚ (-logOf (f ^ K * g)) * f * g = _
  rw [Series.logOf_mul_general (f ^ K) g (by simp [f]) (by simp [g]),
    Series.logOf_pow_general_rat f (by simp [f])]
  have hsmul :
      derivative ℚ ((K : ℚ) • logOf f) = (K : ℚ) • derivative ℚ (logOf f) :=
    PowerSeries.derivativeFun_smul (K : ℚ) (logOf f)
  rw [map_neg, map_add, hsmul, smul_eq_C_mul]
  calc
    _ = -C (K : ℚ) * (derivative ℚ (logOf f) * f) * g -
          (derivative ℚ (logOf g) * g) * f := by ring
    _ = _ := by
      rw [hf, hg]
      dsimp [f, g]
      ring

private theorem cycleOneFaceKernel_derivative_pow (K m : ℕ) :
    (PowerSeries.derivative ℚ (cycleOneFaceKernel K)) *
      (1 + PowerSeries.X) ^ (m + 1) =
      PowerSeries.C (K : ℚ) * (PowerSeries.C (K : ℚ) + 1) *
        PowerSeries.X * (1 + PowerSeries.X) ^ m * cycleGeometricSeries K := by
  let f : PowerSeries ℚ := 1 + PowerSeries.X
  let g : PowerSeries ℚ := 1 - PowerSeries.C (K : ℚ) * PowerSeries.X
  have hg : g * cycleGeometricSeries K = 1 := by
    rw [cycleGeometricSeries_eq_inv]
    exact PowerSeries.mul_inv_cancel g (by simp [g])
  have hpoly := cycleOneFaceKernel_derivative_times K
  change derivative ℚ (cycleOneFaceKernel K) * f * g = _ at hpoly
  change derivative ℚ (cycleOneFaceKernel K) * f ^ (m + 1) = _
  rw [pow_succ]
  linear_combination (f ^ m * cycleGeometricSeries K) * hpoly -
    (derivative ℚ (cycleOneFaceKernel K) * f * f ^ m) * hg

private theorem coeff_cycleOneFaceKernel_derivative (K n : ℕ) (hn : 2 ≤ n) :
    PowerSeries.coeff (n - 1)
        ((PowerSeries.derivative ℚ (cycleOneFaceKernel K)) *
          (1 + PowerSeries.X) ^ ((K + 1) * n)) =
      (K : ℚ) * (K + 1 : ℚ) *
        PowerSeries.coeff (n - 2)
          (((1 + PowerSeries.X : PowerSeries ℚ) ^ ((K + 1) * n - 1)) *
            cycleGeometricSeries K) := by
  have hA : ((K + 1) * n - 1) + 1 = (K + 1) * n := by
    have hpos : 0 < (K + 1) * n :=
      Nat.mul_pos (Nat.succ_pos K) (by omega)
    omega
  have hnsub : (n - 2) + 1 = n - 1 := by omega
  have hpow := cycleOneFaceKernel_derivative_pow K ((K + 1) * n - 1)
  rw [hA] at hpow
  rw [hpow]
  have hC :
      PowerSeries.C (K : ℚ) * (PowerSeries.C (K : ℚ) + 1) =
        PowerSeries.C ((K : ℚ) * (K + 1 : ℚ)) := by
    simp [map_add, map_mul]
  simp only [hC, mul_assoc, PowerSeries.coeff_C_mul]
  rw [← hnsub, PowerSeries.coeff_succ_X_mul]

/-- The determinant supplied by the chain calculation has exactly the formal
logarithm to which the Fuss--Catalan Lagrange theorem applies. -/
private theorem cycleOneFaceKernel_subst_eq_neg_log_det (K : ℕ) :
    (cycleOneFaceKernel K).subst (cycleTreeSeries K - 1) =
      -PowerSeries.logOf
        ((1 -
          chainTurningMatrix K (cycleTreeSeries K * cycleTreeSeries K) *
            chainBlockMatrix K
              (PowerSeries.X * PowerSeries.X)
              (cycleTreeSeries K * cycleTreeSeries K)).det) := by
  let F : PowerSeries ℚ := cycleTreeSeries K
  let T : PowerSeries ℚ := F - 1
  have hF : PowerSeries.constantCoeff F = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [F, cycleTreeSeries]
  have hT : PowerSeries.constantCoeff T = 0 := by simp [T, hF]
  have hs : PowerSeries.HasSubst T :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hT
  rw [cycleDiagonal_chainDet]
  change (-logOf ((1 + X) ^ K * (1 - C (K : ℚ) * X))).subst T =
    -logOf (F ^ K * (((K + 1 : ℕ) : PowerSeries ℚ) - (K : PowerSeries ℚ) * F))
  rw [← coe_substAlgHom hs, map_neg, coe_substAlgHom hs,
    ← Series.logOf_subst_general _ T (by simp) hT]
  congr 2
  rw [subst_mul hs, subst_pow hs, subst_add hs, subst_sub hs, subst_mul hs,
    subst_X hs, subst_C]
  have hone : (1 : PowerSeries ℚ).subst T = 1 := by
    rw [← coe_substAlgHom hs, map_one]
  have hsum : 1 + T = F := by
    dsimp [T]
    ring
  rw [hone, hsum]
  simp only [T, Nat.cast_add, Nat.cast_one, map_natCast]
  ring

/-- Exact one-face cycle coefficient from the diagonal block-chain
determinant.  This includes the vanishing `n=1` case. -/
theorem oneFaceCycleCoefficient_eq_diagonalLog (K n : ℕ) (hn : 0 < n) :
    (n : ℚ) / 2 *
      PowerSeries.coeff n
        (-PowerSeries.logOf
          ((1 -
            chainTurningMatrix K (cycleTreeSeries K * cycleTreeSeries K) *
              chainBlockMatrix K
                (PowerSeries.X * PowerSeries.X)
                (cycleTreeSeries K * cycleTreeSeries K)).det)) =
      oneFaceCycleCoefficient K n := by
  rw [← cycleOneFaceKernel_subst_eq_neg_log_det K]
  have hL := lagrange_cycleTreeSeries K n (cycleOneFaceKernel K) hn
  by_cases htwo : 2 ≤ n
  · rw [coeff_cycleOneFaceKernel_derivative K n htwo] at hL
    rw [oneFaceCycleCoefficient_eq_generatingFunction K n htwo, ← cycleGeometricSeries_eq_inv]
    linear_combination hL / 2
  · obtain rfl : n = 1 := by omega
    have hd0 : PowerSeries.constantCoeff
        (PowerSeries.derivative ℚ (cycleOneFaceKernel K)) = 0 := by
      have h := congrArg (PowerSeries.constantCoeff : PowerSeries ℚ →+* ℚ)
        (cycleOneFaceKernel_derivative_times K)
      simpa using h
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hd0] at hL
    simp [hL]

end

end GinibreProducts
