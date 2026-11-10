import GinibreProducts.Series.CycleDiagonalDet
import GinibreProducts.Series.LagrangeFuss
import GinibreProducts.Series.LogAlgebraGeneral
import GinibreProducts.Exceptional.CycleGeneratingFunction
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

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
