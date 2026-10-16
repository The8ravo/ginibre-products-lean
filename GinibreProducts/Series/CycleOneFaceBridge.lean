import GinibreProducts.Series.CycleDiagonalDet
import GinibreProducts.Series.LagrangeFuss
import GinibreProducts.Series.LogAlgebra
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
  -((K : ℚ) • PowerSeries.logOf (1 + PowerSeries.X)) -
    PowerSeries.logOf (1 - PowerSeries.C (K : ℚ) * PowerSeries.X)

private theorem cycleOneFaceKernel_derivative_times (K : ℕ) :
    (PowerSeries.derivative ℚ (cycleOneFaceKernel K)) *
        (1 + PowerSeries.X) *
        (1 - PowerSeries.C (K : ℚ) * PowerSeries.X) =
      PowerSeries.C (K : ℚ) *
        (PowerSeries.C (K : ℚ) + 1) * PowerSeries.X := by
  let f : PowerSeries ℚ := 1 + PowerSeries.X
  let g : PowerSeries ℚ := 1 - PowerSeries.C (K : ℚ) * PowerSeries.X
  let a : PowerSeries ℚ := PowerSeries.C (K : ℚ)
  have hcf : PowerSeries.constantCoeff f = 1 := by simp [f]
  have hcg : PowerSeries.constantCoeff g = 1 := by simp [g]
  have hf := Series.derivative_logOf_mul_self f hcf
  have hg := Series.derivative_logOf_mul_self g hcg
  have hdf : PowerSeries.derivative ℚ f = 1 := by simp [f]
  have hdg : PowerSeries.derivative ℚ g = -a := by
    simp [g, a, smul_eq_mul]
  have hsmul :
      PowerSeries.derivative ℚ ((K : ℚ) • PowerSeries.logOf f) =
        (K : ℚ) • PowerSeries.derivative ℚ (PowerSeries.logOf f) := by
    exact PowerSeries.derivativeFun_smul (K : ℚ) (PowerSeries.logOf f)
  have hkernel :
      PowerSeries.derivative ℚ (cycleOneFaceKernel K) =
        -a * PowerSeries.derivative ℚ (PowerSeries.logOf f) -
          PowerSeries.derivative ℚ (PowerSeries.logOf g) := by
    change PowerSeries.derivative ℚ
      (-((K : ℚ) • PowerSeries.logOf f) - PowerSeries.logOf g) = _
    rw [map_sub, map_neg, hsmul, smul_eq_C_mul]
    dsimp [a] <;> ring
  change (PowerSeries.derivative ℚ (cycleOneFaceKernel K)) * f * g =
    a * (a + 1) * PowerSeries.X
  calc
    (PowerSeries.derivative ℚ (cycleOneFaceKernel K)) * f * g =
        -a * ((PowerSeries.derivative ℚ (PowerSeries.logOf f)) * f) * g -
          ((PowerSeries.derivative ℚ (PowerSeries.logOf g)) * g) * f := by
      rw [hkernel]
      ring
    _ = -a * g + a * f := by rw [hf, hg, hdf, hdg]; ring
    _ = a * (a + 1) * PowerSeries.X := by dsimp [f, g]; ring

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
  change (PowerSeries.derivative ℚ (cycleOneFaceKernel K)) * f * g = _ at hpoly
  change (PowerSeries.derivative ℚ (cycleOneFaceKernel K)) * f ^ (m + 1) = _
  calc
    (PowerSeries.derivative ℚ (cycleOneFaceKernel K)) * f ^ (m + 1) =
        ((PowerSeries.derivative ℚ (cycleOneFaceKernel K)) * f * g) *
          cycleGeometricSeries K * f ^ m := by
      symm
      calc
        ((PowerSeries.derivative ℚ (cycleOneFaceKernel K)) * f * g) *
            cycleGeometricSeries K * f ^ m =
          (PowerSeries.derivative ℚ (cycleOneFaceKernel K)) * f *
            (g * cycleGeometricSeries K) * f ^ m := by ring
        _ = (PowerSeries.derivative ℚ (cycleOneFaceKernel K)) * f * f ^ m := by
          rw [hg, mul_one]
        _ = (PowerSeries.derivative ℚ (cycleOneFaceKernel K)) * f ^ (m + 1) := by
          rw [pow_succ]
          ring
    _ = PowerSeries.C (K : ℚ) * (PowerSeries.C (K : ℚ) + 1) *
          PowerSeries.X * f ^ m * cycleGeometricSeries K := by rw [hpoly]; ring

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
  rw [hC]
  have hright :
      PowerSeries.C ((K : ℚ) * (K + 1 : ℚ)) * PowerSeries.X *
          (1 + PowerSeries.X : PowerSeries ℚ) ^ ((K + 1) * n - 1) *
          cycleGeometricSeries K =
        PowerSeries.C ((K : ℚ) * (K + 1 : ℚ)) *
          (PowerSeries.X *
            (((1 + PowerSeries.X : PowerSeries ℚ) ^ ((K + 1) * n - 1)) *
              cycleGeometricSeries K)) := by ring
  rw [hright, PowerSeries.coeff_C_mul, ← hnsub, PowerSeries.coeff_succ_X_mul]
  <;> ring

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
  let a : PowerSeries ℚ := PowerSeries.C (K : ℚ)
  let g : PowerSeries ℚ := 1 - a * PowerSeries.X
  let G : PowerSeries ℚ := 1 - a * T
  have hF : PowerSeries.constantCoeff F = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [F, cycleTreeSeries]
  have hT : PowerSeries.constantCoeff T = 0 := by simp [T, hF]
  have hG : PowerSeries.constantCoeff G = 1 := by simp [G, hT]
  have hg : PowerSeries.constantCoeff g = 1 := by simp [g]
  have hs : PowerSeries.HasSubst T :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hT
  have hdet :
      (1 -
          chainTurningMatrix K (F * F) *
            chainBlockMatrix K (PowerSeries.X * PowerSeries.X) (F * F)).det =
        F ^ K * G := by
    rw [cycleDiagonal_chainDet]
    change F ^ K * (((K + 1 : ℕ) : PowerSeries ℚ) - (K : PowerSeries ℚ) * F) =
      F ^ K * G
    congr 1
    dsimp [G, T, a]
    simp only [Nat.cast_add, Nat.cast_one, map_natCast]
    ring
  have hsubst_g : g.subst T = G := by
    have hone : (1 : PowerSeries ℚ).subst T = 1 := by
      simpa only [← PowerSeries.coe_substAlgHom hs] using
        (map_one (PowerSeries.substAlgHom hs))
    have haSubst : a.subst T = a := by
      change (PowerSeries.C (K : ℚ)).subst T = PowerSeries.C (K : ℚ)
      exact PowerSeries.subst_C (K : ℚ)
    dsimp [g, G]
    rw [PowerSeries.subst_sub hs, PowerSeries.subst_mul hs,
      PowerSeries.subst_X hs, hone, haSubst]
  have hlogF : PowerSeries.logOf F = (PowerSeries.log ℚ).subst T := by
    dsimp [T]
    rfl
  have hlogG : PowerSeries.logOf G =
      (PowerSeries.logOf g).subst T := by
    rw [← hsubst_g]
    exact Series.logOf_subst g T hg hT
  have hker : (cycleOneFaceKernel K).subst T =
      -((K : ℚ) • (PowerSeries.log ℚ).subst T) -
        (PowerSeries.logOf g).subst T := by
    have hbase : PowerSeries.logOf (1 + PowerSeries.X : PowerSeries ℚ) =
        PowerSeries.log ℚ := PowerSeries.logOf_one_add_X ℚ
    simp only [cycleOneFaceKernel, hbase]
    rw [← PowerSeries.coe_substAlgHom hs]
    simp [map_sub, map_neg, map_smul, g, a]
  rw [hdet]
  have hpow : PowerSeries.constantCoeff (F ^ K) = 1 := by simp [hF]
  rw [Series.logOf_mul (F ^ K) G hpow hG,
    Series.logOf_pow F hF K, hlogF, hlogG]
  change (cycleOneFaceKernel K).subst T =
    -((K : ℚ) • (PowerSeries.log ℚ).subst T +
      (PowerSeries.logOf g).subst T)
  rw [hker]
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
  · have hcoeff := coeff_cycleOneFaceKernel_derivative K n htwo
    have hgen := oneFaceCycleCoefficient_eq_generatingFunction K n htwo
    rw [← cycleGeometricSeries_eq_inv] at hgen
    calc
      (n : ℚ) / 2 *
          PowerSeries.coeff n
            ((cycleOneFaceKernel K).subst (cycleTreeSeries K - 1)) =
        ((n : ℚ) *
          PowerSeries.coeff n
            ((cycleOneFaceKernel K).subst (cycleTreeSeries K - 1))) / 2 := by ring
      _ = ((K : ℚ) * (K + 1 : ℚ) *
          PowerSeries.coeff (n - 2)
            (((1 + PowerSeries.X : PowerSeries ℚ) ^ ((K + 1) * n - 1)) *
              cycleGeometricSeries K)) / 2 := by rw [hL, hcoeff]
      _ = oneFaceCycleCoefficient K n := by rw [hgen]; ring
  · have hn1 : n = 1 := by omega
    subst n
    have hd0 : PowerSeries.constantCoeff
        (PowerSeries.derivative ℚ (cycleOneFaceKernel K)) = 0 := by
      have h := congrArg (PowerSeries.constantCoeff : PowerSeries ℚ →+* ℚ)
        (cycleOneFaceKernel_derivative_times K)
      simp at h
      exact h
    have hr0 : PowerSeries.coeff 0
        ((PowerSeries.derivative ℚ (cycleOneFaceKernel K)) *
          (1 + PowerSeries.X) ^ ((K + 1) * 1)) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [hd0]
    rw [hr0] at hL
    simp only [Nat.cast_one, one_mul] at hL
    simp [hL]

end

end GinibreProducts
