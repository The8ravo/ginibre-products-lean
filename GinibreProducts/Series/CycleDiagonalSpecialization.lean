import GinibreProducts.Series.EdgePath
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.Topology.UniformSpace.DiscreteUniformity

/-! Equal-variable specialization for the endpoint cycle coefficient. -/

namespace GinibreProducts

noncomputable section
open PowerSeries
open scoped PowerSeries.WithPiTopology

section Diagonal
variable {R : Type*} [CommRing R]

local instance : UniformSpace R := ⊥
attribute [local instance] DiscreteTopology.instContinuousSMul

/-- Set both variables of the iterated power-series ring equal to `X`. -/
def bivariateDiagonal : BivariateSeries R →+* PowerSeries R :=
  PowerSeries.eval₂Hom (φ := RingHom.id (PowerSeries R))
    continuous_id (PowerSeries.HasEval.X (R := R))

theorem coeff_bivariateDiagonal (F : BivariateSeries R) (n : ℕ) :
    PowerSeries.coeff n (bivariateDiagonal F) =
      ∑ p ∈ Finset.antidiagonal n, bivariateCoeff p.1 p.2 F := by
  have h := (PowerSeries.hasSum_eval₂
    (φ := RingHom.id (PowerSeries R)) continuous_id (PowerSeries.HasEval.X (R := R)) F).map
      (PowerSeries.coeff n) (PowerSeries.WithPiTopology.continuous_coeff R n)
  rw [bivariateDiagonal, PowerSeries.coe_eval₂Hom, ← h.tsum_eq,
    tsum_eq_sum (s := Finset.range (n + 1)), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  · apply Finset.sum_congr rfl
    intro i hi
    simp [PowerSeries.coeff_mul_X_pow',
      Nat.le_of_lt_succ (Finset.mem_range.mp hi), bivariateCoeff]
  · intro i hi
    simp [PowerSeries.coeff_mul_X_pow',
      show ¬ i ≤ n by simpa [Finset.mem_range] using hi]

@[simp] theorem bivariateDiagonal_bivariateVMap (F : PowerSeries R) :
    bivariateDiagonal (bivariateVMap F) = F := by
  simp [bivariateDiagonal, bivariateVMap, PowerSeries.coe_eval₂Hom]

@[simp] theorem bivariateDiagonal_bivariateUMap (F : PowerSeries R) :
    bivariateDiagonal (bivariateUMap F) = F := by
  apply PowerSeries.ext
  intro n
  rw [coeff_bivariateDiagonal, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_eq_single n]
  · simp [bivariateCoeff, bivariateUMap, PowerSeries.coeff_C]
  · intro i hi hn
    have h : n - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
    simp [bivariateCoeff, bivariateUMap, PowerSeries.coeff_C, h]
  · simp

@[simp] theorem bivariateDiagonal_bivariateU :
    bivariateDiagonal (bivariateU (R := R)) = X := by
  rw [← bivariateUMap_X, bivariateDiagonal_bivariateUMap]

@[simp] theorem bivariateDiagonal_bivariateV :
    bivariateDiagonal (bivariateV (R := R)) = X :=
  bivariateDiagonal_bivariateVMap X


private theorem derivative_bivariateUMap (F : PowerSeries R) :
    derivative (PowerSeries R) (bivariateUMap F) = bivariateUMap (derivative R F) := by
  ext n
  simp [bivariateUMap, coeff_derivative]

private theorem diagonal_euler_separated (F : PowerSeries R) :
    (2 : PowerSeries R) * bivariateDiagonal
      (bivariateU * derivative (PowerSeries R) (bivariateUMap F * bivariateVMap F)) =
      X * derivative R (bivariateDiagonal (bivariateUMap F * bivariateVMap F)) := by
  have hV : derivative (PowerSeries R) (bivariateVMap F) = 0 := by simp [bivariateVMap]
  simp only [Derivation.leibniz, derivative_bivariateUMap, hV, smul_eq_mul, mul_zero, zero_add,
    map_mul, bivariateDiagonal_bivariateU, bivariateDiagonal_bivariateUMap,
    bivariateDiagonal_bivariateVMap]
  ring

open Ribbon.CornerFactors

/-- The first-variable Euler derivative becomes half the total Euler derivative
after specialization. Each nonzero transfer entry is the same one-variable
corner series in each of the two variables. -/
theorem diagonal_euler_edgeTransfer (K : ℕ) (s t : EdgeState K) :
    (2 : PowerSeries R) * bivariateDiagonal
      (bivariateU * derivative (PowerSeries R) (edgeTransfer K s t)) =
      X * derivative R (bivariateDiagonal (edgeTransfer K s t)) := by
  rw [edgeTransfer_apply]
  split
  · let F : PowerSeries R := sideFactor K X (fussCatalanSeriesOver R K) (edgeTransitionCorner s t)
    have hF : pairFactor K bivariateU bivariateV (bivariateFussLeft K) (bivariateFussRight K)
        (edgeTransitionCorner s t) = bivariateUMap F * bivariateVMap F := by
      rw [pairFactor_eq_two_sides]
      simp [F, sideFactor, bivariateFussLeft, bivariateFussRight, map_mul, map_pow]
    rw [hF]
    exact diagonal_euler_separated F
  · simp

/-- Coefficients of a formal Euler derivative. -/
theorem coeff_euler_derivative (F : PowerSeries R) (n : ℕ) :
    coeff n (X * derivative R F) = (n : R) * coeff n F := by
  cases n <;> simp [coeff_derivative, mul_comm]
end Diagonal
end
end GinibreProducts
