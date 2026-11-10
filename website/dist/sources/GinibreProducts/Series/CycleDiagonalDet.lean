import GinibreProducts.Series.ChainMatrix
import GinibreProducts.Series.FussCatalan
import Mathlib.Tactic.LinearCombination

/-!
# Diagonal specialization of the chain determinant

The exact determinant identity for equal face variables is the algebraic input
to the one-face exceptional cycle calculation.  It follows from the actual
chain matrix determinant and the Fuss--Catalan tree equation.  The formal
trace-log/determinant identity is a separate obligation.
-/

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

theorem cycleTreeSeries_ne_zero (K : ℕ) : cycleTreeSeries K ≠ 0 := by
  have hconst : PowerSeries.constantCoeff (cycleTreeSeries K) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [cycleTreeSeries]
  intro h
  rw [h] at hconst
  norm_num at hconst

/-- The diagonal tree equation supplies the scalar relation needed for the
determinant calculation. -/
theorem cycleTreeSeries_block_relation (K : ℕ) :
    (PowerSeries.X * PowerSeries.X : PowerSeries ℚ) *
      (cycleTreeSeries K * cycleTreeSeries K) ^ (K + 1) =
      cycleTreeSeries K * cycleTreeSeries K -
        (cycleTreeSeries K + cycleTreeSeries K) + 1 := by
  have hF : X * cycleTreeSeries K ^ (K + 1) = cycleTreeSeries K - 1 := by
    linear_combination -(cycleTreeSeries_equation K)
  exact chainBlock_scalar_of_tree_equations K _ _ _ _ hF hF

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
  have hq : (PowerSeries.X * PowerSeries.X : PowerSeries ℚ) ≠ 0 :=
    mul_ne_zero X_ne_zero X_ne_zero
  have hp : cycleTreeSeries K * cycleTreeSeries K ≠ 0 :=
    mul_ne_zero (cycleTreeSeries_ne_zero K) (cycleTreeSeries_ne_zero K)
  rw [chainResolvent_det K (cycleTreeSeries K) (cycleTreeSeries K)
    (PowerSeries.X * PowerSeries.X)
    (cycleTreeSeries_block_relation K) hq hp]
  exact chainContinuant_self (cycleTreeSeries K) K

end
end GinibreProducts
