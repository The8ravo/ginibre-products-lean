import GinibreProducts.Decorations.LiteralEdgeCoefficient
import GinibreProducts.Estimates.FiniteFussMultiplier

/-!
# The literal edge multiplier as a bounded finite Fuss multiplier

Each term uses the actual end records and one retained corner on each side.
The separated chain expansion supplies a finite sum with weight one. Its
shifts and tree-series exponents satisfy the same bounds for every colour
choice, and its critical mass is the original literal amplitude.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations
noncomputable section

open Estimates

namespace LiteralBlockEdgeData

variable {K : ℕ} (d : LiteralBlockEdgeData K)

/-- The actual two-index finite expansion of the chain multiplier. -/
def finiteMultiplier : FiniteFussMultiplier K
    (Fin (min d.leftIndex.val d.rightIndex.val + 1) ×
      Fin (max d.leftIndex.val d.rightIndex.val + 1)) where
  weight _ := 1
  alpha p := sideFiniteShift
    (d.sideData (.multiplier d.leftIndex d.rightIndex p.1 p.2) true)
  beta p := sideFiniteShift
    (d.sideData (.multiplier d.leftIndex d.rightIndex p.1 p.2) false)
  mu p := sideFiniteExposed
    (d.sideData (.multiplier d.leftIndex d.rightIndex p.1 p.2) true)
  nu p := sideFiniteExposed
    (d.sideData (.multiplier d.leftIndex d.rightIndex p.1 p.2) false)
  weight_nonneg _ := zero_le_one

/-- The abstract shifted-power term is the original literal product. -/
theorem finiteMultiplier_termSeries
    (p : Fin (min d.leftIndex.val d.rightIndex.val + 1) ×
      Fin (max d.leftIndex.val d.rightIndex.val + 1)) :
    d.finiteMultiplier.termSeries p =
      d.termSeries (.multiplier d.leftIndex d.rightIndex p.1 p.2) := by
  simp only [FiniteFussMultiplier.termSeries, finiteMultiplier, one_smul,
    termSeries, sideFiniteSeries_eq_monomial]

/-- The arbitrary finite multiplier represents the actual full multiplier. -/
theorem finiteMultiplier_series :
    d.finiteMultiplier.series = d.multiplierSeries := by
  unfold FiniteFussMultiplier.series
  rw [Fintype.sum_prod_type, d.multiplierSeries_eq_sum_sideFiniteSeries]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact d.finiteMultiplier_termSeries (i, j)

/-- These bounds follow from the actual side records and do not depend on
the number of finite summands or on the vertex degrees. -/
theorem finiteMultiplier_bounded : d.finiteMultiplier.Bounded 8 4 := by
  intro p
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact sideFiniteShift_le
      (d.sideData (.multiplier d.leftIndex d.rightIndex p.1 p.2) true)
  · exact sideFiniteShift_le
      (d.sideData (.multiplier d.leftIndex d.rightIndex p.1 p.2) false)
  · exact_mod_cast sideFiniteExposed_le
      (d.sideData (.multiplier d.leftIndex d.rightIndex p.1 p.2) true)
  · exact_mod_cast sideFiniteExposed_le
      (d.sideData (.multiplier d.leftIndex d.rightIndex p.1 p.2) false)

/-- The finite-multiplier mass is the genuine literal critical amplitude.
The identity also covers a zero mass. -/
theorem finiteMultiplier_criticalMass (hK : 0 < K) :
    d.finiteMultiplier.criticalMass = d.multiplierAmplitude := by
  rw [← d.finiteMultiplier.total_mass hK, d.finiteMultiplier_series,
    d.weightedMass_multiplierSeries hK]

end LiteralBlockEdgeData

end
end GinibreProducts.Decorations
