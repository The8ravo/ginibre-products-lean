import GinibreProducts.Series.CriticalMass
import GinibreProducts.Series.BivariateChain
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.AtTopBot.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Genuine critical masses of finite chain factors

The regular and singular multiplier series remain in two independent formal
variables. Their joint weighted coefficient sums converge at the critical
radius. Finite separable expansions compute these actual sums from the
critical Fuss--Catalan evaluation. Positive masses satisfy the finite matrix
bounds used in the coefficient estimates.
-/

set_option autoImplicit false
open scoped BigOperators Topology

namespace GinibreProducts

noncomputable section


/-- A separated product has a separated coefficient, preserving factor order. -/
theorem bivariateCoeff_uMap_mul_vMap {R : Type*} [Semiring R]
    (A B : PowerSeries R) (x y : ℕ) :
    bivariateCoeff x y (bivariateUMap A * bivariateVMap B) =
      PowerSeries.coeff x A * PowerSeries.coeff y B := by
  simp only [bivariateCoeff, bivariateUMap, bivariateVMap,
    PowerSeries.coeff_mul_C, PowerSeries.coeff_map, PowerSeries.coeff_C_mul]

def scalarWeightedTerm (r : ℝ) (A : PowerSeries ℝ) (n : ℕ) : ℝ :=
  PowerSeries.coeff n A * r ^ n

def scalarWeightedMass (r : ℝ) (A : PowerSeries ℝ) : ℝ :=
  ∑' n, scalarWeightedTerm r A n

def bivariateWeightedTerm (r : ℝ) (A : BivariateSeries ℝ) (p : ℕ × ℕ) : ℝ :=
  bivariateCoeff p.1 p.2 A * r ^ (p.1 + p.2)

def bivariateWeightedMass (r : ℝ) (A : BivariateSeries ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, bivariateWeightedTerm r A p

theorem bivariateWeightedTerm_finset_sum {ι : Type*} [DecidableEq ι]
    (r : ℝ) (s : Finset ι) (A : ι → BivariateSeries ℝ) (p : ℕ × ℕ) :
    bivariateWeightedTerm r (∑ i ∈ s, A i) p =
      ∑ i ∈ s, bivariateWeightedTerm r (A i) p := by
  simp only [bivariateWeightedTerm, bivariateCoeff, map_sum, Finset.sum_mul]

theorem summable_scalarWeightedTerm_fuss_pow {K : ℕ} (hK : 0 < K) (ν : ℕ) :
    Summable (scalarWeightedTerm (rho K) (fussCatalanSeriesOver ℝ K ^ ν)) := by
  apply (summable_criticalPowerTerm hK ν).congr
  intro n
  simp only [criticalPowerTerm, scalarWeightedTerm, coeff_fussCatalanSeriesOver_pow]

theorem scalarWeightedMass_fuss_pow {K : ℕ} (hK : 0 < K) (ν : ℕ) :
    scalarWeightedMass (rho K) (fussCatalanSeriesOver ℝ K ^ ν) = tau K ^ ν := by
  exact tsum_fussCatalanSeriesOver_pow_critical hK ν



/-- The critical tree value is at least one for positive product length. -/
theorem one_le_tau {K : ℕ} (hK : 0 < K) : 1 ≤ tau K := by
  have hk : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  unfold tau
  exact (one_le_div hk).mpr (le_add_of_nonneg_right zero_le_one)

end

end GinibreProducts
