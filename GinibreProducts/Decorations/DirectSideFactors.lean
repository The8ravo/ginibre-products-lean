import GinibreProducts.Decorations.DirectCornerCounts
import GinibreProducts.Decorations.SideFiniteFactors

/-!
# A direct word and its assigned retained corner

This module forms the actual side product from a finite direct colour word
and exactly one retained corner.  Its exponents are counted from the
literal corner occurrences, and its critical mass is the convergent
coefficient sum of that product.  Graph reconstruction must supply the
assignment of direct words and the one-corner-per-side bijection.
-/

set_option autoImplicit false

namespace GinibreProducts.Decorations

noncomputable section

open Ribbon.ColorChain Ribbon.CornerFactors

/-- Local direct-side data; incidence compatibility is supplied by the
graph reconstruction in which these data are used. -/
structure DirectSideData (K : ℕ) where
  word : DirectWords K
  retainedColor : Fin (K + 1)
  retainedFirst : Bool
  retainedSecond : Bool

def directSideRetainedCorner {K : ℕ} (d : DirectSideData K) : Corner :=
  retainedCorner d.retainedColor.val d.retainedFirst d.retainedSecond

/-- Exactly one retained occurrence is appended to the actual word interior. -/
def directSideCorners {K : ℕ} (d : DirectSideData K) : List Corner :=
  directWordCorners d.word ++ [directSideRetainedCorner d]

def directSideExposed {K : ℕ} (d : DirectSideData K) : ℕ :=
  exposedCount K (directSideCorners d)

def directSideShift {K : ℕ} (d : DirectSideData K) : ℕ :=
  upperCount (directSideCorners d)

theorem directSideExposed_le {K : ℕ} (d : DirectSideData K) :
    directSideExposed d ≤ 8 * (K + 1) := by
  have hw := directWordCorners_exposedCount_le_seven_mul d.word
  have hc := retainedCorner_exposed_le (Nat.le_of_lt_succ d.retainedColor.isLt)
    d.retainedFirst d.retainedSecond
  simp only [directSideExposed, directSideCorners, exposedCount_append,
    exposedCount_cons, exposedCount_nil, Nat.add_zero, directSideRetainedCorner]
  omega

theorem directSideShift_le_three {K : ℕ} (d : DirectSideData K) :
    directSideShift d ≤ 3 := by
  have hw := directWordCorners_upperCount_le d.word
  have hc := retainedCorner_upperIndicator_le d.retainedColor.val
    d.retainedFirst d.retainedSecond
  simp only [directSideShift, directSideCorners, upperCount_append,
    upperCount_cons, upperCount_nil, Nat.add_zero, directSideRetainedCorner]
  omega

theorem directSideShift_le {K : ℕ} (d : DirectSideData K) : directSideShift d ≤ 4 := by
  have h := directSideShift_le_three d
  omega

def directSideFactor {R : Type*} [CommMonoid R] {K : ℕ}
    (d : DirectSideData K) (z f : R) : R :=
  sidePieceFactor K z f (directWordCorners d.word) *
    sideFactor K z f (directSideRetainedCorner d)

theorem directSideFactor_eq_monomial {R : Type*} [CommMonoid R] {K : ℕ}
    (d : DirectSideData K) (z f : R) :
    directSideFactor d z f = z ^ directSideShift d * f ^ directSideExposed d := by
  simp only [directSideFactor, sidePieceFactor_eq_counts, sideFactor,
    directSideShift, directSideExposed, directSideCorners,
    upperCount_append, upperCount_cons, upperCount_nil,
    exposedCount_append, exposedCount_cons, exposedCount_nil, Nat.add_zero, pow_add]
  ac_rfl

def directSideSeries {K : ℕ} (d : DirectSideData K) : PowerSeries ℝ :=
  directSideFactor d PowerSeries.X (fussCatalanSeriesOver ℝ K)

def directSideCriticalMass {K : ℕ} (d : DirectSideData K) : ℝ :=
  directSideFactor d (rho K) (tau K)

theorem directSideSeries_eq_monomial {K : ℕ} (d : DirectSideData K) :
    directSideSeries d = PowerSeries.X ^ directSideShift d *
      fussCatalanSeriesOver ℝ K ^ directSideExposed d :=
  directSideFactor_eq_monomial d _ _

theorem directSideCriticalMass_eq {K : ℕ} (d : DirectSideData K) :
    directSideCriticalMass d = rho K ^ directSideShift d * tau K ^ directSideExposed d :=
  directSideFactor_eq_monomial d _ _

theorem directSideCriticalMass_nonneg {K : ℕ} (hK : 0 < K) (d : DirectSideData K) :
    0 ≤ directSideCriticalMass d := by
  rw [directSideCriticalMass_eq]
  exact mul_nonneg (pow_nonneg (rho_pos hK).le _) (pow_nonneg (tau_pos hK).le _)

/-- The retained factor is the literal corner-table factor of `GraphWeights`. -/
theorem directSideCriticalMass_eq_products {K : ℕ} (d : DirectSideData K) :
    directSideCriticalMass d =
      sidePieceFactor K (rho K) (tau K) (directWordCorners d.word) *
        retainedCornerFactor K d.retainedColor.val d.retainedFirst d.retainedSecond := rfl

theorem scalarWeightedMass_directSideSeries {K : ℕ} (hK : 0 < K)
    (d : DirectSideData K) :
    scalarWeightedMass (rho K) (directSideSeries d) = directSideCriticalMass d := by
  rw [directSideSeries_eq_monomial, directSideCriticalMass_eq,
    shiftedFussPower_criticalMass hK]

theorem summable_scalarWeightedTerm_directSideSeries {K : ℕ} (hK : 0 < K)
    (d : DirectSideData K) :
    Summable (scalarWeightedTerm (rho K) (directSideSeries d)) := by
  rw [directSideSeries_eq_monomial]
  exact summable_shiftedFussPower_weightedTerm hK _ _

/-- The direct-side coefficient envelope uses its actual convergent mass,
with the same absolute constant as the other finite side factors. -/
theorem directSideSeries_weightedCoefficient_bound {K : ℕ} (hK : 0 < K)
    (d : DirectSideData K) (m : ℕ) :
    scalarWeightedTerm (rho K) (directSideSeries d) m ≤
      sideFiniteCoefficientConstant *
        scalarWeightedMass (rho K) (directSideSeries d) * sideWeight m := by
  rw [directSideSeries_eq_monomial]
  exact shiftedFussPower_coefficient_le_mass hK (directSideShift_le d)
    (directSideExposed_le d) m

end

end GinibreProducts.Decorations
