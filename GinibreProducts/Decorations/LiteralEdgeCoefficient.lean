import GinibreProducts.Decorations.SideFiniteFactors
import GinibreProducts.Decorations.DirectSideFactors
import GinibreProducts.Decorations.RawEndBounds
import GinibreProducts.Decorations.TerminalColorIndex
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Coefficient envelopes for literal finite edge factors

The block factors use two actual end records and the reversed indices of
their terminal lower colours.  The regular and multiplier kernels are
expanded into their proved finite separated summands.  Each side of every
summand is exactly a `SideFiniteData`, including its one retained corner.

A direct factor uses the same actual word interior on its two sides and
one retained corner on each side.  Its two side records are therefore
`DirectSideData`.  The amplitudes below are derived from these literal
products and the convergent critical chain masses.  No graph reconstruction
or assignment of global corner occurrences is assumed.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations

noncomputable section
attribute [local instance] Classical.propDecidable
open Ribbon.ColorChain Ribbon.CornerFactors

/-- One retained-corner occurrence assigned to one side. -/
structure LiteralRetainedCorner (K : ℕ) where
  color : Fin (K + 1)
  first : Bool
  second : Bool

namespace LiteralRetainedCorner

def corner {K : ℕ} (c : LiteralRetainedCorner K) : Corner :=
  retainedCorner c.color.val c.first c.second

def factor {R : Type*} [CommMonoid R] {K : ℕ}
    (c : LiteralRetainedCorner K) (z f : R) : R :=
  sideFactor K z f c.corner

def criticalMass {K : ℕ} (c : LiteralRetainedCorner K) : ℝ :=
  retainedCornerFactor K c.color.val c.first c.second

theorem criticalMass_eq_factor {K : ℕ} (c : LiteralRetainedCorner K) :
    c.criticalMass = c.factor (rho K) (tau K) := rfl

theorem criticalMass_nonneg {K : ℕ} (hK : 0 < K)
    (c : LiteralRetainedCorner K) : 0 ≤ c.criticalMass :=
  retainedCornerFactor_nonneg hK _ _

end LiteralRetainedCorner

private theorem shiftedFuss_weightedTerm_nonneg {K : ℕ} (hK : 0 < K)
    (t ν m : ℕ) :
    0 ≤ scalarWeightedTerm (rho K)
      (PowerSeries.X ^ t * fussCatalanSeriesOver ℝ K ^ ν) m := by
  have hc : SeriesCoeffNonnegative
      (PowerSeries.X ^ t * fussCatalanSeriesOver ℝ K ^ ν) :=
    ((SeriesCoeffNonnegative.X (R := ℝ)).pow t).mul
      ((SeriesCoeffNonnegative.fuss (R := ℝ) K).pow ν)
  exact mul_nonneg (hc m) (pow_nonneg (rho_pos hK).le m)

private theorem sideFinite_weightedTerm_nonneg {K : ℕ} (hK : 0 < K)
    (d : SideFiniteData K) (m : ℕ) :
    0 ≤ scalarWeightedTerm (rho K) (sideFiniteSeries d) m := by
  rw [sideFiniteSeries_eq_monomial]
  exact shiftedFuss_weightedTerm_nonneg hK _ _ _

/-- Independent scalar coefficient envelopes multiply with their actual
critical amplitudes. -/
theorem sideFinitePair_weightedCoefficient_bound {K : ℕ} (hK : 0 < K)
    (d0 d1 : SideFiniteData K) (x y : ℕ) :
    bivariateWeightedTerm (rho K)
      (bivariateUMap (sideFiniteSeries d0) *
        bivariateVMap (sideFiniteSeries d1)) (x, y) ≤
      sideFiniteCoefficientConstant ^ 2 *
        (sideFiniteCriticalMass d0 * sideFiniteCriticalMass d1) *
          sideWeight x * sideWeight y := by
  have h0 := sideFiniteSeries_weightedCoefficient_bound hK d0 x
  have h1 := sideFiniteSeries_weightedCoefficient_bound hK d1 y
  rw [scalarWeightedMass_sideFiniteSeries hK] at h0 h1
  rw [bivariateWeightedTerm_uMap_mul_vMap]
  calc
    _ ≤ (sideFiniteCoefficientConstant * sideFiniteCriticalMass d0 * sideWeight x) *
        (sideFiniteCoefficientConstant * sideFiniteCriticalMass d1 * sideWeight y) :=
      mul_le_mul h0 h1 (sideFinite_weightedTerm_nonneg hK d1 y)
        (mul_nonneg (mul_nonneg sideFiniteCoefficientConstant_pos.le
          (sideFiniteCriticalMass_nonneg hK d0)) (sideWeight_nonneg x))
    _ = _ := by ring

/-- The fixed literal ends and the two separate retained-corner occurrences
used for either finite block-kernel mode. -/
structure LiteralBlockEdgeData (K : ℕ) where
  leftColor : Fin (K + 1)
  rightColor : Fin (K + 1)
  leftEnd : EndChainData K leftColor.val
  rightEnd : EndChainData K rightColor.val
  corner0 : LiteralRetainedCorner K
  corner1 : LiteralRetainedCorner K

namespace LiteralBlockEdgeData

variable {K : ℕ} (d : LiteralBlockEdgeData K)

/-- The chain matrix index is the reversed actual terminal lower colour. -/
def leftIndex : Fin K := lowerColorChainEquiv K
  (endChainTerminalFin (Nat.le_of_lt_succ d.leftColor.isLt) d.leftEnd)

def rightIndex : Fin K := lowerColorChainEquiv K
  (endChainTerminalFin (Nat.le_of_lt_succ d.rightColor.isLt) d.rightEnd)

/-- `true` is the first formal variable and the retained occurrence `corner0`. -/
def sideCorner (side : Bool) : LiteralRetainedCorner K :=
  if side then d.corner0 else d.corner1

def sidePrefix {R : Type*} [CommMonoid R] (side : Bool) (z f : R) : R :=
  (sidePieceFactor K z f (endChainCorners d.leftEnd) *
    sidePieceFactor K z f (endChainCorners d.rightEnd)) *
      (d.sideCorner side).factor z f

/-- Both sides retain the same literal end records; the separated kernel
term and selected side provide the remaining fields. -/
def sideData (q : FiniteChainTerm K) (side : Bool) : SideFiniteData K where
  leftColor := d.leftColor
  rightColor := d.rightColor
  leftEnd := d.leftEnd
  rightEnd := d.rightEnd
  retainedColor := (d.sideCorner side).color
  retainedFirst := (d.sideCorner side).first
  retainedSecond := (d.sideCorner side).second
  kernel := q
  kernelSide := side

theorem sideData_series (q : FiniteChainTerm K) (side : Bool) :
    sideFiniteSeries (d.sideData q side) =
      d.sidePrefix side PowerSeries.X (fussCatalanSeriesOver ℝ K) *
        finiteChainSideFactor q side PowerSeries.X (fussCatalanSeriesOver ℝ K) := rfl

theorem sideData_criticalMass (q : FiniteChainTerm K) (side : Bool) :
    sideFiniteCriticalMass (d.sideData q side) =
      d.sidePrefix side (rho K) (tau K) *
        finiteChainSideFactor q side (rho K) (tau K) := rfl

def termSeries (q : FiniteChainTerm K) : BivariateSeries ℝ :=
  bivariateUMap (sideFiniteSeries (d.sideData q true)) *
    bivariateVMap (sideFiniteSeries (d.sideData q false))

theorem termSeries_weightedTerm_nonneg (hK : 0 < K)
    (q : FiniteChainTerm K) (x y : ℕ) :
    0 ≤ bivariateWeightedTerm (rho K) (d.termSeries q) (x, y) := by
  unfold termSeries
  rw [bivariateWeightedTerm_uMap_mul_vMap]
  exact mul_nonneg (sideFinite_weightedTerm_nonneg hK _ x)
    (sideFinite_weightedTerm_nonneg hK _ y)

theorem summable_weightedTerm_termSeries (hK : 0 < K) (q : FiniteChainTerm K) :
    Summable (bivariateWeightedTerm (rho K) (d.termSeries q)) := by
  unfold termSeries
  exact summable_bivariateWeightedTerm_uMap_mul_vMap _ _ _
    (summable_scalarWeightedTerm_sideFiniteSeries hK (d.sideData q true))
    (summable_scalarWeightedTerm_sideFiniteSeries hK (d.sideData q false))

theorem weightedMass_termSeries (hK : 0 < K) (q : FiniteChainTerm K) :
    bivariateWeightedMass (rho K) (d.termSeries q) =
      sideFiniteCriticalMass (d.sideData q true) *
        sideFiniteCriticalMass (d.sideData q false) := by
  unfold termSeries
  rw [bivariateWeightedMass_uMap_mul_vMap _ _ _
    (summable_scalarWeightedTerm_sideFiniteSeries hK (d.sideData q true))
    (summable_scalarWeightedTerm_sideFiniteSeries hK (d.sideData q false))]
  simp only [scalarWeightedMass_sideFiniteSeries hK]

/-- The actual two end side factors and one retained corner per side,
followed by the specified genuine bivariate kernel. -/
def withKernel (A : BivariateSeries ℝ) : BivariateSeries ℝ :=
  (bivariateUMap (d.sidePrefix true PowerSeries.X (fussCatalanSeriesOver ℝ K)) *
    bivariateVMap (d.sidePrefix false PowerSeries.X (fussCatalanSeriesOver ℝ K))) * A

theorem termSeries_eq_withKernel (q : FiniteChainTerm K) :
    d.termSeries q = d.withKernel (finiteChainTermSeries q) := by
  unfold termSeries withKernel
  rw [d.sideData_series q true, d.sideData_series q false,
    finiteChainTermSeries_eq_side_factors]
  simp only [map_mul]
  ring

theorem withKernel_sum {ι : Type*} [Fintype ι] (q : ι → FiniteChainTerm K) :
    d.withKernel (∑ i : ι, finiteChainTermSeries (q i)) =
      ∑ i : ι, d.termSeries (q i) := by
  unfold withKernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (d.termSeries_eq_withKernel (q i)).symm

/-- The raw ends exclude terminal endpoint masses.  Their two-side corner
products are the actual factors on the two sides of the finite kernel. -/
def rawCornerMass : ℝ :=
  rawEndWeight K d.leftColor.val d.leftEnd *
    rawEndWeight K d.rightColor.val d.rightEnd *
      d.corner0.criticalMass * d.corner1.criticalMass

theorem rawCornerMass_nonneg (hK : 0 < K) : 0 ≤ d.rawCornerMass :=
  mul_nonneg (mul_nonneg
    (mul_nonneg (rawEndWeight_nonneg hK d.leftEnd)
      (rawEndWeight_nonneg hK d.rightEnd))
        (LiteralRetainedCorner.criticalMass_nonneg hK d.corner0))
    (LiteralRetainedCorner.criticalMass_nonneg hK d.corner1)

theorem sidePrefix_critical_products :
    d.sidePrefix true (rho K) (tau K) *
      d.sidePrefix false (rho K) (tau K) = d.rawCornerMass := by
  simp only [sidePrefix, sideCorner, rawCornerMass,
    LiteralRetainedCorner.criticalMass_eq_factor, Bool.false_eq_true,
    if_false, if_true]
  unfold rawEndWeight
  rw [pieceFactor_eq_sidePieceFactors, pieceFactor_eq_sidePieceFactors]
  ring

private theorem finiteTerm_critical_products (hK : 0 < K)
    (q : FiniteChainTerm K) :
    finiteChainSideFactor q true (rho K) (tau K) *
      finiteChainSideFactor q false (rho K) (tau K) =
        bivariateWeightedMass (rho K) (finiteChainTermSeries q) := by
  unfold finiteChainTermSeries
  rw [bivariateWeightedMass_separatedFussSummand hK]
  simp only [finiteChainSideFactor, finiteChainKernelShift, finiteChainExponent,
    Bool.false_eq_true, if_false, if_true, pow_one, pow_add]
  ring

theorem term_critical_products (hK : 0 < K) (q : FiniteChainTerm K) :
    sideFiniteCriticalMass (d.sideData q true) *
      sideFiniteCriticalMass (d.sideData q false) =
        d.rawCornerMass * bivariateWeightedMass (rho K) (finiteChainTermSeries q) := by
  rw [d.sideData_criticalMass q true, d.sideData_criticalMass q false]
  calc
    _ = (d.sidePrefix true (rho K) (tau K) *
        d.sidePrefix false (rho K) (tau K)) *
      (finiteChainSideFactor q true (rho K) (tau K) *
        finiteChainSideFactor q false (rho K) (tau K)) := by ring
    _ = _ := by rw [d.sidePrefix_critical_products, finiteTerm_critical_products hK]

theorem sum_term_critical_products {ι : Type*} [Fintype ι] (hK : 0 < K)
    (q : ι → FiniteChainTerm K) :
    (∑ i : ι, sideFiniteCriticalMass (d.sideData (q i) true) *
      sideFiniteCriticalMass (d.sideData (q i) false)) =
        d.rawCornerMass * bivariateWeightedMass (rho K)
          (∑ i : ι, finiteChainTermSeries (q i)) := by
  calc
    _ = ∑ i : ι, d.rawCornerMass *
        bivariateWeightedMass (rho K) (finiteChainTermSeries (q i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact d.term_critical_products hK (q i)
    _ = d.rawCornerMass *
        ∑ i : ι, bivariateWeightedMass (rho K) (finiteChainTermSeries (q i)) :=
      (Finset.mul_sum _ _ _).symm
    _ = _ := by
      rw [bivariateWeightedMass_finset_sum (rho K) Finset.univ
        (fun i : ι => finiteChainTermSeries (q i))
        (fun _ _ => summable_separatedFussSummand hK _ _)]

/-- Finite expansion computes the actual convergent critical sum, even
when an individual critical amplitude is zero. -/
theorem weightedMass_finiteKernel {ι : Type*} [Fintype ι] (hK : 0 < K)
    (q : ι → FiniteChainTerm K) :
    bivariateWeightedMass (rho K)
      (d.withKernel (∑ i : ι, finiteChainTermSeries (q i))) =
        d.rawCornerMass * bivariateWeightedMass (rho K)
          (∑ i : ι, finiteChainTermSeries (q i)) := by
  rw [d.withKernel_sum, bivariateWeightedMass_finset_sum (rho K) Finset.univ
    (fun i : ι => d.termSeries (q i))
    (fun i _ => d.summable_weightedTerm_termSeries hK (q i))]
  calc
    _ = ∑ i : ι, sideFiniteCriticalMass (d.sideData (q i) true) *
        sideFiniteCriticalMass (d.sideData (q i) false) := by
      apply Finset.sum_congr rfl
      intro i _
      exact d.weightedMass_termSeries hK (q i)
    _ = _ := d.sum_term_critical_products hK q

theorem finiteKernel_weightedCoefficient_bound {ι : Type*} [Fintype ι]
    (hK : 0 < K) (q : ι → FiniteChainTerm K) (x y : ℕ) :
    bivariateWeightedTerm (rho K)
      (d.withKernel (∑ i : ι, finiteChainTermSeries (q i))) (x, y) ≤
      sideFiniteCoefficientConstant ^ 2 *
        (d.rawCornerMass * bivariateWeightedMass (rho K)
          (∑ i : ι, finiteChainTermSeries (q i))) * sideWeight x * sideWeight y := by
  rw [d.withKernel_sum, bivariateWeightedTerm_finset_sum]
  calc
    _ ≤ ∑ i : ι, sideFiniteCoefficientConstant ^ 2 *
        (sideFiniteCriticalMass (d.sideData (q i) true) *
          sideFiniteCriticalMass (d.sideData (q i) false)) * sideWeight x * sideWeight y := by
      apply Finset.sum_le_sum
      intro i _
      exact sideFinitePair_weightedCoefficient_bound hK _ _ x y
    _ = sideFiniteCoefficientConstant ^ 2 *
        (∑ i : ι, sideFiniteCriticalMass (d.sideData (q i) true) *
          sideFiniteCriticalMass (d.sideData (q i) false)) * sideWeight x * sideWeight y := by
      simp only [Finset.mul_sum, Finset.sum_mul]
    _ = _ := by rw [d.sum_term_critical_products hK q]

def regularSeries : BivariateSeries ℝ :=
  d.withKernel (bivariateFussRegular K d.leftIndex d.rightIndex)

def multiplierSeries : BivariateSeries ℝ :=
  d.withKernel (bivariateFussMultiplier K d.leftIndex d.rightIndex)

def regularAmplitude : ℝ :=
  d.rawCornerMass * regularMassMatrix K d.leftIndex d.rightIndex

def multiplierAmplitude : ℝ :=
  d.rawCornerMass * multiplierMassMatrix K d.leftIndex d.rightIndex

theorem regularAmplitude_nonneg (hK : 0 < K) : 0 ≤ d.regularAmplitude :=
  mul_nonneg (d.rawCornerMass_nonneg hK) (regularMassMatrix_bounds hK _ _).1

theorem multiplierAmplitude_nonneg (hK : 0 < K) : 0 ≤ d.multiplierAmplitude :=
  mul_nonneg (d.rawCornerMass_nonneg hK) (multiplierMassMatrix_bounds hK _ _).1

/-- Each displayed regular summand consists of two actual side records. -/
theorem regularSeries_eq_sum_sideFiniteSeries :
    d.regularSeries =
      ∑ j : Fin (min d.leftIndex.val d.rightIndex.val + 1),
        d.termSeries (.regular d.leftIndex d.rightIndex j) := by
  unfold regularSeries
  rw [bivariateFussRegular_eq_finiteChainTerms]
  exact d.withKernel_sum _

/-- The multiplier has its actual double finite separated expansion. -/
theorem multiplierSeries_eq_sum_sideFiniteSeries :
    d.multiplierSeries =
      ∑ i : Fin (min d.leftIndex.val d.rightIndex.val + 1),
        ∑ j : Fin (max d.leftIndex.val d.rightIndex.val + 1),
          d.termSeries (.multiplier d.leftIndex d.rightIndex i j) := by
  unfold multiplierSeries
  rw [bivariateFussMultiplier_eq_finiteChainTerms]
  change d.withKernel
      (∑ i : Fin (min d.leftIndex.val d.rightIndex.val + 1),
        ∑ j : Fin (max d.leftIndex.val d.rightIndex.val + 1),
          finiteChainTermSeries (.multiplier d.leftIndex d.rightIndex i j)) = _
  unfold withKernel
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact (d.termSeries_eq_withKernel _).symm

theorem summable_weightedTerm_regularSeries (hK : 0 < K) :
    Summable (bivariateWeightedTerm (rho K) d.regularSeries) := by
  rw [d.regularSeries_eq_sum_sideFiniteSeries]
  apply summable_bivariateWeightedTerm_finset_sum
  intro j _
  exact d.summable_weightedTerm_termSeries hK _

theorem summable_weightedTerm_multiplierSeries (hK : 0 < K) :
    Summable (bivariateWeightedTerm (rho K) d.multiplierSeries) := by
  rw [d.multiplierSeries_eq_sum_sideFiniteSeries]
  apply summable_bivariateWeightedTerm_finset_sum
  intro i _
  apply summable_bivariateWeightedTerm_finset_sum
  intro j _
  exact d.summable_weightedTerm_termSeries hK _

theorem weightedMass_regularSeries (hK : 0 < K) :
    bivariateWeightedMass (rho K) d.regularSeries = d.regularAmplitude := by
  have h := d.weightedMass_finiteKernel hK
    (fun j : Fin (min d.leftIndex.val d.rightIndex.val + 1) =>
      FiniteChainTerm.regular d.leftIndex d.rightIndex j)
  simp_rw [← bivariateFussRegular_eq_finiteChainTerms] at h
  rw [bivariateWeightedMass_bivariateFussRegular hK] at h
  exact h

theorem weightedMass_multiplierSeries (hK : 0 < K) :
    bivariateWeightedMass (rho K) d.multiplierSeries = d.multiplierAmplitude := by
  have h := d.weightedMass_finiteKernel hK
    (fun p : Fin (min d.leftIndex.val d.rightIndex.val + 1) ×
        Fin (max d.leftIndex.val d.rightIndex.val + 1) =>
      FiniteChainTerm.multiplier d.leftIndex d.rightIndex p.1 p.2)
  simp_rw [Fintype.sum_prod_type] at h
  simp_rw [← bivariateFussMultiplier_eq_finiteChainTerms] at h
  rw [bivariateWeightedMass_bivariateFussMultiplier hK] at h
  exact h

theorem regularSeries_weightedTerm_nonneg (hK : 0 < K) (x y : ℕ) :
    0 ≤ bivariateWeightedTerm (rho K) d.regularSeries (x, y) := by
  rw [d.regularSeries_eq_sum_sideFiniteSeries, bivariateWeightedTerm_finset_sum]
  exact Finset.sum_nonneg fun j _ => d.termSeries_weightedTerm_nonneg hK _ x y

theorem multiplierSeries_weightedTerm_nonneg (hK : 0 < K) (x y : ℕ) :
    0 ≤ bivariateWeightedTerm (rho K) d.multiplierSeries (x, y) := by
  rw [d.multiplierSeries_eq_sum_sideFiniteSeries, bivariateWeightedTerm_finset_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [bivariateWeightedTerm_finset_sum]
  exact Finset.sum_nonneg fun j _ => d.termSeries_weightedTerm_nonneg hK _ x y

theorem regularSeries_weightedCoefficient_bound (hK : 0 < K) (x y : ℕ) :
    bivariateWeightedTerm (rho K) d.regularSeries (x, y) ≤
      sideFiniteCoefficientConstant ^ 2 * d.regularAmplitude * sideWeight x * sideWeight y := by
  have h := d.finiteKernel_weightedCoefficient_bound hK
    (fun j : Fin (min d.leftIndex.val d.rightIndex.val + 1) =>
      FiniteChainTerm.regular d.leftIndex d.rightIndex j) x y
  simp_rw [← bivariateFussRegular_eq_finiteChainTerms] at h
  rw [bivariateWeightedMass_bivariateFussRegular hK] at h
  exact h

theorem multiplierSeries_weightedCoefficient_bound (hK : 0 < K) (x y : ℕ) :
    bivariateWeightedTerm (rho K) d.multiplierSeries (x, y) ≤
      sideFiniteCoefficientConstant ^ 2 * d.multiplierAmplitude * sideWeight x * sideWeight y := by
  have h := d.finiteKernel_weightedCoefficient_bound hK
    (fun p : Fin (min d.leftIndex.val d.rightIndex.val + 1) ×
        Fin (max d.leftIndex.val d.rightIndex.val + 1) =>
      FiniteChainTerm.multiplier d.leftIndex d.rightIndex p.1 p.2) x y
  simp_rw [Fintype.sum_prod_type] at h
  simp_rw [← bivariateFussMultiplier_eq_finiteChainTerms] at h
  rw [bivariateWeightedMass_bivariateFussMultiplier hK] at h
  exact h

theorem regularAmplitude_le_inverse_color (hK : 0 < K) :
    d.regularAmplitude ≤ d.rawCornerMass / ((K : ℝ) + 1) := by
  calc
    _ ≤ d.rawCornerMass * (1 / ((K : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (regularMassMatrix_bounds hK _ _).2
        (d.rawCornerMass_nonneg hK)
    _ = _ := by ring

theorem multiplierAmplitude_le_rawCornerMass (hK : 0 < K) :
    d.multiplierAmplitude ≤ d.rawCornerMass := by
  calc
    _ ≤ d.rawCornerMass * 1 :=
      mul_le_mul_of_nonneg_left (multiplierMassMatrix_bounds hK _ _).2
        (d.rawCornerMass_nonneg hK)
    _ = _ := mul_one _

/-- The regular amplitude carries the proved common inverse colour factor. -/
theorem regularSeries_weightedCoefficient_inverse_bound (hK : 0 < K) (x y : ℕ) :
    bivariateWeightedTerm (rho K) d.regularSeries (x, y) ≤
      sideFiniteCoefficientConstant ^ 2 *
        (d.rawCornerMass / ((K : ℝ) + 1)) * sideWeight x * sideWeight y := by
  exact (d.regularSeries_weightedCoefficient_bound hK x y).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (d.regularAmplitude_le_inverse_color hK)
          (sq_nonneg sideFiniteCoefficientConstant)) (sideWeight_nonneg x))
      (sideWeight_nonneg y))

theorem multiplierSeries_weightedCoefficient_raw_bound (hK : 0 < K) (x y : ℕ) :
    bivariateWeightedTerm (rho K) d.multiplierSeries (x, y) ≤
      sideFiniteCoefficientConstant ^ 2 * d.rawCornerMass * sideWeight x * sideWeight y := by
  exact (d.multiplierSeries_weightedCoefficient_bound hK x y).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (d.multiplierAmplitude_le_rawCornerMass hK)
          (sq_nonneg sideFiniteCoefficientConstant)) (sideWeight_nonneg x))
      (sideWeight_nonneg y))

end LiteralBlockEdgeData

/-- A direct edge uses the same original finite colour word on both sides. -/
structure LiteralDirectEdgeData (K : ℕ) where
  word : DirectWords K
  corner0 : LiteralRetainedCorner K
  corner1 : LiteralRetainedCorner K

namespace LiteralDirectEdgeData

variable {K : ℕ} (d : LiteralDirectEdgeData K)

def sideCorner (side : Bool) : LiteralRetainedCorner K :=
  if side then d.corner0 else d.corner1

def sideData (side : Bool) : DirectSideData K where
  word := d.word
  retainedColor := (d.sideCorner side).color
  retainedFirst := (d.sideCorner side).first
  retainedSecond := (d.sideCorner side).second

/-- Both formal variables retain the original word interior. -/
def series : BivariateSeries ℝ :=
  bivariateUMap (directSideSeries (d.sideData true)) *
    bivariateVMap (directSideSeries (d.sideData false))

def amplitude : ℝ :=
  directWordCriticalMass d.word * d.corner0.criticalMass * d.corner1.criticalMass

theorem critical_products :
    directSideCriticalMass (d.sideData true) *
      directSideCriticalMass (d.sideData false) = d.amplitude := by
  rw [directSideCriticalMass_eq_products, directSideCriticalMass_eq_products]
  unfold amplitude directWordCriticalMass
  rw [pieceFactor_eq_sidePieceFactors]
  simp only [sideData, sideCorner, LiteralRetainedCorner.criticalMass,
    Bool.false_eq_true, if_false, if_true]
  ring

theorem amplitude_nonneg (hK : 0 < K) : 0 ≤ d.amplitude := by
  rw [← d.critical_products]
  exact mul_nonneg (directSideCriticalMass_nonneg hK _)
    (directSideCriticalMass_nonneg hK _)

private theorem side_weightedTerm_nonneg (hK : 0 < K) (side : Bool) (m : ℕ) :
    0 ≤ scalarWeightedTerm (rho K) (directSideSeries (d.sideData side)) m := by
  rw [directSideSeries_eq_monomial]
  exact shiftedFuss_weightedTerm_nonneg hK _ _ _

theorem series_weightedTerm_nonneg (hK : 0 < K) (x y : ℕ) :
    0 ≤ bivariateWeightedTerm (rho K) d.series (x, y) := by
  unfold series
  rw [bivariateWeightedTerm_uMap_mul_vMap]
  exact mul_nonneg (d.side_weightedTerm_nonneg hK true x)
    (d.side_weightedTerm_nonneg hK false y)

theorem summable_weightedTerm_series (hK : 0 < K) :
    Summable (bivariateWeightedTerm (rho K) d.series) := by
  unfold series
  exact summable_bivariateWeightedTerm_uMap_mul_vMap _ _ _
    (summable_scalarWeightedTerm_directSideSeries hK (d.sideData true))
    (summable_scalarWeightedTerm_directSideSeries hK (d.sideData false))

theorem weightedMass_series (hK : 0 < K) :
    bivariateWeightedMass (rho K) d.series = d.amplitude := by
  unfold series
  rw [bivariateWeightedMass_uMap_mul_vMap _ _ _
    (summable_scalarWeightedTerm_directSideSeries hK (d.sideData true))
    (summable_scalarWeightedTerm_directSideSeries hK (d.sideData false))]
  simp only [scalarWeightedMass_directSideSeries hK]
  exact d.critical_products

theorem series_weightedCoefficient_bound (hK : 0 < K) (x y : ℕ) :
    bivariateWeightedTerm (rho K) d.series (x, y) ≤
      sideFiniteCoefficientConstant ^ 2 * d.amplitude * sideWeight x * sideWeight y := by
  have h0 := directSideSeries_weightedCoefficient_bound hK (d.sideData true) x
  have h1 := directSideSeries_weightedCoefficient_bound hK (d.sideData false) y
  rw [scalarWeightedMass_directSideSeries hK] at h0 h1
  unfold series
  rw [bivariateWeightedTerm_uMap_mul_vMap]
  calc
    _ ≤ (sideFiniteCoefficientConstant * directSideCriticalMass (d.sideData true) *
        sideWeight x) *
      (sideFiniteCoefficientConstant * directSideCriticalMass (d.sideData false) *
        sideWeight y) :=
      mul_le_mul h0 h1 (d.side_weightedTerm_nonneg hK false y)
        (mul_nonneg (mul_nonneg sideFiniteCoefficientConstant_pos.le
          (directSideCriticalMass_nonneg hK (d.sideData true))) (sideWeight_nonneg x))
    _ = sideFiniteCoefficientConstant ^ 2 *
        (directSideCriticalMass (d.sideData true) *
          directSideCriticalMass (d.sideData false)) * sideWeight x * sideWeight y := by ring
    _ = _ := by rw [d.critical_products]

end LiteralDirectEdgeData

end
end GinibreProducts.Decorations
