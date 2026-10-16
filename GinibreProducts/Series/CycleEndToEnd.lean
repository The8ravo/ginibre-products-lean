import GinibreProducts.Series.CycleOneFaceBridge
import GinibreProducts.Series.CycleMixedCoefficient
import GinibreProducts.Series.MatrixTraceLog
import Mathlib.Tactic.NormNum

/-!
# The algebraic exceptional-cycle formulas for the actual block chain

The finite cyclic trace sums are applied to `D_K B_K`, with the same block
matrix and turning matrix used in the formal chain construction.  The
one-face series has equal face variables; the two-face series keeps its
variables independent.  These theorems concern the algebraic cycle weights.
The identification with Wick pairings requires a separate combinatorial theorem.
-/

set_option autoImplicit false

namespace GinibreProducts

noncomputable section

open PowerSeries

/-- The turn followed by one block in the manuscript's chain construction. -/
def cycleBlockOperator {R : Type*} [CommRing R] (K : ℕ)
    (f g u v : PowerSeries R) : Matrix (Fin K) (Fin K) (PowerSeries R) :=
  chainTurningMatrix K (f * g) * chainBlockMatrix K (u * v) (f * g)

/-- Each block carries one factor of the outer variable.  This is the exact
hypothesis needed for the finite formal trace-log/determinant identity. -/
theorem cycleBlockOperator_outerConstant_zero {R : Type*} [CommRing R]
    (K : ℕ) (f g u v : PowerSeries R)
    (hu : PowerSeries.constantCoeff u = 0) :
    ∀ a b : Fin K,
      PowerSeries.constantCoeff (cycleBlockOperator K f g u v a b) = 0 := by
  have hB : ∀ a b : Fin K,
      PowerSeries.constantCoeff
        (chainBlockMatrix K (u * v) (f * g) a b) = 0 := by
    intro a b
    simp [chainBlockMatrix, chainBlockEntry, map_mul, hu]
  intro a b
  unfold cycleBlockOperator
  rw [Matrix.mul_apply, map_sum]
  apply Finset.sum_eq_zero
  intro c hc
  rw [map_mul, hB]
  simp

/-- The actual `D_K B_K` operator with both face variables specialized to
the same formal variable. -/
def cycleDiagonalOperator (K : ℕ) :
    Matrix (Fin K) (Fin K) (PowerSeries ℚ) :=
  cycleBlockOperator K (cycleTreeSeries K) (cycleTreeSeries K)
    PowerSeries.X PowerSeries.X

theorem cycleDiagonalOperator_outerConstant_zero (K : ℕ) :
    ∀ a b : Fin K,
      PowerSeries.constantCoeff (cycleDiagonalOperator K a b) = 0 := by
  exact cycleBlockOperator_outerConstant_zero K
    (cycleTreeSeries K) (cycleTreeSeries K)
    PowerSeries.X PowerSeries.X (by simp)

/-- The marked one-face cyclic trace sum equals its exact binomial formula.
No pairing-to-cycle correspondence is assumed by this algebraic result. -/
theorem oneFaceCycleFromTrace_cycleDiagonalOperator (K n : ℕ)
    (hn : 0 < n) :
    oneFaceCycleFromTrace (cycleDiagonalOperator K) n =
      oneFaceCycleCoefficient K n := by
  calc
    oneFaceCycleFromTrace (cycleDiagonalOperator K) n =
        (n : ℚ) / 2 * PowerSeries.coeff n
          (-PowerSeries.logOf (Matrix.det (1 - cycleDiagonalOperator K))) :=
      oneFaceCycleFromTrace_eq_neg_logOf_det_one_sub
        (cycleDiagonalOperator K) (cycleDiagonalOperator_outerConstant_zero K) n
    _ = oneFaceCycleCoefficient K n := by
      simpa only [cycleDiagonalOperator, cycleBlockOperator] using
        (oneFaceCycleCoefficient_eq_diagonalLog K n hn)

/-- The actual `D_K B_K` operator over independent face variables.  The outer
variable is `u`; the coefficient ring is the power-series ring in `v`. -/
def cycleBivariateOperator (K : ℕ) :
    Matrix (Fin K) (Fin K) (BivariateSeries ℚ) :=
  cycleBlockOperator K (bivariateFussLeft K) (bivariateFussRight K)
    bivariateU bivariateV

theorem cycleBivariateOperator_outerConstant_zero (K : ℕ) :
    ∀ a b : Fin K,
      PowerSeries.constantCoeff (cycleBivariateOperator K a b) = 0 := by
  exact cycleBlockOperator_outerConstant_zero K
    (bivariateFussLeft K) (bivariateFussRight K)
    bivariateU bivariateV (by simp)

private theorem cycleBivariateU_ne_zero :
    (bivariateU (R := ℚ)) ≠ 0 := by
  intro h
  have hh := congrArg (PowerSeries.coeff 1) h
  norm_num [bivariateU] at hh

private theorem cycleBivariateV_ne_zero :
    (bivariateV (R := ℚ)) ≠ 0 := by
  intro h
  have hh := congrArg (PowerSeries.coeff 0) h
  have hx : (PowerSeries.X : PowerSeries ℚ) ≠ 0 := by
    intro hz
    have he := congrArg (PowerSeries.coeff 1) hz
    norm_num at he
  have hX : (PowerSeries.X : PowerSeries ℚ) = 0 := by
    simpa [bivariateV, bivariateVMap] using hh
  exact hx hX

private theorem cycleBivariateFussProduct_ne_zero (K : ℕ) :
    bivariateFussLeft (R := ℚ) K * bivariateFussRight K ≠ 0 := by
  have hf : bivariateFussLeft (R := ℚ) K ≠ 0 := by
    intro h
    have hh := congrArg PowerSeries.constantCoeff h
    simp at hh
  have hg : bivariateFussRight (R := ℚ) K ≠ 0 := by
    intro h
    have hh := congrArg (bivariateCoeff 0 0) h
    simp [bivariateCoeff, bivariateFussRight, bivariateVMap] at hh
  exact mul_ne_zero hf hg

/-- The determinant of the actual two-variable turn-block product is the
chain continuant whose mixed logarithm has been evaluated coefficientwise. -/
theorem cycleBivariateOperator_det (K : ℕ) :
    Matrix.det (1 - cycleBivariateOperator K) =
      cycleBivariateDeterminant K := by
  let f : BivariateSeries ℚ := bivariateFussLeft K
  let g : BivariateSeries ℚ := bivariateFussRight K
  let u : BivariateSeries ℚ := bivariateU
  let v : BivariateSeries ℚ := bivariateV
  have hq : (u * v) * (f * g) ^ (K + 1) = f * g - (f + g) + 1 :=
    chainBlock_scalar_of_tree_equations K f g u v
      (bivariateFussLeft_tree K) (bivariateFussRight_tree K)
  have huv : u * v ≠ 0 :=
    mul_ne_zero cycleBivariateU_ne_zero cycleBivariateV_ne_zero
  have hfg : f * g ≠ 0 := cycleBivariateFussProduct_ne_zero K
  change Matrix.det
      (1 - chainTurningMatrix K (f * g) *
        chainBlockMatrix K (u * v) (f * g)) =
      chainContinuant K f g
  exact chainResolvent_det K f g (u * v) hq huv hfg

/-- The marked two-face cyclic trace sum equals the exact finite binomial
formula with the prescribed mark factor `2nm`.  Its interpretation as the
count of two distinct relative face orientations requires a separate bijection
with literal Wick matchings. -/
theorem twoFaceCycleFromTrace_cycleBivariateOperator (K n m : ℕ)
    (hn : 0 < n) (hm : 0 < m) :
    twoFaceCycleFromTrace (cycleBivariateOperator K) n m =
      twoFaceCycleCoefficient K n m := by
  calc
    twoFaceCycleFromTrace (cycleBivariateOperator K) n m =
        2 * (n : ℚ) * (m : ℚ) *
          bivariateCoeff n m
            (-PowerSeries.logOf
              (Matrix.det (1 - cycleBivariateOperator K))) :=
      twoFaceCycleFromTrace_eq_neg_logOf_det_one_sub
        (cycleBivariateOperator K)
        (cycleBivariateOperator_outerConstant_zero K) n m
    _ = twoFaceCycleCoefficient K n m := by
      rw [cycleBivariateOperator_det]
      exact (twoFaceCycleCoefficient_eq_determinant_log K n m hn hm).symm

end

end GinibreProducts
