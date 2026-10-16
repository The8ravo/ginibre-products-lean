import GinibreProducts.Series.ContourCutGlue
import GinibreProducts.Series.ContourGlueCut
import GinibreProducts.Series.ContourForests
import GinibreProducts.Series.FussCoefficients

/-!
# Counting actual periodic noncrossing contours

The finite objects retain every side occurrence and its literal matching.
The root equivalence below is the computed interval cut and its proved inverse
glue.  Its cardinal identity gives the tree equation before the Fuss--Catalan
series is identified by uniqueness.
-/

noncomputable section

namespace GinibreProducts.Series.TreeContour

open PowerSeries

variable (K : ℕ) [NeZero K]

/-- Cut the first ascending spine and retain the ordered, phased children. -/
def contourRootEquiv (n : ℕ) :
    GinibreContour K 0 (n + 1) ≃ RawContourForest K n where
  toFun := rootContourCut K n
  invFun := rootContourGlue K n
  left_inv := rootContourGlue_rootContourCut K n
  right_inv := rootContourCut_rootContourGlue K n

/-- The actual root cut gives the convolution recurrence for actual counts. -/
theorem contourCount_succ (n : ℕ) :
    contourCount K 0 (n + 1) = coeff n (contourSeries K ^ (K + 1)) := by
  calc
    contourCount K 0 (n + 1) = Fintype.card (RawContourForest K n) :=
      Fintype.card_congr (contourRootEquiv K n)
    _ = _ := by
      change Fintype.card
        (VectorContourForest K (K + 1) n (rootGapPhase K)) = _
      exact card_vectorContourForest K (K + 1) n (rootGapPhase K)

/-- The equation is proved from finite contours, including the empty contour. -/
theorem contourSeries_equation :
    contourSeries K = 1 + X * contourSeries K ^ (K + 1) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp
  | succ n =>
    simp only [coeff_contourSeries, map_add, coeff_one,
      Nat.succ_ne_zero, if_false, zero_add, coeff_succ_X_mul]
    exact contourCount_succ K n

/-- No counting formula or contour decomposition is an assumption. -/
theorem contourSeries_eq_fussCatalanSeries :
    contourSeries K = fussCatalanSeries K :=
  fussCatalanSeries_equation_unique K (contourSeries_equation K)
    (fussCatalanSeries_equation K)

theorem contourCount_eq_fussCatalanCoefficient (phase : ZMod (2 * K)) (n : ℕ) :
    contourCount K phase n = fussCatalanCoefficient K n := by
  rw [contourCount_phase_independent K phase 0 n]
  simpa only [coeff_contourSeries, coeff_fussCatalanSeries] using
    congrArg (coeff n) (contourSeries_eq_fussCatalanSeries K)

/-- The binomial count follows only after the literal root-cut equivalence. -/
theorem contourCount_closed (phase : ZMod (2 * K)) (n : ℕ) :
    contourCount K phase n = Nat.choose ((K + 1) * n) n / (K * n + 1) := by
  rw [contourCount_eq_fussCatalanCoefficient, fussCatalanCoefficient_closed]

/-- Ordered arity trees and actual colored contours have the same count. -/
theorem contourCount_eq_orderedTreeCount (phase : ZMod (2 * K)) (n : ℕ) :
    contourCount K phase n = Trees.orderedTreeCount K n := by
  rw [contourCount_eq_fussCatalanCoefficient,
    Trees.orderedTreeCount_eq_fussCatalanCoefficient]

/-- Each exposed occurrence independently receives an actual colored contour. -/
theorem card_contourForest_eq_fussCatalanCoeff
    (d n : ℕ) (phase : Fin d → ZMod (2 * K)) :
    Fintype.card (ContourForest K d n phase) =
      coeff n (fussCatalanSeries K ^ d) := by
  rw [card_contourForest, contourSeries_eq_fussCatalanSeries]

end GinibreProducts.Series.TreeContour
