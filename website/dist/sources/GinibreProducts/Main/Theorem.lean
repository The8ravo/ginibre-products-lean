import GinibreProducts.Main.TargetEquivalence
import GinibreProducts.Main.ActualPositiveCounts
import GinibreProducts.Exceptional.ActualCycleCounts

/-!
# The full uniform Gaussian comparison and its finite-supremum form

The original cycle and positive-defect counts are supplied by actual finite
reconstruction theorems. The analytic reduction includes the tree sector,
the complete defect tail, mixed cumulant inversion and the moving window.
The declarations below have no reconstruction or analytic premises.
-/

set_option autoImplicit false

namespace GinibreProducts

theorem mainTheorem : MainTheoremStatement :=
  ExactCountReduction.mainTheoremStatement_of_exact_counts
    ActualCycleCounts.oneFaceCycleCount ActualCycleCounts.twoFaceCycleCount
    ActualPositiveCounts.positiveDefectCounts

theorem mainSupremum : MainSupremumStatement :=
  mainTheoremStatement_iff_mainSupremumStatement.mp mainTheorem

end GinibreProducts
