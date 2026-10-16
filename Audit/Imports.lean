import GinibreProducts
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Analysis.BoxIntegral.Basic
import Mathlib.Combinatorics.Graph.Basic

/-! A compiled audit of exact declarations in the pinned mathlib snapshot.
Availability of an import does not supply the paper-specific estimates. -/

#check ProbabilityTheory.gaussianReal
#check ProbabilityTheory.memLp_id_gaussianReal'
#check MeasureTheory.measurePreserving_eval
#check ProbabilityTheory.iIndepFun_pi
#check Finpartition
#check PowerSeries.catalanSeries_sq_mul_X_add_one
#check PowerSeries.log
#check Stirling.factorial_isEquivalent_stirling
#check Stirling.le_factorial_stirling
#check GinibreProducts.Probability.integral_finiteGaussianLinearForms_wick
#check GinibreProducts.integrable_mixedTraceIntegrand

