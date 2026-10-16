import GinibreProducts.Estimates.FaceEnvelope
import GinibreProducts.Estimates.GraphKernelBounds
import GinibreProducts.Estimates.GraphIntegralTopology

/-! Integrability of the actual singular graph integrand. -/

set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace GinibreProducts.Estimates
noncomputable section

variable {Face Edge : Type*} [Fintype Face] [DecidableEq Face]
  [Fintype Edge] [DecidableEq Edge]

omit [DecidableEq Face] [DecidableEq Edge] in

theorem integrable_graphIntegrand (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (x : Face → ℝ)
    (hx : ∀ f, 0 < x f) : Integrable (graphIntegrand d S x) := by
  apply ((integrable_sidePowerEnvelope d x hx).const_mul (∏ f, x f)).mono'
    (measurable_graphIntegrand d S x).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (graphIntegrand_nonneg d S x z)]
    exact graphIntegrand_le_sidePowerEnvelope d S x z)

omit [DecidableEq Face] [DecidableEq Edge] in

theorem graphIntegral_nonneg (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (x : Face → ℝ) :
    0 ≤ graphIntegral d S x :=
  integral_nonneg (fun z => graphIntegrand_nonneg d S x z)

end
end GinibreProducts.Estimates
