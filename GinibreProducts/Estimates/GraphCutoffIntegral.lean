import GinibreProducts.Estimates.GraphCutoffQuadrature
import GinibreProducts.Estimates.GraphCutoffBounds
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Exact integral-domain comparison and the genuine singular cutoff error. -/

set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace GinibreProducts.Estimates
noncomputable section

variable {Face Edge : Type*} [Fintype Face] [DecidableEq Face]
  [Fintype Edge] [DecidableEq Edge]

omit [DecidableEq Face] [DecidableEq Edge] in
/-- The explicit zero extension in the definition permits integration over
the whole free-coordinate space. -/
theorem graphIntegral_eq_integral (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (x : Face → ℝ) :
    graphIntegral d S x = ∫ z, graphIntegrand d S x z := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have hp : z ∉ positiveFaceFiber d x := by
    exact fun h => hz (positiveFaceFiber_subset_faceSimplex d x h)
  simp [graphIntegrand, hp]

omit [DecidableEq Face] [DecidableEq Edge] in

/-- The zero extension is exactly the usual integral of the raw kernel over
strictly positive side lengths. -/
theorem graphIntegral_eq_integral_raw_positiveFaceFiber (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (x : Face → ℝ) :
    graphIntegral d S x = ∫ z in positiveFaceFiber d x, rawGraphKernel d S x z := by
  classical
  rw [graphIntegral_eq_integral]
  have heq : graphIntegrand d S x =
      (positiveFaceFiber d x).indicator (rawGraphKernel d S x) := by
    funext z
    simp only [graphIntegrand, Set.indicator_apply]
  rw [heq, integral_indicator (measurableSet_positiveFaceFiber d x)]

omit [DecidableEq Face] [DecidableEq Edge] in

theorem graphCutoffBoxIntegral_eq_integral (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) {η M : ℝ}
    (hη : 0 < η) (hM : 0 ≤ M) (x : Face → ℝ) (hx : ∀ f, x f ≤ M) :
    graphCutoffBoxIntegral d S η (2 * M + 1) x =
      ∫ z, graphCutoffKernel d S η x z := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  by_contra h
  exact hz (support_gatedGraphKernel_subset_coordinateBox d S hη 0 x hM hx h)

omit [DecidableEq Face] [DecidableEq Edge] in

theorem continuous_graphCutoffKernel (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) {η : ℝ}
    (hη : 0 < η) (x : Face → ℝ) :
    Continuous (graphCutoffKernel d S η x) := by
  have hmap : Continuous (fun z : FreeSide d → ℝ => (x, z)) :=
    continuous_const.prodMk continuous_id
  exact (continuous_joint_graphCutoffKernel d S hη).comp hmap

omit [DecidableEq Face] [DecidableEq Edge] in

/-- The cutoff is a genuinely integrable compactly supported function on the
whole coordinate space. -/
theorem integrable_graphCutoffKernel (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) {η M : ℝ}
    (hη : 0 < η) (hM : 0 ≤ M) (x : Face → ℝ) (hx : ∀ f, x f ≤ M) :
    Integrable (graphCutoffKernel d S η x) := by
  apply (continuous_graphCutoffKernel d S hη x).integrable_of_hasCompactSupport
  exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal
      (support_gatedGraphKernel_subset_coordinateBox d S hη 0 x hM hx)
      isClosed_Icc)

/-- The majorant whose integral is small in the thin-side region. -/
def graphBoundaryEnvelope (d : Face → ℕ) (x : Face → ℝ)
    (η : ℝ) (z : FreeSide d → ℝ) : ℝ := by
  classical
  exact if ∃ σ : FaceSide d, sideLength d x z σ ≤ 2 * η
    then (∏ f, x f) * sidePowerEnvelope d x z else 0

omit [DecidableEq Face] [DecidableEq Edge] in

/-- Integration of the pointwise cutoff comparison.  Integrability of the
singular kernel and its boundary majorant are supplied by the separate
simplex-chart integrability theorem. -/
theorem abs_graphIntegral_sub_graphCutoffBoxIntegral_le_boundaryEnvelope
    (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    {η M : ℝ} (hη : 0 < η) (hM : 0 ≤ M) (x : Face → ℝ)
    (hx : ∀ f, x f ≤ M)
    (hI : Integrable (graphIntegrand d S x))
    (hB : Integrable (graphBoundaryEnvelope d x η)) :
    |graphIntegral d S x - graphCutoffBoxIntegral d S η (2 * M + 1) x| ≤
      ∫ z, graphBoundaryEnvelope d x η z := by
  have hC := integrable_graphCutoffKernel d S hη hM x hx
  rw [graphIntegral_eq_integral,
    graphCutoffBoxIntegral_eq_integral d S hη hM x hx,
    ← integral_sub hI hC]
  rw [abs_of_nonneg (integral_nonneg (fun z =>
    sub_nonneg.mpr (graphCutoffKernel_le_graphIntegrand d S hη x z)))]
  apply integral_mono (hI.sub hC) hB
  intro z
  exact graphIntegrand_sub_graphCutoffKernel_le_boundaryEnvelope d S hη x z

end
end GinibreProducts.Estimates
