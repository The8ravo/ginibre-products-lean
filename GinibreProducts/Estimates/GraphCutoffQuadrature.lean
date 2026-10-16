import GinibreProducts.Estimates.GraphCutoff
import GinibreProducts.Estimates.NaturalMesh
import GinibreProducts.Estimates.UniformScalar
import Mathlib.Analysis.Convex.Measure

/-!
# Uniform quadrature for the actual cutoff graph kernel

The sampling box is fixed.  Perimeters vary over a compact window; dilation
and regularization are the true natural-mesh parameters.  The factor converting
the integer mesh normalization to the physical normalization remains explicit.
-/

set_option autoImplicit false
open scoped BigOperators Pointwise Topology NNReal
open MeasureTheory Filter

namespace GinibreProducts.Estimates
noncomputable section

variable {Face Edge : Type*} [Fintype Face] [DecidableEq Face]
  [Fintype Edge] [DecidableEq Edge]

/-- A compact window of all face perimeters. -/
abbrev PerimeterWindow (Face : Type*) [Fintype Face] (ε M : ℝ) :=
  ↥(Set.Icc (fun _ : Face => ε) (fun _ => M))

/-- The fixed sampling box in the independent side coordinates. -/
def graphCoordinateBox (d : Face → ℕ) (L : ℝ) : Set (FreeSide d → ℝ) :=
  Set.Icc (fun _ => 0) (fun _ => L)
omit [Fintype Face] [DecidableEq Face] in

theorem isCompact_graphCoordinateBox (d : Face → ℕ) (L : ℝ) :
    IsCompact (graphCoordinateBox d L) := isCompact_Icc
omit [DecidableEq Face] in

theorem volume_frontier_graphCoordinateBox (d : Face → ℕ) (L : ℝ) :
    volume (frontier (graphCoordinateBox d L)) = 0 :=
  (convex_Icc (𝕜 := ℝ) (fun _ : FreeSide d => 0) (fun _ => L)).addHaar_frontier volume

/-- The cutoff integral over the fixed box; no perimeter-dependent domain is
hidden in this definition. -/
def graphCutoffBoxIntegral (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    (η L : ℝ) (x : Face → ℝ) : ℝ :=
  ∫ z in graphCoordinateBox d L, graphCutoffKernel d S η x z

omit [DecidableEq Face] [DecidableEq Edge] in

theorem continuous_graphCutoffBoxIntegral (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) {η : ℝ} (hη : 0 < η) (L : ℝ) :
    Continuous (graphCutoffBoxIntegral d S η L) :=
  continuous_parametric_integral_of_continuous
    (continuous_joint_graphCutoffKernel d S hη) (isCompact_graphCoordinateBox d L)

def meshParameterRegularizer (c : NaturalMeshParameters) : ℝ≥0 :=
  NNReal.mk (c.2 : ℝ) c.2.property.1

theorem continuous_meshParameterRegularizer : Continuous meshParameterRegularizer :=
  (continuous_subtype_val.comp continuous_snd).subtype_mk (fun c => c.2.property.1)

/-- The graph kernel on compact natural-mesh parameters. -/
def meshGatedGraphKernel (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    (η ε M : ℝ) (q : PerimeterWindow Face ε M × NaturalMeshParameters)
    (z : FreeSide d → ℝ) : ℝ :=
  gatedGraphKernel d S η (meshParameterRegularizer q.2) q.1
    ((q.2.1 : ℝ) • z)

omit [DecidableEq Face] [DecidableEq Edge] in

theorem continuous_joint_meshGatedGraphKernel (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) {η : ℝ} (hη : 0 < η) (ε M : ℝ) :
    Continuous (Function.uncurry (meshGatedGraphKernel d S η ε M)) := by
  have hmap : Continuous
      (fun p : (PerimeterWindow Face ε M × NaturalMeshParameters) × (FreeSide d → ℝ) =>
        (meshParameterRegularizer p.1.2,
          ((p.1.1 : Face → ℝ), (p.1.2.1 : ℝ) • p.2))) :=
    (continuous_meshParameterRegularizer.comp
      (continuous_snd.comp continuous_fst)).prodMk
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_subtype_val.comp
          (continuous_fst.comp (continuous_snd.comp continuous_fst))).smul continuous_snd))
  refine ((continuous_joint_gatedGraphKernel d S hη).comp hmap).congr ?_
  rintro ⟨q, z⟩
  rfl
omit [DecidableEq Face] [DecidableEq Edge] in

theorem meshGatedGraphKernel_limit (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (η ε M : ℝ)
    (x : PerimeterWindow Face ε M) (z : FreeSide d → ℝ) :
    meshGatedGraphKernel d S η ε M (x, naturalMeshLimitParameters) z =
      graphCutoffKernel d S η x z := by
  simp [meshGatedGraphKernel, meshParameterRegularizer,
    naturalMeshLimitParameters, graphCutoffKernel]

omit [DecidableEq Face] [DecidableEq Edge] in

/-- The actual fixed-box kernel quadrature converges uniformly on the perimeter
window as the real scale tends to infinity. -/
theorem tendstoUniformly_meshGatedGraphKernel_quadrature
    (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    {η : ℝ} (hη : 0 < η) (ε M L : ℝ)
    {J : Type*} (l : Filter J) (a : J → ℝ) (ha : Tendsto a l atTop) :
    TendstoUniformly
      (fun j (x : PerimeterWindow Face ε M) =>
        integerLatticeQuadrature (graphCoordinateBox d L)
          (meshGatedGraphKernel d S η ε M) (naturalMeshIndex (a j))
          (x, naturalMeshParameters (a j)))
      (fun x => graphCutoffBoxIntegral d S η L x) l := by
  have h := tendstoUniformly_naturalMeshQuadrature
    (isCompact_graphCoordinateBox d L) (volume_frontier_graphCoordinateBox d L)
    (meshGatedGraphKernel d S η ε M)
    (continuous_joint_meshGatedGraphKernel d S hη ε M) l a ha
  simpa only [graphCutoffBoxIntegral, meshGatedGraphKernel_limit] using h

/-- Total nonnegative reciprocal scale.  For positive scales it is the literal
reciprocal, so this definition only specifies the irrelevant small-scale values. -/
def naturalMeshNNRegularizer (a : ℝ) : ℝ≥0 :=
  NNReal.mk (max 0 (naturalMeshRegularizer a)) (le_max_left _ _)

theorem naturalMeshNNRegularizer_coe {a : ℝ} (ha : 0 ≤ a) :
    (naturalMeshNNRegularizer a : ℝ) = naturalMeshRegularizer a :=
  max_eq_right (naturalMeshRegularizer_nonneg ha)

theorem meshParameterRegularizer_naturalMeshParameters {a : ℝ} (ha : 2 ≤ a) :
    meshParameterRegularizer (naturalMeshParameters a) = naturalMeshNNRegularizer a := by
  apply NNReal.eq
  change ((naturalMeshParameters a).2 : ℝ) = max 0 (naturalMeshRegularizer a)
  rw [(naturalMeshParameters_eq ha).2,
    max_eq_right (naturalMeshRegularizer_nonneg (by linarith))]

/-- The literal physical kernel at a real scale, sampled on the integer mesh. -/
def physicalGraphCutoffQuadrature (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (η ε M L a : ℝ)
    (x : PerimeterWindow Face ε M) : ℝ :=
  integerLatticeQuadrature (graphCoordinateBox d L)
    (fun (x : PerimeterWindow Face ε M) z => gatedGraphKernel d S η
      (naturalMeshNNRegularizer a) x (naturalMeshRatio a • z))
    (naturalMeshIndex a) x

omit [DecidableEq Face] [DecidableEq Edge] in

theorem tendstoUniformly_physicalGraphCutoffQuadrature
    (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    {η : ℝ} (hη : 0 < η) (ε M L : ℝ)
    {J : Type*} (l : Filter J) (a : J → ℝ) (ha : Tendsto a l atTop) :
    TendstoUniformly
      (fun j => physicalGraphCutoffQuadrature d S η ε M L (a j))
      (fun x => graphCutoffBoxIntegral d S η L x) l := by
  have h := tendstoUniformly_meshGatedGraphKernel_quadrature d S hη ε M L l a ha
  have hEq : (fun j (x : PerimeterWindow Face ε M) =>
      integerLatticeQuadrature (graphCoordinateBox d L)
        (meshGatedGraphKernel d S η ε M) (naturalMeshIndex (a j))
        (x, naturalMeshParameters (a j))) =ᶠ[l]
      (fun j => physicalGraphCutoffQuadrature d S η ε M L (a j)) := by
    filter_upwards [ha.eventually (eventually_ge_atTop (2 : ℝ))] with j hj
    funext x
    dsimp [integerLatticeQuadrature, physicalGraphCutoffQuadrature,
      meshGatedGraphKernel]
    rw [meshParameterRegularizer_naturalMeshParameters hj,
      (naturalMeshParameters_eq hj).1]
  exact (tendstoUniformly_congr hEq).mp h

omit [DecidableEq Face] [DecidableEq Edge] in

/-- The change of mesh normalization is the explicit factor `r^D`. -/
theorem tendstoUniformly_physicalGraphCutoffQuadrature_normalized
    (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    {η : ℝ} (hη : 0 < η) (ε M L : ℝ)
    {J : Type*} (l : Filter J) (a : J → ℝ) (ha : Tendsto a l atTop) :
    TendstoUniformly
      (fun j (x : PerimeterWindow Face ε M) =>
        naturalMeshRatio (a j) ^ Fintype.card (FreeSide d) *
          physicalGraphCutoffQuadrature d S η ε M L (a j) x)
      (fun x => graphCutoffBoxIntegral d S η L x) l := by
  have hB : Continuous (fun x : PerimeterWindow Face ε M =>
      graphCutoffBoxIntegral d S η L x) :=
    (continuous_graphCutoffBoxIntegral d S hη L).comp continuous_subtype_val
  have hr : Tendsto (fun j => naturalMeshRatio (a j) ^ Fintype.card (FreeSide d)) l
      (𝓝 (1 : ℝ)) := by
    simpa only [one_pow] using
      ((tendsto_naturalMeshRatio_comp ha).pow (Fintype.card (FreeSide d)))
  exact tendstoUniformly_scalar_mul_one hB
    (tendstoUniformly_physicalGraphCutoffQuadrature d S hη ε M L l a ha) hr

end
end GinibreProducts.Estimates
