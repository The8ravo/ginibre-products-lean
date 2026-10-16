import GinibreProducts.Estimates.GraphCutoffQuadrature
import GinibreProducts.Estimates.CutoffLatticeBridge

/-!
# The actual cutoff side sum has a uniform real-scale limit

The finite sum here is over the genuine admissible integer face counts.  Its
identity with the fixed-box lattice quadrature and the proved compact-parameter
Riemann theorem give a threshold independent of all perimeters in the window.
-/

set_option autoImplicit false
open scoped BigOperators Topology
open MeasureTheory Filter

namespace GinibreProducts.Estimates
noncomputable section

variable {Face Edge : Type*} [Fintype Face] [DecidableEq Face]
  [Fintype Edge] [DecidableEq Edge]

omit [DecidableEq Edge] in

/-- The cutoff side sum converges uniformly over all integer perimeters whose
rescalings lie in the fixed compact window.  The mesh scale is an arbitrary
real number and the edge regularizer is its actual nonnegative reciprocal. -/
theorem normalizedCutoffGraphSideSum_uniform_limit
    (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    {η : ℝ} (hη : 0 < η) (ε M : ℝ) (hM : 0 ≤ M) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ a : ℝ in atTop, ∀ n : Face → ℕ,
      (∀ f, ε ≤ (n f : ℝ) / a ∧ (n f : ℝ) / a ≤ M) →
      |normalizedCutoffGraphSideSum d S η (naturalMeshNNRegularizer a) a n -
        graphCutoffBoxIntegral d S η (2 * M + 1) (fun f => (n f : ℝ) / a)| < δ := by
  have hUniform := tendstoUniformly_physicalGraphCutoffQuadrature_normalized
    d S hη ε M (2 * M + 1) atTop (fun a : ℝ => a) tendsto_id
  intro δ hδ
  have hQuadrature := Metric.tendstoUniformly_iff.mp hUniform δ hδ
  filter_upwards [hQuadrature, eventually_ge_atTop (2 : ℝ)] with a hqa ha
  intro n hn
  let x : PerimeterWindow Face ε M :=
    ⟨fun f => (n f : ℝ) / a, ⟨fun f => (hn f).1, fun f => (hn f).2⟩⟩
  have hExact : normalizedCutoffGraphSideSum d S η (naturalMeshNNRegularizer a) a n =
      naturalMeshRatio a ^ Fintype.card (FreeSide d) *
        physicalGraphCutoffQuadrature d S η ε M (2 * M + 1) a x := by
    calc
      _ = naturalMeshRatio a ^ Fintype.card (FreeSide d) *
          integerLatticeQuadrature
            (Set.Icc (0 : FreeSide d → ℝ) (fun _ => 2 * M + 1))
            (fun (_ : Unit) z => gatedGraphKernel d S η (naturalMeshNNRegularizer a)
              (fun f => (n f : ℝ) / a) (fun q => naturalMeshRatio a * z q))
            (naturalMeshIndex a) () :=
        normalizedCutoffGraphSideSum_eq_integerLatticeQuadrature
          d n S hη ha hM (fun f => (hn f).2) (naturalMeshNNRegularizer a)
      _ = _ := rfl
  rw [hExact]
  simpa only [Real.dist_eq, abs_sub_comm] using hqa x

omit [DecidableEq Edge] in

/-- The same actual finite-sum limit along any diverging real scale. -/
theorem normalizedCutoffGraphSideSum_uniform_limit_comp
    (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    {η : ℝ} (hη : 0 < η) (ε M : ℝ) (hM : 0 ≤ M)
    {J : Type*} {l : Filter J} {a : J → ℝ} (ha : Tendsto a l atTop) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j in l, ∀ n : Face → ℕ,
      (∀ f, ε ≤ (n f : ℝ) / a j ∧ (n f : ℝ) / a j ≤ M) →
      |normalizedCutoffGraphSideSum d S η (naturalMeshNNRegularizer (a j)) (a j) n -
        graphCutoffBoxIntegral d S η (2 * M + 1) (fun f => (n f : ℝ) / a j)| < δ := by
  intro δ hδ
  exact ha.eventually (normalizedCutoffGraphSideSum_uniform_limit d S hη ε M hM δ hδ)

end
end GinibreProducts.Estimates
