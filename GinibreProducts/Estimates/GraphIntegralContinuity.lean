import GinibreProducts.Estimates.GraphIntegralBoundary
import GinibreProducts.Estimates.BoundaryRescaling
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.Normed.Group.Bounded

/-! Continuity of the actual singular graph integral follows from uniform
cutoff approximation on compact positive perimeter windows. -/

set_option autoImplicit false
open scoped BigOperators Topology
open MeasureTheory Filter

namespace GinibreProducts.Estimates
noncomputable section

variable {Face Edge : Type*} [Fintype Face] [DecidableEq Face]
  [Fintype Edge] [DecidableEq Edge]

omit [DecidableEq Edge] in

theorem continuousOn_graphIntegral_window (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (ε M : ℝ)
    (hε : 0 < ε) (hεM : ε ≤ M) :
    ContinuousOn (graphIntegral d S)
      (Set.Icc (fun _ : Face => ε) (fun _ => M)) := by
  obtain ⟨C, δ₀, hC, hδ₀, hbound⟩ :=
    exists_uniform_graphIntegral_cutoff_bound d S ε M hε hεM
  apply continuousOn_of_uniform_approx_of_continuousOn
  intro u hu
  obtain ⟨δ, hδ, hδu⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨η, hη, hηδ₀, hsmall⟩ :=
    exists_boundary_quarter_parameter (C := C) (ε := 8 * δ₀) (by positivity) hδ
  refine ⟨graphCutoffBoxIntegral d S η (2 * M + 1),
    (continuous_graphCutoffBoxIntegral d S hη _).continuousOn, ?_⟩
  intro x hx
  apply hδu
  have hx' : ∀ f, ε ≤ x f ∧ x f ≤ M := fun f => ⟨hx.1 f, hx.2 f⟩
  rw [Real.dist_eq]
  exact (hbound x hx' η hη (by linarith)).trans_lt hsmall

omit [DecidableEq Edge] in

/-- Continuity at every strictly positive perimeter vector.  The finite box
chosen around a point has strictly positive lower endpoint, including when
the face type is empty. -/
theorem continuousAt_graphIntegral (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (x : Face → ℝ)
    (hx : ∀ f, 0 < x f) : ContinuousAt (graphIntegral d S) x := by
  classical
  let s : Finset ℝ := insert 1 (Finset.univ.image x)
  have hs : s.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let m : ℝ := s.min' hs
  have hm : 0 < m := by
    apply (Finset.lt_min'_iff s hs).mpr
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · norm_num
    · obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hy
      exact hx f
  have hmle (f : Face) : m ≤ x f :=
    Finset.min'_le s (x f) (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨f, Finset.mem_univ f, rfl⟩))
  have hmone : m ≤ 1 := Finset.min'_le s 1 (Finset.mem_insert_self _ _)
  let ε : ℝ := m / 2
  let M : ℝ := 1 + ∑ f, x f
  have hε : 0 < ε := half_pos hm
  have hεlt (f : Face) : ε < x f := by
    dsimp [ε]
    linarith [hmle f]
  have hsum : 0 ≤ ∑ f, x f := Finset.sum_nonneg (fun f _ => (hx f).le)
  have hMgt (f : Face) : x f < M := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := x)
      (fun f _ => (hx f).le) (Finset.mem_univ f)
    dsimp [M]
    linarith
  have hεM : ε ≤ M := by
    dsimp [ε, M]
    linarith
  exact (continuousOn_graphIntegral_window d S ε M hε hεM).continuousAt
    (pi_Icc_mem_nhds hεlt hMgt)

omit [DecidableEq Edge] in

theorem continuousOn_graphIntegral (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) :
    ContinuousOn (graphIntegral d S) {x : Face → ℝ | ∀ f, 0 < x f} := by
  intro x hx
  exact (continuousAt_graphIntegral d S x hx).continuousWithinAt

omit [DecidableEq Edge] in

theorem exists_uniform_graphIntegral_bound (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (ε M : ℝ)
    (hε : 0 < ε) (hεM : ε ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Face → ℝ,
      (∀ f, ε ≤ x f ∧ x f ≤ M) → |graphIntegral d S x| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc :
    IsCompact (Set.Icc (fun _ : Face => ε) (fun _ => M))).exists_bound_of_continuousOn
      (continuousOn_graphIntegral_window d S ε M hε hεM)
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro x hx
  have hnorm : |graphIntegral d S x| ≤ B := by
    simpa only [Real.norm_eq_abs] using hB x
      ⟨fun f => (hx f).1, fun f => (hx f).2⟩
  exact hnorm.trans (le_max_right _ _)

end
end GinibreProducts.Estimates
