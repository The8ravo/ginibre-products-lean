import GinibreProducts.Estimates.UniformQuadrature
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Lattice quadrature at the integer part of a diverging real scale. -/

set_option autoImplicit false
open scoped Topology
open MeasureTheory Filter

namespace GinibreProducts.Estimates
noncomputable section

def naturalMeshIndex (a : ℝ) : ℕ := Nat.floor a

def naturalMeshRatio (a : ℝ) : ℝ := (naturalMeshIndex a : ℝ) / a

def naturalMeshRegularizer (a : ℝ) : ℝ := a⁻¹

theorem naturalMeshIndex_pos {a : ℝ} (ha : 2 ≤ a) :
    0 < naturalMeshIndex a :=
  Nat.floor_pos.mpr (by linarith)

theorem naturalMeshIndex_lower {a : ℝ} (ha : 2 ≤ a) :
    a / 2 ≤ (naturalMeshIndex a : ℝ) := by
  have hfloor : a < (naturalMeshIndex a : ℝ) + 1 := Nat.lt_floor_add_one a
  linarith

theorem tendsto_naturalMeshRatio_atTop :
    Tendsto naturalMeshRatio atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop

theorem naturalMesh_coordinate {a : ℝ} (ha : 2 ≤ a) (m : ℝ) :
    m / a = naturalMeshRatio a * (m / (naturalMeshIndex a : ℝ)) := by
  have hb : (naturalMeshIndex a : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (naturalMeshIndex_pos ha))
  have ha₀ : a ≠ 0 := by linarith
  unfold naturalMeshRatio
  field_simp [hb, ha₀]

/-- The dilation and regularizer eventually lie in a compact neighborhood of
their limit. Apply uniform quadrature and uniform continuity on that set. -/
theorem tendstoUniformly_naturalMeshQuadrature_physical
    {P J ι : Type*} [MetricSpace P] [CompactSpace P] [Fintype ι]
    {s : Set (ι → ℝ)} (hs : IsCompact s)
    (hsFrontier : volume (frontier s) = 0)
    (F : (P × (ℝ × ℝ)) → (ι → ℝ) → ℝ)
    (hF : Continuous (Function.uncurry F))
    (l : Filter J) (a : J → ℝ) (ha : Tendsto a l atTop) :
    TendstoUniformly
      (fun j p => integerLatticeQuadrature s F (naturalMeshIndex (a j))
        (p, (naturalMeshRatio (a j), naturalMeshRegularizer (a j))))
      (fun p => ∫ z in s, F (p, (1, 0)) z) l := by
  let c₀ : ℝ × ℝ := (1, 0)
  let c (j : J) := (naturalMeshRatio (a j), naturalMeshRegularizer (a j))
  have hc : Tendsto c l (𝓝 c₀) :=
    (tendsto_naturalMeshRatio_atTop.comp ha).prodMk_nhds (tendsto_inv_atTop_zero.comp ha)
  let C : Set (P × (ℝ × ℝ)) := Set.univ ×ˢ Metric.closedBall c₀ 1
  have hC : IsCompact C := isCompact_univ.prod (isCompact_closedBall c₀ 1)
  have hQ := tendstoUniformlyOn_integerLatticeQuadrature hC hs.isBounded hs.measurableSet
    hsFrontier F hF
  have hI : Continuous (fun q => ∫ z in s, F q z) :=
    continuous_parametric_integral_of_continuous hF hs
  have hn : Tendsto (fun j => naturalMeshIndex (a j)) l atTop :=
    tendsto_nat_floor_atTop.comp ha
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hC.uniformContinuousOn_of_continuous hI.continuousOn) (ε / 2) (half_pos hε)
  filter_upwards [hn.eventually (Metric.tendstoUniformlyOn_iff.mp hQ (ε / 2) (half_pos hε)),
    hc.eventually (Metric.closedBall_mem_nhds c₀ zero_lt_one),
    Metric.tendsto_nhds.mp hc δ hδ] with j hj hcj hclose
  intro p
  have h₀ : (p, c₀) ∈ C := ⟨Set.mem_univ _, Metric.mem_closedBall_self zero_le_one⟩
  have h₁ : (p, c j) ∈ C := ⟨Set.mem_univ _, hcj⟩
  have hpair : dist (p, c₀) (p, c j) < δ := by
    simpa only [dist_prod_same_left, dist_comm] using hclose
  exact (dist_triangle _ (∫ z in s, F (p, c j) z) _).trans_lt
    (by simpa only [add_halves] using add_lt_add (hmod _ h₀ _ h₁ hpair) (hj _ h₁))

end
end GinibreProducts.Estimates
