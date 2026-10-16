import GinibreProducts.Estimates.UniformQuadrature
import GinibreProducts.Estimates.NaturalMeshBounds
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# A real scale sampled at its integer part

The physical coordinate `m / a` is `(floor a / a) * (m / floor a)`.
Both the small dilation and the regularizer `1 / a` can therefore be included
among the compact parameters of the proved lattice quadrature theorem.
-/

set_option autoImplicit false
open scoped BigOperators Pointwise Topology
open MeasureTheory Filter Bornology

namespace GinibreProducts.Estimates
noncomputable section

variable {P T J : Type*} [MetricSpace P] [CompactSpace P]
  [MetricSpace T] [CompactSpace T]

/-- Uniform convergence on a compact product remains uniform in the first
variable after the second variable is allowed to converge with the index. -/
theorem tendstoUniformly_evaluate_movingParameter
    (A : ℕ → P × T → ℝ) (B : P × T → ℝ)
    (hA : TendstoUniformly A B atTop) (hB : Continuous B)
    (l : Filter J) (n : J → ℕ) (hn : Tendsto n l atTop)
    (c : J → T) (c₀ : T) (hc : Tendsto c l (𝓝 c₀)) :
    TendstoUniformly (fun j p => A (n j) (p, c j))
      (fun p => B (p, c₀)) l := by
  have hUniform := CompactSpace.uniformContinuous_of_continuous hB
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hApprox := hn.eventually (Metric.tendstoUniformly_iff.mp hA
    (ε / 2) (half_pos hε))
  obtain ⟨δ, hδ, hModulus⟩ :=
    Metric.uniformContinuous_iff.mp hUniform (ε / 2) (half_pos hε)
  have hClose := Metric.tendsto_nhds.mp hc δ hδ
  filter_upwards [hApprox, hClose] with j hj hcj
  intro p
  have hPair : dist (p, c₀) (p, c j) < δ := by
    simpa only [dist_prod_same_left, dist_comm] using hcj
  calc
    dist (B (p, c₀)) (A (n j) (p, c j)) ≤
        dist (B (p, c₀)) (B (p, c j)) +
          dist (B (p, c j)) (A (n j) (p, c j)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hModulus hPair) (hj (p, c j))
    _ = ε := add_halves ε

variable {ι : Type*} [Fintype ι]

/-- Actual compact-domain lattice quadrature, with an independently converging
compact parameter and any diverging sequence of natural mesh denominators. -/
theorem tendstoUniformly_integerLatticeQuadrature_movingParameter
    {s : Set (ι → ℝ)} (hs : IsCompact s)
    (hsFrontier : volume (frontier s) = 0)
    (F : (P × T) → (ι → ℝ) → ℝ)
    (hF : Continuous (Function.uncurry F))
    (l : Filter J) (n : J → ℕ) (hn : Tendsto n l atTop)
    (c : J → T) (c₀ : T) (hc : Tendsto c l (𝓝 c₀)) :
    TendstoUniformly
      (fun j p => integerLatticeQuadrature s F (n j) (p, c j))
      (fun p => ∫ z in s, F (p, c₀) z) l := by
  have hQ := tendstoUniformly_integerLatticeQuadrature hs.isBounded hs.measurableSet
    hsFrontier F hF
  have hI : Continuous (fun q : P × T => ∫ z in s, F q z) :=
    continuous_parametric_integral_of_continuous hF hs
  exact tendstoUniformly_evaluate_movingParameter (integerLatticeQuadrature s F)
    (fun q => ∫ z in s, F q z) hQ hI l n hn c c₀ hc

/-- A fixed compact rectangle for the real-scale dilation and regularizer. -/
abbrev NaturalMeshParameters :=
  ↥(Set.Icc (1 / 2 : ℝ) 1) × ↥(Set.Icc (0 : ℝ) 1)

def naturalMeshLimitParameters : NaturalMeshParameters :=
  (⟨1, by norm_num⟩, ⟨0, by norm_num⟩)

/-- Clamping only makes the parameters total at small real scales.  At every
scale at least two these are exactly `floor a / a` and `1 / a`. -/
def naturalMeshParameters (a : ℝ) : NaturalMeshParameters :=
  (⟨max (1 / 2) (min 1 (naturalMeshRatio a)), by
      constructor
      · exact le_max_left _ _
      · exact max_le (by norm_num) (min_le_left _ _)⟩,
    ⟨max 0 (min 1 (naturalMeshRegularizer a)), by
      constructor
      · exact le_max_left _ _
      · exact max_le zero_le_one (min_le_left _ _)⟩)

theorem naturalMeshParameters_eq {a : ℝ} (ha : 2 ≤ a) :
    ((naturalMeshParameters a).1 : ℝ) = naturalMeshRatio a ∧
      ((naturalMeshParameters a).2 : ℝ) = naturalMeshRegularizer a := by
  have ha0 : 0 ≤ a := by linarith
  have haPos : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  constructor
  · dsimp [naturalMeshParameters]
    rw [min_eq_right (naturalMeshRatio_le_one haPos),
      max_eq_right (naturalMeshRatio_ge_half ha)]
  · dsimp [naturalMeshParameters]
    rw [min_eq_right (naturalMeshRegularizer_le_one ha1),
      max_eq_right (naturalMeshRegularizer_nonneg ha0)]

/-- The change from integer-mesh coordinates to physical coordinates is exact. -/
theorem naturalMesh_coordinate {a : ℝ} (ha : 2 ≤ a) (m : ℝ) :
    m / a = naturalMeshRatio a * (m / (naturalMeshIndex a : ℝ)) := by
  have hb : (naturalMeshIndex a : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (naturalMeshIndex_pos ha))
  have ha0 : a ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) ha)
  unfold naturalMeshRatio
  field_simp [hb, ha0] <;> ring

theorem naturalMeshParameters_tendsto :
    Tendsto naturalMeshParameters atTop (𝓝 naturalMeshLimitParameters) := by
  have hr : Tendsto (fun a : ℝ => (naturalMeshParameters a).1) atTop
      (𝓝 naturalMeshLimitParameters.1) := by
    apply tendsto_subtype_rng.mpr
    have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).max
      ((tendsto_const_nhds (x := (1 : ℝ))).min tendsto_naturalMeshRatio_atTop)
    simpa only [naturalMeshParameters, naturalMeshLimitParameters,
      min_self, max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1)] using h
  have hu : Tendsto (fun a : ℝ => (naturalMeshParameters a).2) atTop
      (𝓝 naturalMeshLimitParameters.2) := by
    apply tendsto_subtype_rng.mpr
    have h := (tendsto_const_nhds (x := (0 : ℝ))).max
      ((tendsto_const_nhds (x := (1 : ℝ))).min tendsto_naturalMeshRegularizer_atTop)
    simpa only [naturalMeshParameters, naturalMeshLimitParameters,
      min_eq_right zero_le_one, max_self] using h
  exact hr.prodMk_nhds hu

/-- Compact-parameter quadrature at the literal integer part of an arbitrary
real scale tending to infinity, including its moving dilation and regularizer. -/
theorem tendstoUniformly_naturalMeshQuadrature
    {s : Set (ι → ℝ)} (hs : IsCompact s)
    (hsFrontier : volume (frontier s) = 0)
    (F : (P × NaturalMeshParameters) → (ι → ℝ) → ℝ)
    (hF : Continuous (Function.uncurry F))
    (l : Filter J) (a : J → ℝ) (ha : Tendsto a l atTop) :
    TendstoUniformly
      (fun j p => integerLatticeQuadrature s F (naturalMeshIndex (a j))
        (p, naturalMeshParameters (a j)))
      (fun p => ∫ z in s, F (p, naturalMeshLimitParameters) z) l :=
  tendstoUniformly_integerLatticeQuadrature_movingParameter hs hsFrontier F hF l
    (fun j => naturalMeshIndex (a j)) (tendsto_naturalMeshIndex_atTop.comp ha)
    (fun j => naturalMeshParameters (a j)) naturalMeshLimitParameters
    (naturalMeshParameters_tendsto.comp ha)

/-- The same theorem with the literal physical dilation and regularizer.
Clamping in the compact parameter type disappears eventually, as proved above. -/
theorem tendstoUniformly_naturalMeshQuadrature_physical
    {s : Set (ι → ℝ)} (hs : IsCompact s)
    (hsFrontier : volume (frontier s) = 0)
    (F : (P × (ℝ × ℝ)) → (ι → ℝ) → ℝ)
    (hF : Continuous (Function.uncurry F))
    (l : Filter J) (a : J → ℝ) (ha : Tendsto a l atTop) :
    TendstoUniformly
      (fun j p => integerLatticeQuadrature s F (naturalMeshIndex (a j))
        (p, (naturalMeshRatio (a j), naturalMeshRegularizer (a j))))
      (fun p => ∫ z in s, F (p, (1, 0)) z) l := by
  let H : (P × NaturalMeshParameters) → (ι → ℝ) → ℝ :=
    fun q z => F (q.1, ((q.2.1 : ℝ), (q.2.2 : ℝ))) z
  have hH : Continuous (Function.uncurry H) := by
    have hmap : Continuous
        (fun q : (P × NaturalMeshParameters) × (ι → ℝ) =>
          ((q.1.1, ((q.1.2.1 : ℝ), (q.1.2.2 : ℝ))), q.2)) := by
      fun_prop
    refine (hF.comp hmap).congr ?_
    rintro ⟨q, z⟩
    rfl
  have hUniform := tendstoUniformly_naturalMeshQuadrature hs hsFrontier H hH l a ha
  have hEq : (fun j p => integerLatticeQuadrature s H (naturalMeshIndex (a j))
      (p, naturalMeshParameters (a j))) =ᶠ[l]
      (fun j p => integerLatticeQuadrature s F (naturalMeshIndex (a j))
        (p, (naturalMeshRatio (a j), naturalMeshRegularizer (a j)))) := by
    filter_upwards [ha.eventually (eventually_ge_atTop (2 : ℝ))] with j hj
    funext p
    dsimp [integerLatticeQuadrature, H]
    rw [(naturalMeshParameters_eq hj).1, (naturalMeshParameters_eq hj).2]
  apply (tendstoUniformly_congr hEq).mp
  simpa only [H, naturalMeshLimitParameters] using hUniform

end
end GinibreProducts.Estimates
