import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# The natural mesh associated with a positive real scale

The integer mesh is the natural-valued floor of the real scale.  Its relative
size tends to one, while the reciprocal scale is a vanishing regularizer.
-/

set_option autoImplicit false
open Filter Topology

namespace GinibreProducts.Estimates
noncomputable section

/-- The integer mesh associated with a real scale. -/
def naturalMeshIndex (a : ℝ) : ℕ := Nat.floor a

/-- The ratio between the integer mesh and the real scale. -/
def naturalMeshRatio (a : ℝ) : ℝ := (naturalMeshIndex a : ℝ) / a

/-- The reciprocal real scale used to regularize the mesh kernel. -/
def naturalMeshRegularizer (a : ℝ) : ℝ := a⁻¹

theorem naturalMeshIndex_pos {a : ℝ} (ha : 2 ≤ a) :
    0 < naturalMeshIndex a := by
  apply Nat.floor_pos.mpr
  linarith

theorem naturalMeshIndex_le {a : ℝ} (ha : 0 ≤ a) :
    (naturalMeshIndex a : ℝ) ≤ a :=
  Nat.floor_le ha

theorem naturalMeshIndex_lower {a : ℝ} (ha : 2 ≤ a) :
    a / 2 ≤ (naturalMeshIndex a : ℝ) := by
  have hfloor : a < (naturalMeshIndex a : ℝ) + 1 := Nat.lt_floor_add_one a
  linarith

theorem naturalMeshRatio_nonneg {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ naturalMeshRatio a :=
  div_nonneg (Nat.cast_nonneg _) ha

theorem naturalMeshRatio_pos {a : ℝ} (ha : 2 ≤ a) :
    0 < naturalMeshRatio a := by
  exact div_pos (Nat.cast_pos.mpr (naturalMeshIndex_pos ha)) (by linarith)

theorem naturalMeshRatio_ge_half {a : ℝ} (ha : 2 ≤ a) :
    (1 / 2 : ℝ) ≤ naturalMeshRatio a := by
  have ha0 : 0 < a := by linarith
  change (1 / 2 : ℝ) ≤ (naturalMeshIndex a : ℝ) / a
  apply (le_div_iff₀ ha0).mpr
  have hfloor := naturalMeshIndex_lower ha
  linarith

theorem naturalMeshRatio_le_one {a : ℝ} (ha : 0 < a) :
    naturalMeshRatio a ≤ 1 :=
  (div_le_one ha).mpr (naturalMeshIndex_le ha.le)

theorem naturalMeshRatio_mem_Icc {a : ℝ} (ha : 2 ≤ a) :
    naturalMeshRatio a ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  exact ⟨naturalMeshRatio_ge_half ha, naturalMeshRatio_le_one (by linarith)⟩

theorem naturalMeshRegularizer_nonneg {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ naturalMeshRegularizer a :=
  inv_nonneg.mpr ha

theorem naturalMeshRegularizer_pos {a : ℝ} (ha : 0 < a) :
    0 < naturalMeshRegularizer a :=
  inv_pos.mpr ha

theorem naturalMeshRegularizer_le_one {a : ℝ} (ha : 1 ≤ a) :
    naturalMeshRegularizer a ≤ 1 :=
  inv_le_one_of_one_le₀ ha

theorem naturalMeshRegularizer_mem_Icc {a : ℝ} (ha : 2 ≤ a) :
    naturalMeshRegularizer a ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨naturalMeshRegularizer_nonneg (by linarith),
    naturalMeshRegularizer_le_one (by linarith)⟩

/-- The relative error of flooring is strictly less than the reciprocal scale. -/
theorem naturalMeshRatio_error {a : ℝ} (ha : 0 < a) :
    0 ≤ 1 - naturalMeshRatio a ∧ 1 - naturalMeshRatio a < 1 / a := by
  constructor
  · exact sub_nonneg.mpr (naturalMeshRatio_le_one ha)
  · have herr : 1 - naturalMeshRatio a = (a - (naturalMeshIndex a : ℝ)) / a := by
      change 1 - (naturalMeshIndex a : ℝ) / a =
        (a - (naturalMeshIndex a : ℝ)) / a
      rw [sub_div, div_self ha.ne']
    rw [herr]
    exact div_lt_div_of_pos_right (Nat.self_sub_floor_lt_one a) ha

theorem tendsto_naturalMeshIndex_atTop :
    Tendsto naturalMeshIndex atTop atTop :=
  tendsto_nat_floor_atTop

theorem tendsto_naturalMeshRatio_atTop :
    Tendsto naturalMeshRatio atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop

theorem tendsto_naturalMeshRegularizer_atTop :
    Tendsto naturalMeshRegularizer atTop (𝓝 0) :=
  tendsto_inv_atTop_zero

theorem tendsto_naturalMeshIndex_comp {α : Type*} {l : Filter α} {a : α → ℝ}
    (ha : Tendsto a l atTop) :
    Tendsto (fun j => naturalMeshIndex (a j)) l atTop :=
  tendsto_naturalMeshIndex_atTop.comp ha

theorem tendsto_naturalMeshRatio_comp {α : Type*} {l : Filter α} {a : α → ℝ}
    (ha : Tendsto a l atTop) :
    Tendsto (fun j => naturalMeshRatio (a j)) l (𝓝 1) :=
  tendsto_naturalMeshRatio_atTop.comp ha

theorem tendsto_naturalMeshRegularizer_comp {α : Type*} {l : Filter α} {a : α → ℝ}
    (ha : Tendsto a l atTop) :
    Tendsto (fun j => naturalMeshRegularizer (a j)) l (𝓝 0) :=
  tendsto_naturalMeshRegularizer_atTop.comp ha

/-- The bounds needed for natural-mesh quadrature hold along every divergent
real scale, with no integrality hypothesis on that scale. -/
theorem eventually_naturalMesh_bounds {α : Type*} {l : Filter α} {a : α → ℝ}
    (ha : Tendsto a l atTop) :
    ∀ᶠ j in l, 0 < naturalMeshIndex (a j) ∧
      a j / 2 ≤ (naturalMeshIndex (a j) : ℝ) ∧
      (naturalMeshIndex (a j) : ℝ) ≤ a j ∧
      naturalMeshRatio (a j) ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
      naturalMeshRegularizer (a j) ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [ha.eventually_ge_atTop 2] with j hj
  exact ⟨naturalMeshIndex_pos hj, naturalMeshIndex_lower hj,
    naturalMeshIndex_le (by linarith), naturalMeshRatio_mem_Icc hj,
    naturalMeshRegularizer_mem_Icc hj⟩

end
end GinibreProducts.Estimates
