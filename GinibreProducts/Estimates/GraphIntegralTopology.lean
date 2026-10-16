import GinibreProducts.Estimates.GraphIntegral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Continuity of the affine side-coordinate maps. -/

set_option autoImplicit false

namespace GinibreProducts.Estimates
noncomputable section

variable {Face : Type*} [Fintype Face] [DecidableEq Face]
omit [Fintype Face] [DecidableEq Face] in

theorem continuous_joint_sideLength (d : Face → ℕ) (σ : FaceSide d) :
    Continuous (fun p : (Face → ℝ) × (FreeSide d → ℝ) =>
      sideLength d p.1 p.2 σ) := by
  rcases σ with ⟨f, i⟩
  cases i <;> simp only [sideLength] <;> fun_prop
omit [Fintype Face] [DecidableEq Face] in

theorem continuous_sideLength (d : Face → ℕ) (x : Face → ℝ) (σ : FaceSide d) :
    Continuous (fun z : FreeSide d → ℝ => sideLength d x z σ) := by
  rcases σ with ⟨f, i⟩
  cases i <;> simp only [sideLength] <;> fun_prop

omit [DecidableEq Face] in

theorem measurableSet_positiveFaceFiber (d : Face → ℕ) (x : Face → ℝ) :
    MeasurableSet (positiveFaceFiber d x) := by
  have hs : positiveFaceFiber d x =
      ⋂ σ : FaceSide d, {z : FreeSide d → ℝ | 0 < sideLength d x z σ} := by
    ext z
    simp [positiveFaceFiber]
  rw [hs]
  exact MeasurableSet.iInter (fun σ =>
    (isOpen_lt continuous_const (continuous_sideLength d x σ)).measurableSet)

variable {Edge : Type*} [Fintype Edge] [DecidableEq Edge]
omit [DecidableEq Face] [DecidableEq Edge] in

theorem measurable_rawGraphKernel (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (x : Face → ℝ) :
    Measurable (rawGraphKernel d S x) := by
  apply Measurable.mul
  · exact Finset.measurable_fun_prod _ (fun f _ =>
      (continuous_sideLength d x ⟨f, none⟩).measurable)
  · exact Finset.measurable_fun_prod _ (fun e _ =>
      (((continuous_sideLength d x (S.sides (e, false))).add
        (continuous_sideLength d x (S.sides (e, true)))).measurable).pow_const _)

omit [DecidableEq Face] [DecidableEq Edge] in

theorem measurable_graphIntegrand (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (x : Face → ℝ) :
    Measurable (graphIntegrand d S x) := by
  classical
  exact Measurable.ite (measurableSet_positiveFaceFiber d x)
    (measurable_rawGraphKernel d S x) measurable_const

end
end GinibreProducts.Estimates
