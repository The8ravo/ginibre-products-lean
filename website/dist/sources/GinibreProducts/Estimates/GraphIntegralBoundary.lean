import GinibreProducts.Estimates.GraphCutoffIntegral
import GinibreProducts.Estimates.GraphIntegrability
import GinibreProducts.Estimates.FaceEnvelopeBoundary

/-! The integral cutoff error is uniformly of quarter-power order on every
compact positive perimeter window. -/

set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace GinibreProducts.Estimates
noncomputable section

variable {Face Edge : Type*} [Fintype Face] [DecidableEq Face]
  [Fintype Edge] [DecidableEq Edge]
omit [DecidableEq Face] in

theorem graphBoundaryEnvelope_eq_mul_sidePowerBoundaryEnvelope
    (d : Face → ℕ) (x : Face → ℝ) (η : ℝ) (z : FreeSide d → ℝ) :
    graphBoundaryEnvelope d x η z =
      (∏ f, x f) * sidePowerBoundaryEnvelope d x (2 * η) z := by
  classical
  unfold graphBoundaryEnvelope sidePowerBoundaryEnvelope
  split_ifs <;> simp

omit [DecidableEq Face] in

theorem integrable_graphBoundaryEnvelope (d : Face → ℕ) (x : Face → ℝ)
    (hx : ∀ f, 0 < x f) (η : ℝ) :
    Integrable (graphBoundaryEnvelope d x η) := by
  have h := (integrable_sidePowerBoundaryEnvelope d x hx (2 * η)).const_mul
    (∏ f, x f)
  refine h.congr (Filter.Eventually.of_forall (fun z => ?_))
  exact (graphBoundaryEnvelope_eq_mul_sidePowerBoundaryEnvelope d x η z).symm

omit [DecidableEq Face] in

theorem integral_graphBoundaryEnvelope_eq_mul (d : Face → ℕ)
    (x : Face → ℝ) (η : ℝ) :
    (∫ z, graphBoundaryEnvelope d x η z) =
      (∏ f, x f) * ∫ z, sidePowerBoundaryEnvelope d x (2 * η) z := by
  simp_rw [graphBoundaryEnvelope_eq_mul_sidePowerBoundaryEnvelope]
  exact integral_const_mul _ _

omit [DecidableEq Edge] in

/-- The actual graph integral and the fixed-box cutoff integral have a
uniform quarter-power error on a compact positive perimeter window. -/
theorem exists_uniform_graphIntegral_cutoff_bound
    (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    (ε M : ℝ) (hε : 0 < ε) (hεM : ε ≤ M) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
      ∀ x : Face → ℝ, (∀ f, ε ≤ x f ∧ x f ≤ M) →
        ∀ η : ℝ, 0 < η → η ≤ δ →
          |graphIntegral d S x - graphCutoffBoxIntegral d S η (2 * M + 1) x| ≤
            C * η ^ (1 / 4 : ℝ) := by
  obtain ⟨C₀, δ₀, hC₀, hδ₀, hbound⟩ :=
    exists_uniform_sidePowerBoundary_bound d ε M hε hεM
  let B : ℝ := M ^ Fintype.card Face
  have hM : 0 < M := hε.trans_le hεM
  have hB : 0 ≤ B := pow_nonneg hM.le _
  refine ⟨B * C₀ * (2 : ℝ) ^ (1 / 4 : ℝ), δ₀ / 2,
    mul_nonneg (mul_nonneg hB hC₀) (Real.rpow_nonneg zero_le_two _),
    half_pos hδ₀, ?_⟩
  intro x hx η hη hηδ
  have hxpos : ∀ f, 0 < x f := fun f => hε.trans_le (hx f).1
  have hprod : (∏ f, x f) ≤ B := by
    calc
      _ ≤ ∏ _f : Face, M := Finset.prod_le_prod
        (fun f _ => (hxpos f).le) (fun f _ => (hx f).2)
      _ = B := by simp [B]
  have hprod0 : 0 ≤ ∏ f, x f := Finset.prod_nonneg (fun f _ => (hxpos f).le)
  have hraw0 : 0 ≤ ∫ z, sidePowerBoundaryEnvelope d x (2 * η) z := by
    apply integral_nonneg
    intro z
    unfold sidePowerBoundaryEnvelope
    split_ifs
    · exact sidePowerEnvelope_nonneg d x z
    · exact le_rfl
  calc
    _ ≤ ∫ z, graphBoundaryEnvelope d x η z :=
      abs_graphIntegral_sub_graphCutoffBoxIntegral_le_boundaryEnvelope d S hη hM.le x
        (fun f => (hx f).2) (integrable_graphIntegrand d S x hxpos)
        (integrable_graphBoundaryEnvelope d x hxpos η)
    _ = (∏ f, x f) * ∫ z, sidePowerBoundaryEnvelope d x (2 * η) z :=
      integral_graphBoundaryEnvelope_eq_mul d x η
    _ ≤ B * (C₀ * (2 * η) ^ (1 / 4 : ℝ)) :=
      mul_le_mul hprod (hbound x hx (2 * η) (by positivity) (by linarith)) hraw0 hB
    _ = (B * C₀ * (2 : ℝ) ^ (1 / 4 : ℝ)) * η ^ (1 / 4 : ℝ) := by
      rw [Real.mul_rpow zero_le_two hη.le]
      ring

end
end GinibreProducts.Estimates
