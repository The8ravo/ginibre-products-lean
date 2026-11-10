import GinibreProducts.Estimates.GraphIntegral
import GinibreProducts.Estimates.SimplexScaling

/-! Genuine product-face envelope integrability in omitted-coordinate volume.
The source is the actual `sidePowerEnvelope` used by the graph integral. -/

set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace GinibreProducts.Estimates
noncomputable section

/-- Regrouping real strip coordinates by face preserves their product volume. -/
theorem measurePreserving_piCurry {ι : Type*} [Fintype ι]
    {κ : ι → Type*} [∀ f, Fintype (κ f)] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (f : ι) (_ : κ f) => ℝ))
      volume volume := by
  let e := (MeasurableEquiv.piCurry (fun (f : ι) (_ : κ f) => ℝ)).symm
  refine MeasurePreserving.symm e ⟨e.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
  have hpre : e ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun f => Set.pi Set.univ (fun i => s ⟨f, i⟩)) := by
    ext z
    simp [e, Set.mem_pi, Sigma.forall, Sigma.uncurry]
  rw [e.map_apply, hpre, volume_pi_pi]
  simp_rw [volume_pi_pi]
  exact (Fintype.prod_sigma (fun p : Sigma κ => (volume : Measure ℝ) (s p))).symm

variable {Face : Type*} [Fintype Face] [DecidableEq Face]
omit [Fintype Face] [DecidableEq Face] in

theorem sideLength_eq_simplexSideLength (d : Face → ℕ) (x : Face → ℝ)
    (z : FreeSide d → ℝ) (f : Face) (j : Option (Fin (d f))) :
    sideLength d x z ⟨f, j⟩ = simplexSideLength (x f) (fun i => z ⟨f, i⟩) j := by
  cases j <;> rfl

omit [Fintype Face] [DecidableEq Face] in

theorem positiveFaceFiber_iff_simplexPositive (d : Face → ℕ) (x : Face → ℝ)
    (z : FreeSide d → ℝ) :
    z ∈ positiveFaceFiber d x ↔
      ∀ f, ∀ j : Option (Fin (d f)), 0 < simplexSideLength (x f) (fun i => z ⟨f, i⟩) j := by
  simp [positiveFaceFiber, Sigma.forall, sideLength_eq_simplexSideLength]

omit [DecidableEq Face] in

theorem sidePowerEnvelope_eq_prod_simplexQuarterEnvelope (d : Face → ℕ) (x : Face → ℝ)
    (z : FreeSide d → ℝ) :
    sidePowerEnvelope d x z =
      ∏ f, simplexQuarterEnvelope (x f) (fun i : Fin (d f) => z ⟨f, i⟩) := by
  classical
  by_cases hz : z ∈ positiveFaceFiber d x
  · have hpos := (positiveFaceFiber_iff_simplexPositive d x z).mp hz
    rw [sidePowerEnvelope, if_pos hz, Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro f _
    rw [simplexQuarterEnvelope, if_pos (hpos f)]
    simp only [sideLength_eq_simplexSideLength]
  · obtain ⟨f, hf⟩ := not_forall.mp
      (fun h => hz ((positiveFaceFiber_iff_simplexPositive d x z).mpr h))
    rw [sidePowerEnvelope, if_neg hz]
    exact (Finset.prod_eq_zero (Finset.mem_univ f) (by simp [simplexQuarterEnvelope, hf])).symm

omit [DecidableEq Face] in

theorem integrable_sidePowerEnvelope (d : Face → ℕ) (x : Face → ℝ)
    (hx : ∀ f, 0 < x f) : Integrable (sidePowerEnvelope d x) := by
  have hprod : Integrable (fun w : (f : Face) → Fin (d f) → ℝ =>
      ∏ f, simplexQuarterEnvelope (x f) (w f)) :=
    Integrable.fintype_prod_dep (fun f => integrable_simplexQuarterEnvelope_of_pos (hx f))
  have h := (measurePreserving_piCurry (ι := Face) (κ := fun f => Fin (d f))).integrable_comp_of_integrable
    hprod
  refine h.congr ?_
  exact Filter.Eventually.of_forall
    (fun z => (sidePowerEnvelope_eq_prod_simplexQuarterEnvelope d x z).symm)

end
end GinibreProducts.Estimates
