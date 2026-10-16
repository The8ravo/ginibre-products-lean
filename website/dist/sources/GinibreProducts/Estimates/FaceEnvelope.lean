import GinibreProducts.Estimates.GraphIntegral
import GinibreProducts.Estimates.SimplexScaling
import GinibreProducts.Estimates.PiCurry

/-! Genuine product-face envelope integrability in omitted-coordinate volume.
The source is the actual `sidePowerEnvelope` used by the graph integral. -/

set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace GinibreProducts.Estimates
noncomputable section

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
  constructor
  · intro hz f j
    simpa only [sideLength_eq_simplexSideLength] using hz ⟨f, j⟩
  · intro hz σ
    rcases σ with ⟨f, j⟩
    simpa only [sideLength_eq_simplexSideLength] using hz f j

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
  · have hnot : ¬ ∀ f, ∀ j : Option (Fin (d f)),
        0 < simplexSideLength (x f) (fun i => z ⟨f, i⟩) j :=
      fun h => hz ((positiveFaceFiber_iff_simplexPositive d x z).mpr h)
    obtain ⟨f, hf⟩ := not_forall.mp hnot
    have hfzero : simplexQuarterEnvelope (x f) (fun i : Fin (d f) => z ⟨f, i⟩) = 0 := by
      rw [simplexQuarterEnvelope, if_neg hf]
    rw [sidePowerEnvelope, if_neg hz]
    exact (Finset.prod_eq_zero (Finset.mem_univ f) hfzero).symm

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

omit [DecidableEq Face] in

theorem integral_sidePowerEnvelope_eq_prod (d : Face → ℕ) (x : Face → ℝ) :
    (∫ z : FreeSide d → ℝ, sidePowerEnvelope d x z) =
      ∏ f, ∫ z : Fin (d f) → ℝ, simplexQuarterEnvelope (x f) z := by
  calc
    (∫ z : FreeSide d → ℝ, sidePowerEnvelope d x z) =
        ∫ z : FreeSide d → ℝ, ∏ f, simplexQuarterEnvelope (x f) (fun i => z ⟨f, i⟩) :=
      integral_congr_ae (Filter.Eventually.of_forall
        (sidePowerEnvelope_eq_prod_simplexQuarterEnvelope d x))
    _ = ∫ w : (f : Face) → Fin (d f) → ℝ, ∏ f, simplexQuarterEnvelope (x f) (w f) :=
      (measurePreserving_piCurry (ι := Face) (κ := fun f => Fin (d f))).integral_comp'
        (fun w : (f : Face) → Fin (d f) → ℝ => ∏ f, simplexQuarterEnvelope (x f) (w f))
    _ = _ := integral_fintype_prod_volume_eq_prod _

omit [DecidableEq Face] in

theorem integral_sidePowerEnvelope_le (d : Face → ℕ) (x : Face → ℝ)
    (hx : ∀ f, 0 < x f) :
    (∫ z : FreeSide d → ℝ, sidePowerEnvelope d x z) ≤
      ∏ f, (x f) ^ ((d f : ℝ) / 4 - 3 / 4) *
        ((simplexPivotLower (Fin (d f))) ^ (-3 / 4 : ℝ) *
          ((d f : ℝ) + 1) * (4 : ℝ) ^ d f) := by
  rw [integral_sidePowerEnvelope_eq_prod]
  apply Finset.prod_le_prod
  · intro f _
    exact integral_nonneg (fun z => simplexQuarterEnvelope_nonneg _ _)
  · intro f _
    simpa only [Fintype.card_fin, Fintype.card_option, Nat.cast_add, Nat.cast_one] using
      integral_simplexQuarterEnvelope_of_pos_le (I := Fin (d f)) (hx f)

end
end GinibreProducts.Estimates
