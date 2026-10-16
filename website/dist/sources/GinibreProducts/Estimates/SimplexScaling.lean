import GinibreProducts.Estimates.SimplexEnvelope
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Positive perimeter scaling of the genuine simplex envelope. -/

set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace GinibreProducts.Estimates
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def simplexQuarterHomogeneity (I : Type*) [Fintype I] : ℝ :=
  (-3 / 4 : ℝ) * (Fintype.card (Option I) : ℝ)
omit [DecidableEq I] in

theorem simplexSideLength_smul (L : ℝ) (z : I → ℝ) (j : Option I) :
    simplexSideLength L (L • z) j = L * simplexSideLength 1 z j := by
  cases j with
  | none =>
    simp [simplexSideLength, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_sub]
  | some i => rfl

omit [DecidableEq I] in

theorem simplexPositive_smul_iff {L : ℝ} (hL : 0 < L) (z : I → ℝ) :
    (∀ j : Option I, 0 < simplexSideLength L (L • z) j) ↔
      ∀ j : Option I, 0 < simplexSideLength 1 z j := by
  simp_rw [simplexSideLength_smul, mul_pos_iff_of_pos_left hL]

omit [DecidableEq I] in

theorem simplexQuarterEnvelope_smul {L : ℝ} (hL : 0 < L) (z : I → ℝ) :
    simplexQuarterEnvelope L (L • z) =
      L ^ simplexQuarterHomogeneity I * simplexQuarterEnvelope 1 z := by
  classical
  by_cases hz : ∀ j : Option I, 0 < simplexSideLength 1 z j
  · have hscaled := (simplexPositive_smul_iff hL z).mpr hz
    rw [simplexQuarterEnvelope, if_pos hscaled, simplexQuarterEnvelope, if_pos hz]
    calc
      (∏ j : Option I, (simplexSideLength L (L • z) j) ^ (-3 / 4 : ℝ)) =
          ∏ j : Option I, L ^ (-3 / 4 : ℝ) *
            (simplexSideLength 1 z j) ^ (-3 / 4 : ℝ) := by
        apply Finset.prod_congr rfl
        intro j _
        rw [simplexSideLength_smul, Real.mul_rpow hL.le (hz j).le]
      _ = (∏ _j : Option I, L ^ (-3 / 4 : ℝ)) *
          ∏ j : Option I, (simplexSideLength 1 z j) ^ (-3 / 4 : ℝ) :=
        Finset.prod_mul_distrib
      _ = L ^ simplexQuarterHomogeneity I *
          ∏ j : Option I, (simplexSideLength 1 z j) ^ (-3 / 4 : ℝ) := by
        simp only [Finset.prod_const, Finset.card_univ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
        rfl
  · have hscaled : ¬ ∀ j : Option I, 0 < simplexSideLength L (L • z) j :=
      fun h => hz ((simplexPositive_smul_iff hL z).mp h)
    simp only [simplexQuarterEnvelope, if_neg hz, if_neg hscaled, mul_zero]

omit [DecidableEq I] in

theorem simplexQuarterEnvelope_eq_unit {L : ℝ} (hL : 0 < L) (z : I → ℝ) :
    simplexQuarterEnvelope L z =
      L ^ simplexQuarterHomogeneity I * simplexQuarterEnvelope 1 (L⁻¹ • z) := by
  have h := simplexQuarterEnvelope_smul hL (L⁻¹ • z)
  simpa only [smul_smul, mul_inv_cancel₀ hL.ne', one_smul] using h

theorem integrable_simplexQuarterEnvelope_of_pos {L : ℝ} (hL : 0 < L) :
    Integrable (simplexQuarterEnvelope (I := I) L) := by
  have h := ((integrable_simplexQuarterEnvelope (I := I)).comp_smul
    (inv_ne_zero hL.ne')).const_mul (L ^ simplexQuarterHomogeneity I)
  refine h.congr ?_
  exact Filter.Eventually.of_forall (fun z => (simplexQuarterEnvelope_eq_unit hL z).symm)
omit [DecidableEq I] in

theorem integral_simplexHomogeneousPullback (f : (I → ℝ) → ℝ) {L : ℝ} (hL : 0 < L) :
    (∫ z : I → ℝ, L ^ simplexQuarterHomogeneity I * f (L⁻¹ • z)) =
      L ^ ((Fintype.card I : ℝ) / 4 - 3 / 4) *
        ∫ z : I → ℝ, f z := by
  have hexp : simplexQuarterHomogeneity I + (Fintype.card I : ℝ) =
      (Fintype.card I : ℝ) / 4 - 3 / 4 := by
    dsimp [simplexQuarterHomogeneity]
    rw [Fintype.card_option]
    push_cast
    ring
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume f hL.le,
    smul_eq_mul, Module.finrank_pi]
  calc
    L ^ simplexQuarterHomogeneity I *
        (L ^ Fintype.card I * ∫ z : I → ℝ, f z) =
        L ^ (simplexQuarterHomogeneity I + (Fintype.card I : ℝ)) *
          ∫ z : I → ℝ, f z := by
      rw [Real.rpow_add hL, Real.rpow_natCast]
      ring
    _ = _ := by rw [hexp]

omit [DecidableEq I] in

theorem integral_simplexQuarterEnvelope_scaling {L : ℝ} (hL : 0 < L) :
    (∫ z : I → ℝ, simplexQuarterEnvelope L z) =
      L ^ ((Fintype.card I : ℝ) / 4 - 3 / 4) *
        ∫ z : I → ℝ, simplexQuarterEnvelope 1 z := by
  have heq : (simplexQuarterEnvelope (I := I) L) =
      fun z => L ^ simplexQuarterHomogeneity I * simplexQuarterEnvelope 1 (L⁻¹ • z) :=
    funext (simplexQuarterEnvelope_eq_unit hL)
  rw [heq]
  exact integral_simplexHomogeneousPullback _ hL

theorem integral_simplexQuarterEnvelope_of_pos_le {L : ℝ} (hL : 0 < L) :
    (∫ z : I → ℝ, simplexQuarterEnvelope L z) ≤
      L ^ ((Fintype.card I : ℝ) / 4 - 3 / 4) *
        ((simplexPivotLower I) ^ (-3 / 4 : ℝ) *
          (Fintype.card (Option I) : ℝ) * (4 : ℝ) ^ Fintype.card I) := by
  rw [integral_simplexQuarterEnvelope_scaling hL]
  exact mul_le_mul_of_nonneg_left integral_simplexQuarterEnvelope_le
    (Real.rpow_nonneg hL.le _)

end
end GinibreProducts.Estimates
