import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Summability of the numerical moderate-defect majorant

The bound `(C / sqrt h)^h` has uniformly small finite tails.
-/

set_option autoImplicit false

open scoped BigOperators
open Filter Topology

namespace GinibreProducts.Tails
noncomputable section

/-- The numerical majorant for the moderate-defect regime. -/
def moderateMajorant (C : ℝ) (h : ℕ) : ℝ :=
  (C / Real.sqrt (h : ℝ)) ^ h

theorem moderateMajorant_nonneg {C : ℝ} (hC : 0 ≤ C) (h : ℕ) :
    0 ≤ moderateMajorant C h := by
  unfold moderateMajorant
  positivity

/-- Past a fixed degree the base is at most one half. -/
theorem moderateMajorant_eventually_le_geometric {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ h : ℕ in atTop, moderateMajorant C h ≤ (1 / 2 : ℝ) ^ h := by
  have hroot : Tendsto (fun h : ℕ => Real.sqrt (h : ℝ)) atTop atTop := by
    simp only [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hroot.eventually_ge_atTop (2 * C), eventually_gt_atTop 0] with h hb hh
  apply pow_le_pow_left₀ (div_nonneg hC (Real.sqrt_nonneg _))
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  exact (div_le_iff₀ (Real.sqrt_pos.mpr hhR)).mpr (by linarith)

/-- Summability holds for every nonnegative constant, including `C = 0`. -/
theorem moderateMajorant_summable {C : ℝ} (hC : 0 ≤ C) :
    Summable (moderateMajorant C) := by
  apply summable_geometric_two.of_norm_bounded_eventually_nat
  filter_upwards [moderateMajorant_eventually_le_geometric hC] with h hh
  simpa only [Real.norm_eq_abs, abs_of_nonneg (moderateMajorant_nonneg hC h)] using hh

/-- Every finite set supported after one common cutoff has small mass. -/
theorem moderateMajorant_finite_tail {C : ℝ} (hC : 0 ≤ C)
    {η : ℝ} (hη : 0 < η) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ t : Finset ℕ,
      (∀ h ∈ t, H ≤ h) → (∑ h ∈ t, moderateMajorant C h) < η := by
  classical
  obtain ⟨a, ha⟩ := summable_iff_vanishing_norm.1
    (moderateMajorant_summable hC) η hη
  refine ⟨a.sup id + 1, by omega, fun t ht => ?_⟩
  have hdisjoint : Disjoint t a := by
    apply Finset.disjoint_left.2
    intro h hht hha
    have hle : h ≤ a.sup id := Finset.le_sup (f := id) hha
    have hge := ht h hht
    omega
  have hsmall := ha t hdisjoint
  have hnonneg : 0 ≤ ∑ h ∈ t, moderateMajorant C h :=
    Finset.sum_nonneg fun h _ => moderateMajorant_nonneg hC h
  simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hsmall

end
end GinibreProducts.Tails
