import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Summability of the numerical moderate-defect majorant

The majorant is the full sequence
`C ^ h * (h + 1) ^ (-h / 2 + 3 * s / 2 + 2)`.
Its finite tails tend to zero with a cutoff depending only on `C`, `s`, and
the tolerance. Any pointwise dominated finite family has the same cutoff.
The comparison with actual graph coefficients is a separate input.
-/

set_option autoImplicit false

open scoped BigOperators
open Filter Topology

namespace GinibreProducts.Tails
noncomputable section

/-- The numerical majorant for the moderate-defect regime. -/
def moderateMajorant (C : ℝ) (s h : ℕ) : ℝ :=
  C ^ h * ((h : ℝ) + 1) ^ (-(h : ℝ) / 2 + 3 * (s : ℝ) / 2 + 2)

theorem moderateMajorant_nonneg {C : ℝ} (hC : 0 ≤ C) (s h : ℕ) :
    0 ≤ moderateMajorant C s h := by
  unfold moderateMajorant
  positivity

/-- The polynomial factor in the exponent is eventually absorbed by `h/4`,
and the remaining exponential is bounded by a geometric sequence. -/
theorem moderateMajorant_eventually_le_geometric {C : ℝ} (hC : 0 ≤ C) (s : ℕ) :
    ∀ᶠ h : ℕ in atTop, moderateMajorant C s h ≤ (1 / 2 : ℝ) ^ h := by
  have hexp : ∀ᶠ h : ℕ in atTop,
      6 * (s : ℝ) + 8 ≤ (h : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop _
  have hroot : Tendsto (fun h : ℕ => ((h : ℝ) + 1) ^ (1 / 4 : ℝ))
      atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [hexp, hroot.eventually_ge_atTop (2 * C)] with h hexp hroot
  have hbpos : (0 : ℝ) < (h : ℝ) + 1 := by positivity
  have hbnonneg : (0 : ℝ) ≤ (h : ℝ) + 1 := hbpos.le
  have hone : (1 : ℝ) ≤ (h : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) h]
  have hexp' : -(h : ℝ) / 2 + 3 * (s : ℝ) / 2 + 2 ≤
      (-(1 / 4 : ℝ)) * (h : ℝ) := by linarith
  have hbase : C * ((h : ℝ) + 1) ^ (-(1 / 4 : ℝ)) ≤ (1 / 2 : ℝ) := by
    rw [Real.rpow_neg hbnonneg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hbpos (1 / 4 : ℝ))).2
    linarith
  calc
    moderateMajorant C s h ≤
        C ^ h * ((h : ℝ) + 1) ^ ((-(1 / 4 : ℝ)) * (h : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hone hexp') (pow_nonneg hC h)
    _ = (C * ((h : ℝ) + 1) ^ (-(1 / 4 : ℝ))) ^ h := by
      rw [Real.rpow_mul_natCast hbnonneg, mul_pow]
    _ ≤ (1 / 2 : ℝ) ^ h :=
      pow_le_pow_left₀ (mul_nonneg hC (Real.rpow_nonneg hbnonneg _)) hbase h

/-- Summability holds for every nonnegative constant, including `C = 0`. -/
theorem moderateMajorant_summable {C : ℝ} (hC : 0 ≤ C) (s : ℕ) :
    Summable (moderateMajorant C s) := by
  apply summable_geometric_two.of_norm_bounded_eventually_nat
  filter_upwards [moderateMajorant_eventually_le_geometric hC s] with h hh
  simpa only [Real.norm_eq_abs, abs_of_nonneg (moderateMajorant_nonneg hC s h)] using hh

/-- Every finite set supported after one common cutoff has small mass. -/
theorem moderateMajorant_finite_tail {C : ℝ} (hC : 0 ≤ C) (s : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ t : Finset ℕ,
      (∀ h ∈ t, H ≤ h) → (∑ h ∈ t, moderateMajorant C s h) < η := by
  classical
  obtain ⟨a, ha⟩ := summable_iff_vanishing_norm.1
    (moderateMajorant_summable hC s) η hη
  refine ⟨a.sup id + 1, by omega, fun t ht => ?_⟩
  have hdisjoint : Disjoint t a := by
    apply Finset.disjoint_left.2
    intro h hht hha
    have hle : h ≤ a.sup id := Finset.le_sup (f := id) hha
    have hge := ht h hht
    omega
  have hsmall := ha t hdisjoint
  have hnonneg : 0 ≤ ∑ h ∈ t, moderateMajorant C s h :=
    Finset.sum_nonneg fun h _ => moderateMajorant_nonneg hC s h
  simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hsmall

/-- The same cutoff controls every finite coefficient family bounded above
by the majorant. Nonnegativity of the family is not needed for this upper bound. -/
theorem moderateMajorant_dominated_finite_tail {C : ℝ} (hC : 0 ≤ C) (s : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ (a : ℕ → ℝ) (t : Finset ℕ),
      (∀ h ∈ t, H ≤ h) →
      (∀ h ∈ t, a h ≤ moderateMajorant C s h) →
      (∑ h ∈ t, a h) < η := by
  obtain ⟨H, hH, htail⟩ := moderateMajorant_finite_tail hC s hη
  refine ⟨H, hH, fun a t ht ha => ?_⟩
  exact lt_of_le_of_lt (Finset.sum_le_sum ha) (htail t ht)

/-- An arbitrary finite support may be filtered to `H ≤ h ≤ 6p`. The cutoff
precedes `p`, the support, and the coefficient family. -/
theorem moderateMajorant_dominated_moderate_tail {C : ℝ} (hC : 0 ≤ C) (s : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ (p : ℕ) (a : ℕ → ℝ) (t : Finset ℕ),
      (∀ h ∈ t, H ≤ h → h ≤ 6 * p → a h ≤ moderateMajorant C s h) →
      (∑ h ∈ t.filter (fun h => H ≤ h ∧ h ≤ 6 * p), a h) < η := by
  classical
  obtain ⟨H, hH, htail⟩ := moderateMajorant_dominated_finite_tail hC s hη
  refine ⟨H, hH, fun p a t ha => ?_⟩
  apply htail a (t.filter fun h => H ≤ h ∧ h ≤ 6 * p)
  · intro h hh
    exact (Finset.mem_filter.1 hh).2.1
  · intro h hh
    obtain ⟨hht, hHh, hhp⟩ := Finset.mem_filter.1 hh
    exact ha h hht hHh hhp

end
end GinibreProducts.Tails
