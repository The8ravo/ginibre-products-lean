import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform convolution by positive finite-factor masses

A normalized finite-factor coefficient array is a positive summable mass.
The estimate below separates small coefficient shifts from their common tail.
It applies to independently varying finite-factor data, so its error modulus
can be chosen before summing decorations.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits
noncomputable section
attribute [local instance] Classical.propDecidable

variable {Q : Type*}

/-- Cutting a positive summable mass by any predicate preserves summability. -/
theorem summable_restricted_positive (w : Q → ℝ) (hw : Summable w)
    (hw0 : ∀ q, 0 ≤ w q) (good : Q → Prop) :
    Summable (fun q => if good q then w q else 0) := by
  classical
  exact Summable.of_nonneg_of_le
    (fun q => by split <;> simp [hw0])
    (fun q => by split <;> simp [hw0]) hw

/-- A positive summable average differs from its limiting mass by a local
modulus times total mass plus a global bound times the exceptional mass.
No cardinality of the factor's coefficient support occurs. -/
theorem abs_tsum_sub_mass_mul_le (w F : Q → ℝ) (I δ B : ℝ)
    (good : Q → Prop) (hw : Summable w) (hw0 : ∀ q, 0 ≤ w q)
    (hδ : 0 ≤ δ) (_hB : 0 ≤ B)
    (hLocal : ∀ q, good q → |F q - I| ≤ δ)
    (hGlobal : ∀ q, ¬good q → |F q - I| ≤ B) :
    |(∑' q, w q * F q) - (∑' q, w q) * I| ≤
      δ * (∑' q, w q) + B * (∑' q, if good q then 0 else w q) := by
  classical
  let tail : Q → ℝ := fun q => if good q then 0 else w q
  have ht : Summable tail := by
    apply (summable_restricted_positive w hw hw0 (fun q => ¬good q)).congr
    intro q
    by_cases hq : good q <;> simp [tail, hq]
  have hDom : Summable (fun q => δ * w q + B * tail q) :=
    (hw.mul_left δ).add (ht.mul_left B)
  have hPoint (q : Q) : ‖w q * (F q - I)‖ ≤ δ * w q + B * tail q := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 q)]
    by_cases hq : good q
    · dsimp [tail]
      rw [if_pos hq, mul_zero, add_zero]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hLocal q hq) (hw0 q)
    · dsimp [tail]
      rw [if_neg hq]
      have h := mul_le_mul_of_nonneg_left (hGlobal q hq) (hw0 q)
      nlinarith [mul_nonneg hδ (hw0 q)]
  have hDiff : Summable (fun q => w q * (F q - I)) :=
    hDom.of_norm_bounded hPoint
  have hF : Summable (fun q => w q * F q) := by
    apply (hDiff.add (hw.mul_right I)).congr
    intro q
    ring
  have hEq : (∑' q, w q * F q) - (∑' q, w q) * I =
      ∑' q, w q * (F q - I) := by
    rw [← hw.tsum_mul_right I, ← hF.tsum_sub (hw.mul_right I)]
    apply tsum_congr
    intro q
    ring
  rw [hEq]
  have hBound := tsum_of_norm_bounded hDom.hasSum hPoint
  rw [Real.norm_eq_abs] at hBound
  calc
    _ ≤ (∑' q, (δ * w q + B * tail q)) := hBound
    _ = δ * (∑' q, w q) + B * (∑' q, tail q) := by
      rw [(hw.mul_left δ).tsum_add (ht.mul_left B), tsum_mul_left, tsum_mul_left]
    _ = _ := rfl

/-- Replacing the actual exceptional mass by a common tail bound gives a
uniform estimate over all independently varying positive finite factors. -/
theorem abs_tsum_sub_mass_mul_le_of_tail (w F : Q → ℝ) (I δ B T : ℝ)
    (good : Q → Prop) (hw : Summable w) (hw0 : ∀ q, 0 ≤ w q)
    (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hLocal : ∀ q, good q → |F q - I| ≤ δ)
    (hGlobal : ∀ q, ¬good q → |F q - I| ≤ B)
    (hTail : (∑' q, if good q then 0 else w q) ≤ T) :
    |(∑' q, w q * F q) - (∑' q, w q) * I| ≤
      δ * (∑' q, w q) + B * T := by
  exact (abs_tsum_sub_mass_mul_le w F I δ B good hw hw0 hδ hB hLocal hGlobal).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hTail hB))

/-- Unit-mass form used after normalizing actual local critical values. -/
theorem abs_tsum_sub_le_of_probability_tail (w F : Q → ℝ) (I δ B T : ℝ)
    (good : Q → Prop) (hw : Summable w) (hw0 : ∀ q, 0 ≤ w q)
    (hMass : ∑' q, w q = 1) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hLocal : ∀ q, good q → |F q - I| ≤ δ)
    (hGlobal : ∀ q, ¬good q → |F q - I| ≤ B)
    (hTail : (∑' q, if good q then 0 else w q) ≤ T) :
    |(∑' q, w q * F q) - I| ≤ δ + B * T := by
  simpa only [hMass, one_mul, mul_one] using
    abs_tsum_sub_mass_mul_le_of_tail w F I δ B T good hw hw0 hδ hB
      hLocal hGlobal hTail

end
end GinibreProducts.Limits
