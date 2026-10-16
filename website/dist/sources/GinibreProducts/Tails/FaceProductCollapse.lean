import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collapse of face factors

The face factors in the fixed-graph bound can be controlled using only their
total quarter-count.  The underlying estimate is `log x ≤ x`; no uniform
bound on any individual face count is needed beyond its contribution to the
total.
-/

set_option autoImplicit false

open scoped BigOperators

namespace GinibreProducts.Tails
noncomputable section

/-- A single face costs at most `exp k` when its count is at most `k`. -/
theorem face_factor_le_exp (k : ℕ) (c : ℝ)
    (hc : 0 ≤ c) (hck : c ≤ (k : ℝ)) :
    (c + 1) ^ (-c + (1 / 2 : ℝ)) ≤
      Real.exp (k : ℝ) * ((k : ℝ) + 1) ^ (-c + (1 / 2 : ℝ)) := by
  let B : ℝ := (k : ℝ) + 1
  have hcpos : 0 < c + 1 := by positivity
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hcB : c + 1 ≤ B := by dsimp [B]; linarith
  have hratio : 0 < B / (c + 1) := div_pos hBpos hcpos
  have hdiv : c * (B / (c + 1)) ≤ (k : ℝ) := by
    have hmul : c * B ≤ (k : ℝ) * (c + 1) := by
      dsimp [B]
      nlinarith [hck]
    calc
      c * (B / (c + 1)) = (c * B) / (c + 1) := by ring
      _ ≤ (k : ℝ) := (div_le_iff₀ hcpos).2 hmul
  have hlogdiff :
      Real.log B - Real.log (c + 1) ≤ B / (c + 1) := by
    rw [← Real.log_div (ne_of_gt hBpos) (ne_of_gt hcpos)]
    exact Real.log_le_self (le_of_lt hratio)
  have hlognonneg : 0 ≤ Real.log B - Real.log (c + 1) := by
    have := Real.log_le_log hcpos hcB
    linarith
  have hlogprod :
      c * (Real.log B - Real.log (c + 1)) ≤ (k : ℝ) := by
    calc
      c * (Real.log B - Real.log (c + 1)) ≤
          c * (B / (c + 1)) :=
        mul_le_mul_of_nonneg_left hlogdiff hc
      _ ≤ (k : ℝ) := hdiv
  have hlogbound :
      Real.log (c + 1) * (-c + (1 / 2 : ℝ)) ≤
        (k : ℝ) + Real.log B * (-c + (1 / 2 : ℝ)) := by
    nlinarith [hlogprod, hlognonneg]
  calc
    (c + 1) ^ (-c + (1 / 2 : ℝ)) =
        Real.exp (Real.log (c + 1) * (-c + (1 / 2 : ℝ))) :=
      Real.rpow_def_of_pos hcpos _
    _ ≤ Real.exp ((k : ℝ) + Real.log B * (-c + (1 / 2 : ℝ))) :=
      Real.exp_le_exp.mpr hlogbound
    _ = Real.exp (k : ℝ) * B ^ (-c + (1 / 2 : ℝ)) := by
      rw [Real.exp_add, Real.rpow_def_of_pos hBpos]
    _ = Real.exp (k : ℝ) * ((k : ℝ) + 1) ^ (-c + (1 / 2 : ℝ)) := rfl

/-- Product version for an arbitrary finite face type.  If the nonnegative
quarter-counts sum to `k/2`, the only remaining size dependence is through
the number of faces.  This also holds for `k = 0`. -/
theorem face_product_collapse {Face : Type*} [Fintype Face]
    (c : Face → ℝ) (k : ℕ)
    (hc : ∀ f, 0 ≤ c f)
    (hsum : (∑ f : Face, c f) = (k : ℝ) / 2) :
    (∏ f : Face, (c f + 1) ^ (-c f + (1 / 2 : ℝ))) ≤
      (Real.exp (Fintype.card Face : ℝ)) ^ k *
        ((k : ℝ) + 1) ^ (-(k : ℝ) / 2 + (Fintype.card Face : ℝ) / 2) := by
  let B : ℝ := (k : ℝ) + 1
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hcle (f : Face) : c f ≤ (k : ℝ) := by
    have hsingle : c f ≤ ∑ g : Face, c g :=
      Finset.single_le_sum (fun g _ => hc g) (Finset.mem_univ f)
    rw [hsum] at hsingle
    have hk : 0 ≤ (k : ℝ) := by positivity
    linarith
  have hprod :
      (∏ f : Face, (c f + 1) ^ (-c f + (1 / 2 : ℝ))) ≤
        (Real.exp (k : ℝ)) ^ Fintype.card Face *
          B ^ (∑ f : Face, (-c f + (1 / 2 : ℝ))) := by
    calc
      (∏ f : Face, (c f + 1) ^ (-c f + (1 / 2 : ℝ))) ≤
          ∏ f : Face, Real.exp (k : ℝ) * B ^ (-c f + (1 / 2 : ℝ)) := by
        apply Finset.prod_le_prod
        · intro f _
          exact (Real.rpow_pos_of_pos (by linarith [hc f]) _).le
        · intro f _
          exact face_factor_le_exp k (c f) (hc f) (hcle f)
      _ = (Real.exp (k : ℝ)) ^ Fintype.card Face *
            B ^ (∑ f : Face, (-c f + (1 / 2 : ℝ))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
        rw [← Real.rpow_sum_of_pos hBpos]
        simp only [Finset.card_univ]
  have hconst :
      (∑ _f : Face, (1 / 2 : ℝ)) = (Fintype.card Face : ℝ) / 2 := by
    simp [nsmul_eq_mul, div_eq_mul_inv]
  have hsumexp :
      (∑ f : Face, (-c f + (1 / 2 : ℝ))) =
        -(k : ℝ) / 2 + (Fintype.card Face : ℝ) / 2 := by
    calc
      (∑ f : Face, (-c f + (1 / 2 : ℝ))) =
          -(∑ f : Face, c f) + ∑ _f : Face, (1 / 2 : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
      _ = -(k : ℝ) / 2 + (Fintype.card Face : ℝ) / 2 := by
        rw [hsum, hconst]
        ring
  have hexp :
      (Real.exp (k : ℝ)) ^ Fintype.card Face =
        (Real.exp (Fintype.card Face : ℝ)) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    ring
  simpa only [B, hsumexp, hexp] using hprod

end
end GinibreProducts.Tails
