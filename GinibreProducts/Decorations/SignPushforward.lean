import GinibreProducts.Decorations.GraphWeights
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Summing actual finite end choices by their first directions

The end-chain colors are retained in the left side of the main identity.
Their weighted pushforward to the two possible first directions gives the
right side, with the corner interaction unchanged.
-/

set_option autoImplicit false
open scoped BigOperators
universe u v w

namespace GinibreProducts.Decorations
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The total actual end-chain mass in one specified first direction. -/
def directionEndMass (K c : ℕ) (b : Bool) : ℝ :=
  if b then decreasingEndMass K c else increasingEndMass K c

theorem directionEndMass_eq_sum (K c : ℕ) (b : Bool) :
    directionEndMass K c b =
      ∑ e : EndChainData K c,
        if endChainIsDecreasing e = b then endChainWeight K c e else 0 := by
  have h := endChainWeight_direction_sum K c
    (fun a => if a = b then 1 else 0)
  cases b <;> simpa [directionEndMass, mul_ite] using h.symm

private theorem product_fiber_indicator
    {Slot : Type u} {A : Type v} {B : Type w}
    [Fintype Slot] [DecidableEq B] (φ : A → B) (w : A → ℝ)
    (x : Slot → A) (s : Slot → B) :
    (∏ d : Slot, if φ (x d) = s d then w (x d) else 0) =
      if (fun d => φ (x d)) = s then ∏ d : Slot, w (x d) else 0 := by
  classical
  by_cases h : (fun d => φ (x d)) = s
  · rw [if_pos h]
    apply Finset.prod_congr rfl
    intro d hd
    exact if_pos (congrFun h d)
  · rw [if_neg h]
    obtain ⟨d, hd⟩ : ∃ d, φ (x d) ≠ s d := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ d) (if_neg hd)

/-- Weighted pushforward commutes with finite independent products, even
when some target fibers are empty. The test function may couple all slots. -/
theorem finiteFunction_weighted_pushforward
    {Slot : Type u} {A : Type v} {B : Type w}
    [Fintype Slot] [Fintype A] [Fintype B] [DecidableEq B]
    (φ : A → B) (w : A → ℝ) (m : B → ℝ)
    (hm : ∀ b, (∑ a : A, if φ a = b then w a else 0) = m b)
    (F : (Slot → B) → ℝ) :
    (∑ x : Slot → A, (∏ d : Slot, w (x d)) * F (fun d => φ (x d))) =
      ∑ s : Slot → B, (∏ d : Slot, m (s d)) * F s := by
  classical
  symm
  calc
    _ = ∑ s : Slot → B,
        (∑ x : Slot → A,
          ∏ d : Slot, if φ (x d) = s d then w (x d) else 0) * F s := by
      apply Finset.sum_congr rfl
      intro s hs
      congr 1
      rw [← Fintype.prod_sum
        (fun (d : Slot) (a : A) => if φ a = s d then w a else 0)]
      apply Finset.prod_congr rfl
      intro d hd
      exact (hm (s d)).symm
    _ = ∑ s : Slot → B, ∑ x : Slot → A,
        (∏ d : Slot, if φ (x d) = s d then w (x d) else 0) * F s := by
      simp_rw [Finset.sum_mul]
    _ = ∑ x : Slot → A, ∑ s : Slot → B,
        (∏ d : Slot, if φ (x d) = s d then w (x d) else 0) * F s := by
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      simp_rw [product_fiber_indicator]
      simp [ite_mul]

/-- The literal corner weight after summing actual end choices at each
slot, conditional on its first direction. -/
def localSignWeight {Slot : Type*} [Fintype Slot]
    (K c : ℕ) (next : Equiv.Perm Slot) (sign : Slot → Bool) : ℝ :=
  (∏ d : Slot, directionEndMass K c (sign d)) *
    ∏ d : Slot, retainedCornerFactor K c (sign d) (sign (next d))

/-- Push the genuine finite end data to its first-step signs. This is an
identity of the actual local mass, with no replacement or assumed model. -/
theorem localColorMass_eq_sum_signs {Slot : Type*} [Fintype Slot]
    (K c : ℕ) (next : Equiv.Perm Slot) :
    localColorMass K c next =
      ∑ sign : Slot → Bool, localSignWeight K c next sign := by
  classical
  unfold localColorMass localColorWeight localSignWeight
  exact finiteFunction_weighted_pushforward endChainIsDecreasing
    (endChainWeight K c) (directionEndMass K c)
    (fun b => (directionEndMass_eq_sum K c b).symm)
    (fun sign => ∏ d : Slot,
      retainedCornerFactor K c (sign d) (sign (next d)))

end
end GinibreProducts.Decorations
