import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators

/-! Exact finite expansion of regular and singular edge modes. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits
noncomputable section

variable {Edge R : Type*} [Fintype Edge] [DecidableEq Edge] [CommSemiring R]

/-- A regular-edge subset is equivalent to its Boolean membership function. -/
def regularSubsetEquiv : Finset Edge ≃ (Edge → Bool) where
  toFun J e := decide (e ∈ J)
  invFun r := Finset.univ.filter (fun e => r e = true)
  left_inv J := by ext e; simp
  right_inv r := by
    funext e
    cases hr : r e <;> simp [hr]

theorem sum_subtype_eq_sum_ite {A : Type*} [Fintype A]
    (p : A → Prop) [DecidablePred p] (f : A → R) :
    (∑ a : {a // p a}, f a.val) = ∑ a : A, if p a then f a else 0 := by
  classical
  calc
    _ = ∑ a ∈ Finset.univ.filter p, f a :=
      (Finset.sum_subtype (Finset.univ.filter p) (by simp) f).symm
    _ = _ := by rw [Finset.sum_filter]

/-- A direct edge is forced into the regular set. Every block edge
contributes its regular coefficient plus its singular coefficient. -/
theorem sum_allowed_regular_modes (mode : Edge → Bool) (a : Edge → Bool → R) :
    (∑ r : Edge → Bool, if ∀ e, mode e = true → r e = true then
        ∏ e, a e (r e) else 0) =
      ∏ e, (a e true + if mode e then 0 else a e false) := by
  classical
  calc
    _ = ∑ r : Edge → Bool,
        ∏ e, if mode e = true → r e = true then a e (r e) else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      exact Fintype.prod_ite_zero.symm
    _ = ∏ e, ∑ b : Bool, if mode e = true → b = true then a e b else 0 :=
      (Fintype.prod_sum (κ := fun _ : Edge => Bool)
        (fun (e : Edge) (b : Bool) =>
          if mode e = true → b = true then a e b else 0)).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro e _
      cases mode e <;> simp [Fintype.sum_bool]

/-- The exact finite rearrangement allows the decoration type to depend
on the direct mode. No sign, positivity, or asymptotic assumption is used. -/
theorem sum_admissible_regular_modes
    (D : (Edge → Bool) → Type*) [∀ mode, Fintype (D mode)]
    (a : ∀ mode, D mode → Edge → Bool → R) :
    (∑ r : Edge → Bool,
      ∑ mode : {mode : Edge → Bool // ∀ e, mode e = true → r e = true},
        ∑ δ : D mode.val, ∏ e, a mode.val δ e (r e)) =
      ∑ mode : Edge → Bool, ∑ δ : D mode,
        ∏ e, (a mode δ e true + if mode e then 0 else a mode δ e false) := by
  classical
  trans ∑ r : Edge → Bool, ∑ mode : Edge → Bool,
    if ∀ e, mode e = true → r e = true then
      ∑ δ : D mode, ∏ e, a mode δ e (r e) else 0
  · apply Finset.sum_congr rfl
    intro r _
    exact sum_subtype_eq_sum_ite
      (fun mode : Edge → Bool => ∀ e, mode e = true → r e = true)
      (fun mode => ∑ δ : D mode, ∏ e, a mode δ e (r e))
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro mode _
  calc
    _ = ∑ r : Edge → Bool, ∑ δ : D mode,
        if ∀ e, mode e = true → r e = true then ∏ e, a mode δ e (r e) else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      split_ifs <;> simp
    _ = ∑ δ : D mode, ∑ r : Edge → Bool,
        if ∀ e, mode e = true → r e = true then ∏ e, a mode δ e (r e) else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro δ _
      exact sum_allowed_regular_modes mode (a mode δ)

/-- The same identity with the actual regular-edge subsets as indices. -/
theorem sum_admissible_regular_subsets
    (D : (Edge → Bool) → Type*) [∀ mode, Fintype (D mode)]
    (a : ∀ mode, D mode → Edge → Bool → R) :
    (∑ J : Finset Edge,
      ∑ mode : {mode : Edge → Bool //
          ∀ e, mode e = true → decide (e ∈ J) = true},
        ∑ δ : D mode.val, ∏ e, a mode.val δ e (decide (e ∈ J))) =
      ∑ mode : Edge → Bool, ∑ δ : D mode,
        ∏ e, (a mode δ e true + if mode e then 0 else a mode δ e false) := by
  calc
    _ = ∑ r : Edge → Bool,
        ∑ mode : {mode : Edge → Bool // ∀ e, mode e = true → r e = true},
          ∑ δ : D mode.val, ∏ e, a mode.val δ e (r e) :=
      (regularSubsetEquiv.sum_comp _)
    _ = _ := sum_admissible_regular_modes D a

end
end GinibreProducts.Limits
