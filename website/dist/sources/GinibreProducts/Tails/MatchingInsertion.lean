import GinibreProducts.Probability.WickMatching
import Mathlib.Data.Fintype.Sum

set_option autoImplicit false

namespace GinibreProducts.Tails
noncomputable section

open Probability
open Probability.WickMatching

/-! # Inserting a pair into a perfect matching

The two fresh slots are `none` and `some none`.  An old slot `x` is
`some (some x)`.  A matching on the enlarged type either pairs the fresh
slots together, or connects `none` to a unique old slot `x`.  In the latter
case, switching the two crossing edges gives a matching on the old type.
The inverse switches the edge at `x` back.  This is an exact bijection;
`x` ranges over *oriented* endpoints of the old pairs.
-/

/-- The partner of the first new slot is necessarily a `some` value. -/
private theorem outerPartner_exists {S : Type*}
    (M : PerfectMatching (Option (Option S))) :
    ∃ y : Option S, M.partner none = some y :=
  Option.ne_none_iff_exists'.mp (M.no_fixed none)

/-- The partner of `none`, with the outer `some` constructor removed. -/
def outerPartner {S : Type*}
    (M : PerfectMatching (Option (Option S))) : Option S :=
  Classical.choose (outerPartner_exists M)

theorem outerPartner_spec {S : Type*}
    (M : PerfectMatching (Option (Option S))) :
    M.partner none = some (outerPartner M) :=
  Classical.choose_spec (outerPartner_exists M)

/-- Relabel the chosen partner of `none` as `some none`. -/
def outerSwap {S : Type*} (y : Option S) :
    Option (Option S) ≃ Option (Option S) :=
  by classical exact Equiv.swap (some y) (some none)

@[simp] theorem outerSwap_symm {S : Type*} (y : Option S) :
    (outerSwap y).symm = outerSwap y := by
  classical
  simp [outerSwap]

@[simp] theorem outerSwap_none {S : Type*} (y : Option S) :
    outerSwap y none = none := by
  classical
  simp [outerSwap, Equiv.swap_apply_def]

@[simp] theorem outerSwap_some_y {S : Type*} (y : Option S) :
    outerSwap y (some y) = some none := by
  classical
  exact Equiv.swap_apply_left _ _

@[simp] theorem outerSwap_some_none {S : Type*} (y : Option S) :
    outerSwap y (some none) = some y := by
  classical
  exact Equiv.swap_apply_right _ _

/-- After relabelling, the two outer slots form a pair. -/
def normalizeMatching {S : Type*}
    (M : PerfectMatching (Option (Option S))) : AnchoredMatching S :=
  ⟨transportMatching (outerSwap (outerPartner M)) M, by
    simp only [transportMatching_partner, outerSwap_symm, outerSwap_none,
      outerPartner_spec, outerSwap_some_y]⟩

/-- Delete the new edge after relabelling its second endpoint. -/
def splitMatching {S : Type*}
    (M : PerfectMatching (Option (Option S))) :
    Option S × PerfectMatching S :=
  (outerPartner M, removeOuterPair (normalizeMatching M))

/-- Add a fresh edge and relabel its endpoint to the requested location. -/
def joinMatching {S : Type*}
    (p : Option S × PerfectMatching S) :
    PerfectMatching (Option (Option S)) :=
  transportMatching (outerSwap p.1) (addOuterPair p.2)

@[simp] theorem joinMatching_partner_none {S : Type*}
    (p : Option S × PerfectMatching S) :
    (joinMatching p).partner none = some p.1 := by
  simp only [joinMatching, transportMatching_partner, outerSwap_symm, outerSwap_none,
    addOuterPair_none, outerSwap_some_none]

@[simp] theorem outerPartner_joinMatching {S : Type*}
    (p : Option S × PerfectMatching S) :
    outerPartner (joinMatching p) = p.1 := by
  simpa only [joinMatching_partner_none, Option.some.injEq] using
    (outerPartner_spec (joinMatching p)).symm

@[simp] theorem normalizeMatching_joinMatching {S : Type*}
    (p : Option S × PerfectMatching S) :
    normalizeMatching (joinMatching p) = addOuterPairAnchored p.2 := by
  apply Subtype.ext
  change transportMatching (outerSwap (outerPartner (joinMatching p))) (joinMatching p) = addOuterPair p.2
  rw [outerPartner_joinMatching]
  simpa only [joinMatching, outerSwap_symm] using
    transportMatching_symm_transport (outerSwap p.1) (addOuterPair p.2)

@[simp] theorem splitMatching_joinMatching {S : Type*}
    (p : Option S × PerfectMatching S) :
    splitMatching (joinMatching p) = p := by
  rcases p with ⟨y, M⟩
  simp [splitMatching]

@[simp] theorem joinMatching_splitMatching {S : Type*}
    (M : PerfectMatching (Option (Option S))) :
    joinMatching (splitMatching M) = M := by
  have h := congrArg Subtype.val (addOuterPair_removeOuterPair (normalizeMatching M))
  change addOuterPair (removeOuterPair (normalizeMatching M)) =
    transportMatching (outerSwap (outerPartner M)) M at h
  simpa only [splitMatching, joinMatching, h, outerSwap_symm] using
    transportMatching_symm_transport (outerSwap (outerPartner M)) M

/-- Every enlarged matching is one old matching together with the chosen
partner of the first new slot. -/
def matchingPairEquiv (S : Type*) :
    PerfectMatching (Option (Option S)) ≃
      Option S × PerfectMatching S where
  toFun := splitMatching
  invFun := joinMatching
  left_inv := joinMatching_splitMatching
  right_inv := splitMatching_joinMatching

/-- Put the case of a fresh pair in the left summand; in the right summand,
the old endpoint records one of the two insertion orders on its old pair. -/
def optionPairSumEquiv (S : Type*) :
    (Option S × PerfectMatching S) ≃
      PerfectMatching S ⊕ (PerfectMatching S × S) where
  toFun p := match p.1 with
    | none => Sum.inl p.2
    | some x => Sum.inr (p.2, x)
  invFun q := match q with
    | Sum.inl M => (none, M)
    | Sum.inr (M, x) => (some x, M)
  left_inv := by rintro ⟨_ | x, M⟩ <;> rfl
  right_inv q := by
    rcases q with M | ⟨M, x⟩ <;> rfl

/-- Exact insertion/deletion equivalence for two new slots. -/
def matchingInsertionEquiv (S : Type*) :
    PerfectMatching (Option (Option S)) ≃
      PerfectMatching S ⊕ (PerfectMatching S × S) :=
  (matchingPairEquiv S).trans (optionPairSumEquiv S)

/-- There is one unchanged insertion and one opened-edge insertion for
each old slot; the latter counts the two endpoints of every old pair. -/
theorem card_matchingInsertion (S : Type*) [Fintype S] :
    Fintype.card (PerfectMatching (Option (Option S))) =
      Fintype.card (PerfectMatching S) * (Fintype.card S + 1) := by
  simpa only [Fintype.card_sum, Fintype.card_prod, Nat.mul_add, Nat.mul_one, Nat.add_comm] using
    Fintype.card_congr (matchingInsertionEquiv S)

/-- Adding two slots multiplies the number of matchings by the number of
choices for the partner of the first new slot. -/
theorem card_matchings_add_two (n : ℕ) :
    Fintype.card (PerfectMatching (Fin (n + 2))) =
      Fintype.card (PerfectMatching (Fin n)) * (n + 1) := by
  let e : Fin (n + 2) ≃ Option (Option (Fin n)) :=
    (finSuccEquiv (n + 1)).trans (Equiv.optionCongr (finSuccEquiv n))
  rw [Fintype.card_congr (perfectMatchingCongr e), card_matchingInsertion, Fintype.card_fin]

/-- Insert an edge by opening the old pair at `x` and joining its two
endpoints to the two new slots. -/
def insertAt {S : Type*} (M : PerfectMatching S) (x : S) :
    PerfectMatching (Option (Option S)) :=
  joinMatching (some x, M)

/-- Adjoin an independent fresh pair. -/
def addPair {S : Type*} (M : PerfectMatching S) :
    PerfectMatching (Option (Option S)) :=
  joinMatching (none, M)

@[simp] theorem insertAt_partner_none {S : Type*}
    (M : PerfectMatching S) (x : S) :
    (insertAt M x).partner none = some (some x) :=
  joinMatching_partner_none (some x, M)

@[simp] theorem insertAt_partner_old_x {S : Type*}
    (M : PerfectMatching S) (x : S) :
    (insertAt M x).partner (some (some x)) = none := by
  simpa only [insertAt_partner_none] using (insertAt M x).involutive none

private theorem outerSwap_old_ne {S : Type*} (x z : S) (h : z ≠ x) :
    outerSwap (some x) (some (some z)) = some (some z) := by
  classical
  simp [outerSwap, Equiv.swap_apply_def, h]

@[simp] theorem insertAt_partner_some_none {S : Type*}
    (M : PerfectMatching S) (x : S) :
    (insertAt M x).partner (some none) =
      some (some (M.partner x)) := by
  simp only [insertAt, joinMatching, transportMatching_partner, outerSwap_symm,
    outerSwap_some_none, addOuterPair_some_some, outerSwap_old_ne _ _ (M.no_fixed x)]

@[simp] theorem insertAt_partner_old_mate {S : Type*}
    (M : PerfectMatching S) (x : S) :
    (insertAt M x).partner (some (some (M.partner x))) = some none := by
  simpa only [insertAt_partner_some_none] using (insertAt M x).involutive (some none)

/-- All old pairs other than the opened pair retain their endpoints. -/
theorem insertAt_partner_unchanged {S : Type*}
    (M : PerfectMatching S) (x z : S)
    (hzx : z ≠ x) (hzm : z ≠ M.partner x) :
    (insertAt M x).partner (some (some z)) =
      some (some (M.partner z)) := by
  have hmzx : M.partner z ≠ x := fun h =>
    hzm ((M.involutive z).symm.trans (congrArg M.partner h))
  simp only [insertAt, joinMatching, transportMatching_partner, outerSwap_symm,
    outerSwap_old_ne _ _ hzx, addOuterPair_some_some, outerSwap_old_ne _ _ hmzx]

@[simp] theorem addPair_partner_none {S : Type*}
    (M : PerfectMatching S) :
    (addPair M).partner none = some none :=
  joinMatching_partner_none (none, M)

@[simp] theorem addPair_eq_addOuterPair {S : Type*}
    (M : PerfectMatching S) : addPair M = addOuterPair M := by
  classical
  ext z
  simp [addPair, joinMatching, outerSwap]

@[simp] theorem matchingInsertionEquiv_addPair {S : Type*}
    (M : PerfectMatching S) :
    matchingInsertionEquiv S (addPair M) = Sum.inl M := by
  simp [matchingInsertionEquiv, addPair, optionPairSumEquiv,
    matchingPairEquiv, splitMatching]

@[simp] theorem matchingInsertionEquiv_insertAt {S : Type*}
    (M : PerfectMatching S) (x : S) :
    matchingInsertionEquiv S (insertAt M x) = Sum.inr (M, x) := by
  simp [matchingInsertionEquiv, insertAt, optionPairSumEquiv,
    matchingPairEquiv, splitMatching]

@[simp] theorem matchingInsertionEquiv_symm_inl {S : Type*}
    (M : PerfectMatching S) :
    (matchingInsertionEquiv S).symm (Sum.inl M) = addPair M :=
  (Equiv.symm_apply_eq _).2 (matchingInsertionEquiv_addPair M).symm

@[simp] theorem matchingInsertionEquiv_symm_inr {S : Type*}
    (M : PerfectMatching S) (x : S) :
    (matchingInsertionEquiv S).symm (Sum.inr (M, x)) = insertAt M x :=
  (Equiv.symm_apply_eq _).2 (matchingInsertionEquiv_insertAt M x).symm

end
end GinibreProducts.Tails
