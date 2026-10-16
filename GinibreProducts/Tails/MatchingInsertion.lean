import GinibreProducts.Probability.WickMatching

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
    ∃ y : Option S, M.partner none = some y := by
  cases h : M.partner none with
  | none => exact False.elim (M.no_fixed none h)
  | some y => exact ⟨y, rfl⟩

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
  apply Equiv.swap_apply_of_ne_of_ne <;> simp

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
    (M : PerfectMatching (Option (Option S))) : AnchoredMatching S := by
  let y := outerPartner M
  refine ⟨transportMatching (outerSwap y) M, ?_⟩
  calc
    (transportMatching (outerSwap y) M).partner none =
        outerSwap y (M.partner ((outerSwap y).symm none)) := rfl
    _ = outerSwap y (M.partner none) := by
      rw [outerSwap_symm, outerSwap_none]
    _ = outerSwap y (some y) := by rw [outerPartner_spec]
    _ = some none := outerSwap_some_y y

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
  calc
    (joinMatching p).partner none =
        outerSwap p.1 ((addOuterPair p.2).partner
          ((outerSwap p.1).symm none)) := rfl
    _ = outerSwap p.1 (some none) := by
      rw [outerSwap_symm, outerSwap_none, addOuterPair_none]
    _ = some p.1 := outerSwap_some_none p.1

@[simp] theorem outerPartner_joinMatching {S : Type*}
    (p : Option S × PerfectMatching S) :
    outerPartner (joinMatching p) = p.1 := by
  have h := outerPartner_spec (joinMatching p)
  rw [joinMatching_partner_none] at h
  exact Option.some.inj h.symm

@[simp] theorem normalizeMatching_joinMatching {S : Type*}
    (p : Option S × PerfectMatching S) :
    normalizeMatching (joinMatching p) = addOuterPairAnchored p.2 := by
  apply Subtype.ext
  change transportMatching (outerSwap (outerPartner (joinMatching p)))
      (joinMatching p) = addOuterPair p.2
  rw [outerPartner_joinMatching]
  change transportMatching (outerSwap p.1)
      (transportMatching (outerSwap p.1) (addOuterPair p.2)) =
        addOuterPair p.2
  simpa only [outerSwap_symm] using
    (transportMatching_symm_transport (outerSwap p.1) (addOuterPair p.2))

@[simp] theorem splitMatching_joinMatching {S : Type*}
    (p : Option S × PerfectMatching S) :
    splitMatching (joinMatching p) = p := by
  rcases p with ⟨y, M⟩
  simp [splitMatching]

@[simp] theorem joinMatching_splitMatching {S : Type*}
    (M : PerfectMatching (Option (Option S))) :
    joinMatching (splitMatching M) = M := by
  let y := outerPartner M
  let A := normalizeMatching M
  change transportMatching (outerSwap y)
      (addOuterPair (removeOuterPair A)) = M
  have hA : addOuterPair (removeOuterPair A) = A.1 :=
    congrArg Subtype.val (addOuterPair_removeOuterPair A)
  rw [hA]
  change transportMatching (outerSwap y)
    (transportMatching (outerSwap y) M) = M
  simpa only [outerSwap_symm] using
    (transportMatching_symm_transport (outerSwap y) M)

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
  left_inv p := by
    rcases p with ⟨y, M⟩
    cases y <;> rfl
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
  calc
    Fintype.card (PerfectMatching (Option (Option S))) =
        Fintype.card (PerfectMatching S ⊕
          (PerfectMatching S × S)) :=
      Fintype.card_congr (matchingInsertionEquiv S)
    _ = Fintype.card (PerfectMatching S) * (Fintype.card S + 1) := by
      simp [Fintype.card_sum, Fintype.card_prod, Nat.mul_add, Nat.add_comm]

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
  have h := (insertAt M x).involutive none
  rwa [insertAt_partner_none] at h

@[simp] theorem insertAt_partner_some_none {S : Type*}
    (M : PerfectMatching S) (x : S) :
    (insertAt M x).partner (some none) =
      some (some (M.partner x)) := by
  have hfixed :
      outerSwap (some x) (some (some (M.partner x))) =
        some (some (M.partner x)) := by
    classical
    unfold outerSwap
    apply Equiv.swap_apply_of_ne_of_ne
    · simpa using M.no_fixed x
    · simp
  calc
    (insertAt M x).partner (some none) =
        outerSwap (some x) ((addOuterPair M).partner
          ((outerSwap (some x)).symm (some none))) := rfl
    _ = outerSwap (some x)
          ((addOuterPair M).partner (some (some x))) := by
      rw [outerSwap_symm, outerSwap_some_none]
    _ = outerSwap (some x) (some (some (M.partner x))) := rfl
    _ = some (some (M.partner x)) := hfixed

@[simp] theorem insertAt_partner_old_mate {S : Type*}
    (M : PerfectMatching S) (x : S) :
    (insertAt M x).partner (some (some (M.partner x))) = some none := by
  have h := (insertAt M x).involutive (some none)
  rwa [insertAt_partner_some_none] at h

/-- All old pairs other than the opened pair retain their endpoints. -/
theorem insertAt_partner_unchanged {S : Type*}
    (M : PerfectMatching S) (x z : S)
    (hzx : z ≠ x) (hzm : z ≠ M.partner x) :
    (insertAt M x).partner (some (some z)) =
      some (some (M.partner z)) := by
  have hmzx : M.partner z ≠ x := by
    intro h
    apply hzm
    calc
      z = M.partner (M.partner z) := (M.involutive z).symm
      _ = M.partner x := congrArg M.partner h
  have hfixz : outerSwap (some x) (some (some z)) = some (some z) := by
    classical
    unfold outerSwap
    apply Equiv.swap_apply_of_ne_of_ne
    · simpa using hzx
    · simp
  have hfixm :
      outerSwap (some x) (some (some (M.partner z))) =
        some (some (M.partner z)) := by
    classical
    unfold outerSwap
    apply Equiv.swap_apply_of_ne_of_ne
    · simpa using hmzx
    · simp
  calc
    (insertAt M x).partner (some (some z)) =
        outerSwap (some x) ((addOuterPair M).partner
          ((outerSwap (some x)).symm (some (some z)))) := rfl
    _ = outerSwap (some x) ((addOuterPair M).partner
          (some (some z))) := by rw [outerSwap_symm, hfixz]
    _ = outerSwap (some x) (some (some (M.partner z))) := rfl
    _ = some (some (M.partner z)) := hfixm

@[simp] theorem addPair_partner_none {S : Type*}
    (M : PerfectMatching S) :
    (addPair M).partner none = some none :=
  joinMatching_partner_none (none, M)

@[simp] theorem addPair_eq_addOuterPair {S : Type*}
    (M : PerfectMatching S) : addPair M = addOuterPair M := by
  classical
  apply perfectMatching_ext
  intro z
  change outerSwap none ((addOuterPair M).partner
      ((outerSwap none).symm z)) = (addOuterPair M).partner z
  simp [outerSwap]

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
    (matchingInsertionEquiv S).symm (Sum.inl M) = addPair M := by
  simpa only [matchingInsertionEquiv_addPair] using
    (matchingInsertionEquiv S).symm_apply_apply (addPair M)

@[simp] theorem matchingInsertionEquiv_symm_inr {S : Type*}
    (M : PerfectMatching S) (x : S) :
    (matchingInsertionEquiv S).symm (Sum.inr (M, x)) = insertAt M x := by
  simpa only [matchingInsertionEquiv_insertAt] using
    (matchingInsertionEquiv S).symm_apply_apply (insertAt M x)

end
end GinibreProducts.Tails
