import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.WithTopBot
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.WithBot

set_option autoImplicit false

namespace GinibreProducts.Probability
noncomputable section

/-! # Perfect matchings and transport

The outer-pair constructions are adapted from
`GaussianIRMFormalization/WickMatching.lean` and `Source2407.lean`.
-/
/-- A perfect matching represented by a fixed-point-free involution.
Adapted from the certified GaussianIRM formalization (Source2407.lean). -/
structure PerfectMatching (Slot : Type*) where
  partner : Slot → Slot
  involutive : Function.Involutive partner
  no_fixed : ∀ u, partner u ≠ u

namespace WickMatching

@[ext] theorem perfectMatching_ext {S : Type*} {M N : PerfectMatching S}
    (h : ∀ x, M.partner x = N.partner x) : M = N := by
  cases M
  cases N
  congr
  exact funext h

end WickMatching

instance perfectMatchingFinite (Slot : Type*) [Finite Slot] :
    Finite (PerfectMatching Slot) :=
  Finite.of_injective (fun M : PerfectMatching Slot => M.partner)
    (fun _ _ h => WickMatching.perfectMatching_ext (congrFun h))

noncomputable instance perfectMatchingFintype (Slot : Type*) [Fintype Slot] :
    Fintype (PerfectMatching Slot) :=
  Fintype.ofFinite (PerfectMatching Slot)

namespace WickMatching

/-! ## Transport of perfect matchings -/

/-- Conjugate a matching by an equivalence of its slot types. -/
def transportMatching {S T : Type*} (e : S ≃ T)
    (M : PerfectMatching S) : PerfectMatching T where
  partner y := e (M.partner (e.symm y))
  involutive y := by
    dsimp
    rw [e.symm_apply_apply, M.involutive, e.apply_symm_apply]
  no_fixed y := by
    intro h
    apply M.no_fixed (e.symm y)
    apply e.injective
    simpa using h

@[simp] theorem transportMatching_partner {S T : Type*} (e : S ≃ T)
    (M : PerfectMatching S) (y : T) :
    (transportMatching e M).partner y = e (M.partner (e.symm y)) := rfl

@[simp] theorem transportMatching_apply_image {S T : Type*} (e : S ≃ T)
    (M : PerfectMatching S) (x : S) :
    (transportMatching e M).partner (e x) = e (M.partner x) := by
  simp [transportMatching]

theorem transportMatching_trans {S T U : Type*} (e : S ≃ T) (d : T ≃ U)
    (M : PerfectMatching S) :
    transportMatching d (transportMatching e M) =
      transportMatching (e.trans d) M := by
  ext x
  simp [transportMatching]

@[simp] theorem transportMatching_symm_transport {S T : Type*} (e : S ≃ T)
    (M : PerfectMatching S) :
    transportMatching e.symm (transportMatching e M) = M := by
  ext x
  simp [transportMatching]

@[simp] theorem transportMatching_transport_symm {S T : Type*} (e : S ≃ T)
    (M : PerfectMatching T) :
    transportMatching e (transportMatching e.symm M) = M := by
  ext x
  simp [transportMatching]

/-- Perfect matchings are invariant under relabelling. -/
def perfectMatchingCongr {S T : Type*} (e : S ≃ T) :
    PerfectMatching S ≃ PerfectMatching T where
  toFun := transportMatching e
  invFun := transportMatching e.symm
  left_inv := transportMatching_symm_transport e
  right_inv := transportMatching_transport_symm e

/-! ## Adding and removing one distinguished pair -/

/-- Adjoin the distinguished pair `none ↔ some none`; all old slots are
embedded as `some (some x)`. -/
def addOuterPair {S : Type*} (M : PerfectMatching S) :
    PerfectMatching (Option (Option S)) where
  partner
    | none => some none
    | some none => none
    | some (some x) => some (some (M.partner x))
  involutive x := by
    rcases x with _ | (_ | x)
    · rfl
    · rfl
    · exact congrArg (fun y => some (some y)) (M.involutive x)
  no_fixed x := by
    rcases x with _ | (_ | x)
    · simp
    · simp
    · simpa using M.no_fixed x

@[simp] theorem addOuterPair_none {S : Type*} (M : PerfectMatching S) :
    (addOuterPair M).partner none = some none := rfl

@[simp] theorem addOuterPair_some_none {S : Type*} (M : PerfectMatching S) :
    (addOuterPair M).partner (some none) = none := rfl

@[simp] theorem addOuterPair_some_some {S : Type*} (M : PerfectMatching S)
    (x : S) :
    (addOuterPair M).partner (some (some x)) =
      some (some (M.partner x)) := rfl

/-- Matchings for which the two outer `Option` slots form a pair. -/
abbrev AnchoredMatching (S : Type*) :=
  {M : PerfectMatching (Option (Option S)) // M.partner none = some none}

def addOuterPairAnchored {S : Type*} (M : PerfectMatching S) :
    AnchoredMatching S := ⟨addOuterPair M, rfl⟩

theorem anchored_partner_some_none {S : Type*} (K : AnchoredMatching S) :
    K.1.partner (some none) = none := by
  have h := K.1.involutive none
  rw [K.2] at h
  exact h

private theorem anchored_partner_residual_exists {S : Type*}
    (K : AnchoredMatching S) (x : S) :
    ∃ y : S, K.1.partner (some (some x)) = some (some y) := by
  have hinj := K.1.involutive.injective
  rcases h : K.1.partner (some (some x)) with _ | (_ | y)
  · exact False.elim (by simpa using hinj (h.trans (anchored_partner_some_none K).symm))
  · exact False.elim (by simpa using hinj (h.trans K.2.symm))
  · exact ⟨y, rfl⟩

/-- Partner map induced on the residual slots. -/
def residualPartner {S : Type*} (K : AnchoredMatching S) (x : S) : S :=
  Classical.choose (anchored_partner_residual_exists K x)

theorem residualPartner_spec {S : Type*} (K : AnchoredMatching S) (x : S) :
    K.1.partner (some (some x)) = some (some (residualPartner K x)) :=
  Classical.choose_spec (anchored_partner_residual_exists K x)

/-- Delete the distinguished pair from an anchored matching. -/
def removeOuterPair {S : Type*} (K : AnchoredMatching S) : PerfectMatching S where
  partner := residualPartner K
  involutive x := by
    apply Option.some.inj
    apply Option.some.inj
    rw [← residualPartner_spec K (residualPartner K x), ← residualPartner_spec K x,
      K.1.involutive]
  no_fixed x := by
    intro hx
    apply K.1.no_fixed (some (some x))
    rw [residualPartner_spec K x, hx]

@[simp] theorem removeOuterPair_addOuterPair {S : Type*}
    (M : PerfectMatching S) :
    removeOuterPair (addOuterPairAnchored M) = M := by
  ext x
  have h := residualPartner_spec (addOuterPairAnchored M) x
  exact (Option.some.inj (Option.some.inj h)).symm

@[simp] theorem addOuterPair_removeOuterPair {S : Type*}
    (K : AnchoredMatching S) :
    addOuterPairAnchored (removeOuterPair K) = K := by
  apply Subtype.ext
  apply perfectMatching_ext
  intro z
  rcases z with _ | (_ | x)
  · exact K.2.symm
  · exact (anchored_partner_some_none K).symm
  · exact (residualPartner_spec K x).symm

/-- An anchored matching is exactly a matching on the residual slots. -/
def anchoredMatchingEquiv (S : Type*) :
    PerfectMatching S ≃ AnchoredMatching S where
  toFun := addOuterPairAnchored
  invFun := removeOuterPair
  left_inv := removeOuterPair_addOuterPair
  right_inv := addOuterPair_removeOuterPair

def emptyMatching : PerfectMatching (Fin 0) where
  partner x := Fin.elim0 x
  involutive x := Fin.elim0 x
  no_fixed x := Fin.elim0 x

end WickMatching
end
end GinibreProducts.Probability
