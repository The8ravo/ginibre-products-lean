import GinibreProducts.Probability.GaussianPolynomial
import Mathlib.Data.Fintype.WithTopBot
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.WithBot

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Probability
noncomputable section

/-! # Perfect matching expansion of Gaussian Wick sums

The matching decomposition and weight recurrence are adapted from
`GaussianIRMFormalization/WickMatching.lean` and `Source2407.lean`, a
previously certified project using the same mathlib snapshot. The proofs
are independent of matrix-entry assumptions: any symmetric complex
covariance kernel is supported.
-/
/-- A perfect matching represented by a fixed-point-free involution.
Adapted from the certified GaussianIRM formalization (Source2407.lean). -/
structure PerfectMatching (Slot : Type*) where
  partner : Slot → Slot
  involutive : Function.Involutive partner
  no_fixed : ∀ u, partner u ≠ u

instance perfectMatchingFinite (Slot : Type*) [Finite Slot] :
    Finite (PerfectMatching Slot) := by
  apply Finite.of_injective (fun M : PerfectMatching Slot => M.partner)
  intro M N h
  cases M with
  | mk partnerM involutiveM noFixedM =>
      cases N with
      | mk partnerN involutiveN noFixedN =>
          dsimp at h
          subst partnerN
          rfl

noncomputable instance perfectMatchingFintype (Slot : Type*) [Fintype Slot] :
    Fintype (PerfectMatching Slot) :=
  Fintype.ofFinite (PerfectMatching Slot)

namespace WickMatching

universe u

/-! ## Transport of perfect matchings -/

@[ext] theorem perfectMatching_ext {S : Type*} {M N : PerfectMatching S}
    (h : ∀ x, M.partner x = N.partner x) : M = N := by
  cases M with
  | mk partnerM involutiveM noFixedM =>
      cases N with
      | mk partnerN involutiveN noFixedN =>
          congr
          funext x
          exact h x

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
  cases h : K.1.partner (some (some x)) with
  | none =>
      have hbad : (some (some x) : Option (Option S)) = some none := by
        calc
          some (some x) = K.1.partner (K.1.partner (some (some x))) :=
            (K.1.involutive _).symm
          _ = K.1.partner none := congrArg K.1.partner h
          _ = some none := K.2
      simp at hbad
  | some z =>
      cases z with
      | none =>
          have hbad : (some (some x) : Option (Option S)) = none := by
            calc
              some (some x) = K.1.partner (K.1.partner (some (some x))) :=
                (K.1.involutive _).symm
              _ = K.1.partner (some none) := congrArg K.1.partner h
              _ = none := anchored_partner_some_none K
          simp at hbad
      | some y => exact ⟨y, rfl⟩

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
    have hx := residualPartner_spec K x
    have hy := residualPartner_spec K (residualPartner K x)
    have hxy : (some (some x) : Option (Option S)) =
        some (some (residualPartner K (residualPartner K x))) := by
      calc
        some (some x) = K.1.partner (K.1.partner (some (some x))) :=
          (K.1.involutive _).symm
        _ = K.1.partner (some (some (residualPartner K x))) :=
          congrArg K.1.partner hx
        _ = some (some (residualPartner K (residualPartner K x))) := hy
    exact Option.some.inj (Option.some.inj hxy.symm)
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

/-! ## The explicit `Fin (n+2)` decomposition -/

/-- Remove the selected slot `r` from `Fin (n+1)`.  Its inverse sends `x` to
`swap 0 r x.succ`, exactly the enumeration used by `recursiveWickSum`. -/
def remainingSlotEquiv (n : ℕ) (r : Fin (n + 1)) :
    Fin (n + 1) ≃ Option (Fin n) :=
  (Equiv.swap 0 r).trans (finSuccEquiv n)

/-- First remove slot `0`, then remove its selected partner `r.succ`. -/
def slotDecompositionEquiv (n : ℕ) (r : Fin (n + 1)) :
    Fin (n + 2) ≃ Option (Option (Fin n)) :=
  (finSuccEquiv (n + 1)).trans
    (Equiv.optionCongr (remainingSlotEquiv n r))

@[simp] theorem remainingSlotEquiv_selected (n : ℕ) (r : Fin (n + 1)) :
    remainingSlotEquiv n r r = none := by
  simp [remainingSlotEquiv]

@[simp] theorem remainingSlotEquiv_symm_none (n : ℕ) (r : Fin (n + 1)) :
    (remainingSlotEquiv n r).symm none = r := by
  simp [remainingSlotEquiv]

@[simp] theorem remainingSlotEquiv_residual (n : ℕ) (r : Fin (n + 1))
    (x : Fin n) :
    remainingSlotEquiv n r (Equiv.swap 0 r x.succ) = some x := by
  simp [remainingSlotEquiv]

@[simp] theorem remainingSlotEquiv_symm_some (n : ℕ) (r : Fin (n + 1))
    (x : Fin n) :
    (remainingSlotEquiv n r).symm (some x) = Equiv.swap 0 r x.succ := by
  apply (remainingSlotEquiv n r).injective
  simp

@[simp] theorem slotDecompositionEquiv_zero (n : ℕ) (r : Fin (n + 1)) :
    slotDecompositionEquiv n r 0 = none := by
  simp [slotDecompositionEquiv]

@[simp] theorem slotDecompositionEquiv_symm_none (n : ℕ)
    (r : Fin (n + 1)) :
    (slotDecompositionEquiv n r).symm none = 0 := by
  change (finSuccEquiv (n + 1)).symm none = 0
  exact finSuccEquiv_symm_none

@[simp] theorem slotDecompositionEquiv_partner (n : ℕ)
    (r : Fin (n + 1)) :
    slotDecompositionEquiv n r r.succ = some none := by
  simp [slotDecompositionEquiv]

@[simp] theorem slotDecompositionEquiv_symm_partner (n : ℕ)
    (r : Fin (n + 1)) :
    (slotDecompositionEquiv n r).symm (some none) = r.succ := by
  apply (slotDecompositionEquiv n r).injective
  simp

@[simp] theorem slotDecompositionEquiv_residual (n : ℕ)
    (r : Fin (n + 1)) (x : Fin n) :
    slotDecompositionEquiv n r
        (Fin.succ (Equiv.swap 0 r x.succ)) = some (some x) := by
  simp [slotDecompositionEquiv]

@[simp] theorem slotDecompositionEquiv_symm_residual (n : ℕ)
    (r : Fin (n + 1)) (x : Fin n) :
    (slotDecompositionEquiv n r).symm (some (some x)) =
      Fin.succ (Equiv.swap 0 r x.succ) := by
  apply (slotDecompositionEquiv n r).injective
  simp

/-- The partner of zero, viewed in `Fin (n+1)`. -/
def zeroPartnerIndex (n : ℕ) (M : PerfectMatching (Fin (n + 2))) :
    Fin (n + 1) :=
  (M.partner 0).pred (M.no_fixed 0)

@[simp] theorem zeroPartnerIndex_succ (n : ℕ)
    (M : PerfectMatching (Fin (n + 2))) :
    (zeroPartnerIndex n M).succ = M.partner 0 := by
  exact Fin.succ_pred _ _

/-- Relabel a matching so that zero and its partner become the two outer
`Option` slots. -/
def decomposeAnchored (n : ℕ) (M : PerfectMatching (Fin (n + 2))) :
    AnchoredMatching (Fin n) := by
  let r := zeroPartnerIndex n M
  let K := transportMatching (slotDecompositionEquiv n r) M
  refine ⟨K, ?_⟩
  change slotDecompositionEquiv n r
      (M.partner ((slotDecompositionEquiv n r).symm none)) = some none
  rw [slotDecompositionEquiv_symm_none, ← zeroPartnerIndex_succ]
  exact slotDecompositionEquiv_partner n r

/-- Split a matching into the partner `r.succ` of zero and the residual
matching in precisely the recursive Wick labelling. -/
def decomposeMatching (n : ℕ) (M : PerfectMatching (Fin (n + 2))) :
    Fin (n + 1) × PerfectMatching (Fin n) :=
  (zeroPartnerIndex n M, removeOuterPair (decomposeAnchored n M))

/-- Insert the distinguished pair and undo the slot decomposition. -/
def recomposeMatching (n : ℕ)
    (p : Fin (n + 1) × PerfectMatching (Fin n)) :
    PerfectMatching (Fin (n + 2)) :=
  transportMatching (slotDecompositionEquiv n p.1).symm
    (addOuterPair p.2)

@[simp] theorem recomposeMatching_partner_zero (n : ℕ)
    (r : Fin (n + 1)) (M : PerfectMatching (Fin n)) :
    (recomposeMatching n (r, M)).partner 0 = r.succ := by
  simp [recomposeMatching, transportMatching]

@[simp] theorem zeroPartnerIndex_recomposeMatching (n : ℕ)
    (r : Fin (n + 1)) (M : PerfectMatching (Fin n)) :
    zeroPartnerIndex n (recomposeMatching n (r, M)) = r := by
  apply Fin.succ_injective
  simp

private theorem decomposeAnchored_recomposeMatching (n : ℕ)
    (r : Fin (n + 1)) (M : PerfectMatching (Fin n)) :
    decomposeAnchored n (recomposeMatching n (r, M)) =
      addOuterPairAnchored M := by
  apply Subtype.ext
  change transportMatching
      (slotDecompositionEquiv n
        (zeroPartnerIndex n (recomposeMatching n (r, M))))
      (recomposeMatching n (r, M)) = addOuterPair M
  rw [zeroPartnerIndex_recomposeMatching]
  exact transportMatching_transport_symm _ _

@[simp] theorem decomposeMatching_recomposeMatching (n : ℕ)
    (p : Fin (n + 1) × PerfectMatching (Fin n)) :
    decomposeMatching n (recomposeMatching n p) = p := by
  rcases p with ⟨r, M⟩
  apply Prod.ext
  · simp [decomposeMatching]
  · simp [decomposeMatching, decomposeAnchored_recomposeMatching]

@[simp] theorem recomposeMatching_decomposeMatching (n : ℕ)
    (M : PerfectMatching (Fin (n + 2))) :
    recomposeMatching n (decomposeMatching n M) = M := by
  let A := decomposeAnchored n M
  have hA : addOuterPair (removeOuterPair A) = A.1 := by
    exact congrArg Subtype.val (addOuterPair_removeOuterPair A)
  unfold decomposeMatching recomposeMatching
  change transportMatching
      (slotDecompositionEquiv n (zeroPartnerIndex n M)).symm
      (addOuterPair (removeOuterPair A)) = M
  rw [hA]
  change transportMatching
      (slotDecompositionEquiv n (zeroPartnerIndex n M)).symm
      (transportMatching (slotDecompositionEquiv n (zeroPartnerIndex n M)) M) = M
  exact transportMatching_symm_transport _ _

/-- Explicit finite bijection used by the Wick recurrence. -/
def matchingDecompositionEquiv (n : ℕ) :
    PerfectMatching (Fin (n + 2)) ≃
      Fin (n + 1) × PerfectMatching (Fin n) where
  toFun := decomposeMatching n
  invFun := recomposeMatching n
  left_inv := recomposeMatching_decomposeMatching n
  right_inv := decomposeMatching_recomposeMatching n

/-! ## Ordered representatives and invariance under relabelling -/

section Weight

variable {A S T : Type*}
variable [Fintype S] [LinearOrder S]

/-- The smaller slot in each matched pair. -/
def matchingRepresentatives (M : PerfectMatching S) : Finset S :=
  Finset.univ.filter fun x => x < M.partner x

@[simp] theorem mem_matchingRepresentatives (M : PerfectMatching S) (x : S) :
    x ∈ matchingRepresentatives M ↔ x < M.partner x := by
  simp [matchingRepresentatives]

/-- Product with exactly one covariance factor from each matched pair. -/
def orderedMatchingWeight (covariance : A → A → ℂ) (f : S → A)
    (M : PerfectMatching S) : ℂ :=
  ∏ x : S, if x < M.partner x then covariance (f x) (f (M.partner x)) else 1

theorem orderedMatchingWeight_eq_representatives
    (covariance : A → A → ℂ) (f : S → A)
    (M : PerfectMatching S) :
    orderedMatchingWeight covariance f M =
      ∏ x ∈ matchingRepresentatives M,
        covariance (f x) (f (M.partner x)) := by
  classical
  simp [orderedMatchingWeight, matchingRepresentatives, Finset.prod_filter]

variable [Fintype T] [LinearOrder T]

/-- The smaller target endpoint of the image of a matched pair. -/
def transportedRepresentative (e : S ≃ T) (M : PerfectMatching S)
    (x : S) : T :=
  if e x < e (M.partner x) then e x else e (M.partner x)

omit [Fintype S] [LinearOrder S] in
theorem transportedRepresentative_mem (e : S ≃ T) (M : PerfectMatching S)
    (x : S) :
    transportedRepresentative e M x ∈
      matchingRepresentatives (transportMatching e M) := by
  classical
  by_cases h : e x < e (M.partner x)
  · simp [transportedRepresentative, h, matchingRepresentatives,
      transportMatching]
  · have hne : e (M.partner x) ≠ e x := by
      intro heq
      exact M.no_fixed x (e.injective heq)
    have hrev : e (M.partner x) < e x :=
      lt_of_le_of_ne (le_of_not_gt h) hne
    rw [mem_matchingRepresentatives]
    rw [show transportedRepresentative e M x = e (M.partner x) by
      simp [transportedRepresentative, h]]
    rw [transportMatching_apply_image, M.involutive]
    exact hrev

omit [Fintype S] [LinearOrder S] [Fintype T] in
theorem transportedRepresentative_factor
    (covariance : A → A → ℂ)
    (hsymm : ∀ a b, covariance a b = covariance b a)
    (f : T → A) (e : S ≃ T) (M : PerfectMatching S) (x : S) :
    covariance (f (transportedRepresentative e M x))
        (f ((transportMatching e M).partner
          (transportedRepresentative e M x))) =
      covariance (f (e x)) (f (e (M.partner x))) := by
  classical
  by_cases h : e x < e (M.partner x)
  · simp [transportedRepresentative, h, transportMatching]
  · rw [show transportedRepresentative e M x = e (M.partner x) by
      simp [transportedRepresentative, h]]
    rw [transportMatching_apply_image, M.involutive]
    exact hsymm _ _

omit [Fintype T] in
theorem transportedRepresentative_injective_on
    (e : S ≃ T) (M : PerfectMatching S) :
    Set.InjOn (transportedRepresentative e M)
      (matchingRepresentatives M) := by
  classical
  intro x hx y hy hxy
  have hxlt : x < M.partner x := (mem_matchingRepresentatives M x).mp hx
  have hylt : y < M.partner y := (mem_matchingRepresentatives M y).mp hy
  by_cases ex : e x < e (M.partner x)
  · by_cases ey : e y < e (M.partner y)
    · simp only [transportedRepresentative, if_pos ex, if_pos ey] at hxy
      exact e.injective hxy
    · simp only [transportedRepresentative, if_pos ex, if_neg ey] at hxy
      have hxm : x = M.partner y := e.injective hxy
      subst x
      rw [M.involutive] at hxlt
      exact (lt_asymm hylt hxlt).elim
  · by_cases ey : e y < e (M.partner y)
    · simp only [transportedRepresentative, if_neg ex, if_pos ey] at hxy
      have hmy : M.partner x = y := e.injective hxy
      subst y
      rw [M.involutive] at hylt
      exact (lt_asymm hxlt hylt).elim
    · simp only [transportedRepresentative, if_neg ex, if_neg ey] at hxy
      have hm : M.partner x = M.partner y := e.injective hxy
      calc
        x = M.partner (M.partner x) := (M.involutive x).symm
        _ = M.partner (M.partner y) := congrArg M.partner hm
        _ = y := M.involutive y

theorem transportedRepresentative_surjective_on
    (e : S ≃ T) (M : PerfectMatching S) :
    ∀ y ∈ matchingRepresentatives (transportMatching e M),
      ∃ x ∈ matchingRepresentatives M,
        transportedRepresentative e M x = y := by
  classical
  intro y hy
  let x := e.symm y
  have hylt : y < (transportMatching e M).partner y :=
    (mem_matchingRepresentatives (transportMatching e M) y).mp hy
  have he : e x < e (M.partner x) := by
    simpa [x, transportMatching] using hylt
  by_cases hx : x < M.partner x
  · refine ⟨x, (mem_matchingRepresentatives M x).2 hx, ?_⟩
    rw [show transportedRepresentative e M x = e x by
      simp [transportedRepresentative, he]]
    exact e.apply_symm_apply y
  · have hne : M.partner x ≠ x := M.no_fixed x
    have hrev : M.partner x < x :=
      lt_of_le_of_ne (le_of_not_gt hx) hne
    refine ⟨M.partner x, ?_, ?_⟩
    · apply (mem_matchingRepresentatives M _).2
      rw [M.involutive]
      exact hrev
    · have hnot : ¬ e (M.partner x) < e (M.partner (M.partner x)) := by
        rw [M.involutive]
        exact not_lt_of_ge (le_of_lt he)
      rw [show transportedRepresentative e M (M.partner x) =
          e (M.partner (M.partner x)) by
        simp [transportedRepresentative, hnot]]
      rw [M.involutive]
      exact e.apply_symm_apply y

/-- A symmetric covariance product over pairs does not depend on the labels
or on the ambient linear order. -/
theorem prod_representatives_transport
    (covariance : A → A → ℂ)
    (hsymm : ∀ a b, covariance a b = covariance b a)
    (f : T → A) (e : S ≃ T) (M : PerfectMatching S) :
    (∏ x ∈ matchingRepresentatives M,
        covariance (f (e x)) (f (e (M.partner x)))) =
      ∏ y ∈ matchingRepresentatives (transportMatching e M),
        covariance (f y) (f ((transportMatching e M).partner y)) := by
  classical
  apply Finset.prod_bij (fun x _ => transportedRepresentative e M x)
  · intro x _
    exact transportedRepresentative_mem e M x
  · intro x hx y hy hxy
    exact transportedRepresentative_injective_on e M hx hy hxy
  · intro y hy
    obtain ⟨x, hx, hxy⟩ :=
      transportedRepresentative_surjective_on e M y hy
    exact ⟨x, hx, hxy⟩
  · intro x _
    exact (transportedRepresentative_factor covariance hsymm f e M x).symm

/-- Ordered one-factor-per-pair weights are invariant under an arbitrary
finite relabelling when covariance is symmetric. -/
theorem orderedMatchingWeight_transport
    (covariance : A → A → ℂ)
    (hsymm : ∀ a b, covariance a b = covariance b a)
    (f : T → A) (e : S ≃ T) (M : PerfectMatching S) :
    orderedMatchingWeight covariance (fun x => f (e x)) M =
      orderedMatchingWeight covariance f (transportMatching e M) := by
  rw [orderedMatchingWeight_eq_representatives,
    orderedMatchingWeight_eq_representatives]
  exact prod_representatives_transport covariance hsymm f e M

end Weight

/-! ## Weight recurrence under the explicit decomposition -/

def orderedSlotDecompositionEquiv (n : ℕ) (r : Fin (n + 1)) :
    Fin (n + 2) ≃ WithBot (WithBot (Fin n)) :=
  slotDecompositionEquiv n r

private theorem prod_withBot {S M : Type*} [Fintype S] [CommMonoid M]
    (g : WithBot S → M) :
    (∏ x : WithBot S, g x) = g ⊥ * ∏ x : S, g (x : WithBot S) := by
  change (∏ x : Option S, g x) = _
  exact Fintype.prod_option g

@[simp] theorem addOuterPair_bot_withBot {S : Type*} (M : PerfectMatching S) :
    (addOuterPair M).partner (⊥ : WithBot (WithBot S)) =
      ((↑(⊥ : WithBot S)) : WithBot (WithBot S)) := rfl

@[simp] theorem addOuterPair_coe_bot_withBot {S : Type*}
    (M : PerfectMatching S) :
    (addOuterPair M).partner
        ((↑(⊥ : WithBot S)) : WithBot (WithBot S)) =
      (⊥ : WithBot (WithBot S)) := rfl

@[simp] theorem addOuterPair_coe_coe_withBot {S : Type*}
    (M : PerfectMatching S) (x : S) :
    (addOuterPair M).partner
        ((↑(↑x : WithBot S)) : WithBot (WithBot S)) =
      ((↑(↑(M.partner x) : WithBot S)) : WithBot (WithBot S)) := rfl

theorem orderedMatchingWeight_addOuterPair
    {A S : Type*} [Fintype S] [LinearOrder S]
    (covariance : A → A → ℂ)
    (g : WithBot (WithBot S) → A)
    (M : PerfectMatching S) :
    orderedMatchingWeight covariance g (addOuterPair M) =
      covariance (g (⊥ : WithBot (WithBot S)))
          (g ((↑(⊥ : WithBot S)) : WithBot (WithBot S))) *
        orderedMatchingWeight covariance
          (fun x : S =>
            g ((↑(↑x : WithBot S)) : WithBot (WithBot S))) M := by
  classical
  unfold orderedMatchingWeight
  rw [prod_withBot, prod_withBot]
  simp only [addOuterPair_bot_withBot, addOuterPair_coe_bot_withBot,
    addOuterPair_coe_coe_withBot]
  have hforward :
      (⊥ : WithBot (WithBot S)) <
        ((↑(⊥ : WithBot S)) : WithBot (WithBot S)) :=
    WithBot.bot_lt_coe _
  have hbackward :
      ¬ ((↑(⊥ : WithBot S)) : WithBot (WithBot S)) < ⊥ :=
    not_lt_bot
  rw [if_neg hbackward, if_pos hforward]
  simp only [one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro x _
  have hiff :
      (((↑(↑x : WithBot S)) : WithBot (WithBot S)) <
          ((↑(↑(M.partner x) : WithBot S)) : WithBot (WithBot S))) ↔
        x < M.partner x := by
    rw [WithBot.coe_lt_coe, WithBot.coe_lt_coe]
  by_cases hx : x < M.partner x
  · rw [if_pos hx, if_pos (hiff.mpr hx)]
  · rw [if_neg hx, if_neg (fun h => hx (hiff.mp h))]

theorem orderedMatchingWeight_recompose
    {A : Type*} (covariance : A → A → ℂ)
    (hsymm : ∀ a b, covariance a b = covariance b a)
    (n : ℕ) (f : Fin (n + 2) → A) (r : Fin (n + 1))
    (M : PerfectMatching (Fin n)) :
    orderedMatchingWeight covariance f (recomposeMatching n (r, M)) =
      covariance (f 0) (f r.succ) *
        orderedMatchingWeight covariance
          (fun x => f (Fin.succ (Equiv.swap 0 r x.succ))) M := by
  unfold recomposeMatching
  change orderedMatchingWeight covariance f
      (transportMatching (orderedSlotDecompositionEquiv n r).symm
        (addOuterPair M)) = _
  rw [← orderedMatchingWeight_transport covariance hsymm f
    (orderedSlotDecompositionEquiv n r).symm (addOuterPair M)]
  rw [orderedMatchingWeight_addOuterPair]
  have hzero :
      (orderedSlotDecompositionEquiv n r).symm
          (⊥ : WithBot (WithBot (Fin n))) = 0 := by
    change (slotDecompositionEquiv n r).symm none = 0
    exact slotDecompositionEquiv_symm_none n r
  have hpartner :
      (orderedSlotDecompositionEquiv n r).symm
          ((↑(⊥ : WithBot (Fin n))) : WithBot (WithBot (Fin n))) =
        r.succ := by
    change (slotDecompositionEquiv n r).symm (some none) = r.succ
    exact slotDecompositionEquiv_symm_partner n r
  have hresidual (x : Fin n) :
      (orderedSlotDecompositionEquiv n r).symm
          ((↑(↑x : WithBot (Fin n))) : WithBot (WithBot (Fin n))) =
        Fin.succ (Equiv.swap 0 r x.succ) := by
    change (slotDecompositionEquiv n r).symm (some (some x)) =
      Fin.succ (Equiv.swap 0 r x.succ)
    exact slotDecompositionEquiv_symm_residual n r x
  rw [hzero, hpartner]
  congr 1

/-! ## Recursive Wick sums as sums over perfect matchings -/

def emptyMatching : PerfectMatching (Fin 0) where
  partner x := Fin.elim0 x
  involutive x := Fin.elim0 x
  no_fixed x := Fin.elim0 x

/-- The recursive Wick enumeration is exactly the finite sum over perfect
matchings, with one ordered covariance factor for each pair. -/
theorem recursiveWickSum_eq_sum_perfectMatchings
    {A : Type*} (covariance : A → A → ℂ)
    (hsymm : ∀ a b, covariance a b = covariance b a) :
    ∀ (n : ℕ) (f : Fin n → A),
      recursiveWickSum covariance n f =
        ∑ M : PerfectMatching (Fin n),
          orderedMatchingWeight covariance f M
  | 0, f => by
      classical
      letI : Subsingleton (PerfectMatching (Fin 0)) :=
        ⟨fun M N => perfectMatching_ext fun x => Fin.elim0 x⟩
      rw [recursiveWickSum_zero,
        Fintype.sum_subsingleton _ emptyMatching]
      simp [orderedMatchingWeight]
  | 1, f => by
      classical
      rw [recursiveWickSum_one]
      symm
      apply Finset.sum_eq_zero
      intro M _
      exfalso
      exact M.no_fixed 0 (Subsingleton.elim _ _)
  | n + 2, f => by
      classical
      have hreindex :
          (∑ K : PerfectMatching (Fin (n + 2)),
              orderedMatchingWeight covariance f K) =
            ∑ p : Fin (n + 1) × PerfectMatching (Fin n),
              orderedMatchingWeight covariance f (recomposeMatching n p) := by
        exact Fintype.sum_equiv (matchingDecompositionEquiv n)
          (fun K => orderedMatchingWeight covariance f K)
          (fun p =>
            orderedMatchingWeight covariance f (recomposeMatching n p))
          (fun K => by
            change orderedMatchingWeight covariance f K =
              orderedMatchingWeight covariance f
                (recomposeMatching n (decomposeMatching n K))
            rw [recomposeMatching_decomposeMatching])
      rw [recursiveWickSum_add_two, hreindex, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro r _
      rw [recursiveWickSum_eq_sum_perfectMatchings covariance hsymm n]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro M _
      rw [orderedMatchingWeight_recompose covariance hsymm]


end WickMatching

open MeasureTheory ProbabilityTheory

/-- Wick's formula for an actual product Gaussian law, expressed as a finite
sum over fixed-point-free involutions with one covariance per pair. -/
theorem integral_finiteGaussianLinearForms_sum_perfectMatchings
    {Coord : Type*} [Fintype Coord] (n : ℕ)
    (f : Fin n → Coord → ℂ) :
    ∫ w : FiniteGaussianSample Coord,
        ∏ t : Fin n, finiteGaussianLinearForm (f t) w
        ∂finiteGaussianLaw Coord =
      ∑ M : PerfectMatching (Fin n),
        WickMatching.orderedMatchingWeight gaussianBilinearCovariance f M := by
  rw [integral_finiteGaussianLinearForms_wick]
  exact WickMatching.recursiveWickSum_eq_sum_perfectMatchings
    gaussianBilinearCovariance gaussianBilinearCovariance_swap n f

/-- The same perfect-matching expansion after identifying the covariance
of the coefficient vectors with a specified kernel on the slots. -/
theorem integral_finiteGaussianLinearForms_sum_perfectMatchings_of_covariance
    {Coord : Type*} [Fintype Coord] (n : ℕ)
    (f : Fin n → Coord → ℂ) (targetCov : Fin n → Fin n → ℂ)
    (hcov : ∀ u v,
      gaussianBilinearCovariance (f u) (f v) = targetCov u v) :
    ∫ w : FiniteGaussianSample Coord,
        ∏ t : Fin n, finiteGaussianLinearForm (f t) w
        ∂finiteGaussianLaw Coord =
      ∑ M : PerfectMatching (Fin n),
        WickMatching.orderedMatchingWeight targetCov id M := by
  rw [integral_finiteGaussianLinearForms_wick_of_covariance n f targetCov hcov]
  apply WickMatching.recursiveWickSum_eq_sum_perfectMatchings
  intro u v
  rw [← hcov u v, ← hcov v u]
  exact gaussianBilinearCovariance_swap (f u) (f v)

end
end GinibreProducts.Probability



