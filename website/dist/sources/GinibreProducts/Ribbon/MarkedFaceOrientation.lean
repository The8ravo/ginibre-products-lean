import GinibreProducts.Ribbon.FaceOrientation

import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Nat.Init
import Mathlib.Data.Fintype.EquivFin
import Lean.Elab.Tactic.Omega

/-!
# Face directions fixed by the actual indexed flag marks

The two free face moves admit an endpoint two-colouring on every finite
flag map. Each actual face is then flipped independently so that its one
indexed raw flag mark has the start role. This constructs the orientation
without changing the raw map or assuming an orientation exists.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

namespace TwoFreeInvolutions

variable {α : Type*} (p q : Equiv.Perm α)
variable (hp : Function.Involutive p) (hq : Function.Involutive q)

include hp hq

private theorem rotation_reflection_rotation (x : α) :
    (p * q) (p ((p * q) x)) = p x := by
  change p (q (p (p (q x)))) = p x
  rw [hp (q x), hq x]

/-- An alternating word of odd length cannot fix a point. -/
theorem reflection_pow_ne (fp : ∀ x, p x ≠ x) (fq : ∀ x, q x ≠ x)
    (n : ℕ) (x : α) : p (((p * q) ^ n) x) ≠ x := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => simpa using fp x
  | one =>
      change p (p (q x)) ≠ x
      rw [hp (q x)]
      exact fq x
  | more n ih _ =>
      intro h
      apply ih ((p * q) x)
      have he : (p * q) ^ (n + 2) = (p * q) * ((p * q) ^ n * (p * q)) := by
        rw [pow_succ', pow_succ]
      have hh := congrArg (p * q) h
      rw [he] at hh
      change (p * q) (p ((p * q) (((p * q) ^ n) ((p * q) x)))) =
        (p * q) x at hh
      rw [rotation_reflection_rotation p q hp hq] at hh
      exact hh

/-- The two possible directions at a point lie in different rotation cycles. -/
theorem not_sameCycle_reflection [Finite α]
    (fp : ∀ x, p x ≠ x) (fq : ∀ x, q x ≠ x) (x : α) :
    ¬(p * q).SameCycle x (p x) := by
  intro h
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  apply reflection_pow_ne p q hp hq fp fq n x
  rw [hn, hp x]

/-- Two free involutions on a finite type admit a common two-coloring. -/
theorem exists_coloring [Finite α]
    (fp : ∀ x, p x ≠ x) (fq : ∀ x, q x ≠ x) :
    ∃ side : α → Bool, (∀ x, side (p x) = !side x) ∧
      (∀ x, side (q x) = !side x) := by
  classical
  let C := Quotient (Equiv.Perm.SameCycle.setoid (p * q))
  letI : Fintype C := Fintype.ofFinite C
  let g : α → Fin (Fintype.card C) :=
    fun x => Fintype.equivFin C (Quotient.mk _ x)
  have hg (x y : α) : g x = g y ↔ (p * q).SameCycle x y := by
    change Fintype.equivFin C (Quotient.mk _ x) =
      Fintype.equivFin C (Quotient.mk _ y) ↔ _
    rw [(Fintype.equivFin C).injective.eq_iff]
    exact ⟨Quotient.exact, fun h => Quotient.sound (s := Equiv.Perm.SameCycle.setoid (p * q)) h⟩
  have hne (x : α) : g x ≠ g (p x) := by
    intro h
    exact not_sameCycle_reflection p q hp hq fp fq x ((hg x (p x)).mp h)
  have hqp (x : α) : g (q x) = g (p x) := by
    apply (hg _ _).mpr
    apply Equiv.Perm.sameCycle_apply_left.mp
    have he : (p * q) (q x) = p x := by
      change p (q (q x)) = p x
      rw [hq x]
    simpa only [he] using (Equiv.Perm.SameCycle.refl (p * q) (p x))
  have hpq (x : α) : g (p (q x)) = g x := by
    apply (hg _ _).mpr
    change (p * q).SameCycle ((p * q) x) x
    exact Equiv.Perm.SameCycle.rfl.apply_left
  have hflip (x : α) : decide (g (p x) < g x) = !decide (g x < g (p x)) := by
    rw [← decide_not]
    apply decide_eq_decide.mpr
    have hval : (g x).val ≠ (g (p x)).val := fun h => hne x (Fin.ext h)
    omega
  refine ⟨fun x => decide (g x < g (p x)), ?_, ?_⟩
  · intro x
    dsimp only
    rw [hp x]
    exact hflip x
  · intro x
    dsimp only
    rw [hqp x, hpq x]
    exact hflip x
end TwoFreeInvolutions

namespace FlagMap

variable {α : Type*} (M : FlagMap α)

/-- A local direction can be chosen consistently around every vertex. -/
theorem exists_vertexParity [Finite α] :
    ∃ side : α → Bool, (∀ f, side (M.r1 f) = !side f) ∧
      (∀ f, side (M.r2 f) = !side f) :=
  TwoFreeInvolutions.exists_coloring M.r1 M.r2 M.involutive1 M.involutive2
    M.free1 M.free2

end FlagMap

end GinibreProducts.Ribbon

namespace GinibreProducts.Ribbon
noncomputable section

namespace FaceOrientation

section
variable {α : Type*} {M : FlagMap α}

/-- Reverse the endpoint roles on the selected face classes. -/
def changeFaces (O : FaceOrientation M) (choice : M.Face → Bool) : FaceOrientation M where
  endpoint f := Bool.xor (O.endpoint f) (choice (Quotient.mk M.faceSetoid f))
  along f := by
    have hf := Quotient.sound (M.faceSetoid.symm (M.face_r0 f))
    simp only [O.along, hf, Bool.not_xor]
  corner f := by
    have hf := Quotient.sound (M.faceSetoid.symm (M.face_r1 f))
    simp only [O.corner, hf, Bool.not_xor]

private theorem endpoint_difference_of_face (O Q : FaceOrientation M) {f g : α}
    (h : M.faceSetoid f g) :
    Bool.xor (O.endpoint f) (Q.endpoint f) =
      Bool.xor (O.endpoint g) (Q.endpoint g) := by
  let difference (x : α) := Bool.xor (O.endpoint x) (Q.endpoint x)
  refine Relation.EqvGen.eqvGen_le
    (r := fun x y => M.r0 x = y ∨ M.r1 x = y)
    (r' := Function.onFun Eq difference) ?_ h
  rintro x _ (rfl | rfl)
  · simp only [Function.onFun, difference, O.along, Q.along, Bool.not_xor_not]
  · simp only [Function.onFun, difference, O.corner, Q.corner, Bool.not_xor_not]

end

private theorem marked_orientation_ext {α : Type*} {M : FlagMap α}
    {O Q : FaceOrientation M} (h : O.endpoint = Q.endpoint) : O = Q := by
  cases O
  cases Q
  cases h
  rfl

/-- One prescribed endpoint role on every actual face fixes its direction. -/
theorem eq_of_marks {α : Type*} {M : FlagMap α} {s : ℕ}
    (O Q : FaceOrientation M) (marks : Fin s → α)
    (hexhaustive : ∀ f, ∃ j, M.faceSetoid f (marks j))
    (hO : ∀ j, O.endpoint (marks j) = false)
    (hQ : ∀ j, Q.endpoint (marks j) = false) : O = Q := by
  apply marked_orientation_ext
  funext f
  obtain ⟨j, hj⟩ := hexhaustive f
  have hdifference := O.endpoint_difference_of_face Q hj
  rw [hO j, hQ j, Bool.false_xor] at hdifference
  exact Bool.xor_left_inj.mp (hdifference.trans (Bool.xor_self _).symm)

end FaceOrientation

namespace FlagMap

variable {α : Type*} (M : FlagMap α)

/-- Finite free endpoint and corner involutions always admit face directions. -/
theorem nonempty_faceOrientation [Finite α] : Nonempty (FaceOrientation M) := by
  obtain ⟨endpoint, h0, h1⟩ :=
    TwoFreeInvolutions.exists_coloring M.r0 M.r1 M.involutive0 M.involutive1
      M.free0 M.free1
  exact ⟨⟨endpoint, h0, h1⟩⟩

def chosenFaceOrientation [Finite α] : FaceOrientation M :=
  Classical.choice M.nonempty_faceOrientation

private theorem markedFaces_bijective {s : ℕ} (marks : Fin s → α)
    (hdistinct : ∀ i j, i ≠ j → ¬ M.faceSetoid (marks i) (marks j))
    (hexhaustive : ∀ f, ∃ j, M.faceSetoid f (marks j)) :
    Function.Bijective (fun j : Fin s =>
      (Quotient.mk M.faceSetoid (marks j) : M.Face)) := by
  constructor
  · intro i j hij
    by_contra hne
    exact hdistinct i j hne (Quotient.exact hij)
  · intro q
    induction q using Quotient.inductionOn with
    | h f =>
        obtain ⟨j, hj⟩ := hexhaustive f
        exact ⟨j, Quotient.sound (M.faceSetoid.symm hj)⟩

/-- Actual face classes carry exactly the supplied original mark indices. -/
def markedFaceEquiv {s : ℕ} (marks : Fin s → α)
    (hdistinct : ∀ i j, i ≠ j → ¬ M.faceSetoid (marks i) (marks j))
    (hexhaustive : ∀ f, ∃ j, M.faceSetoid f (marks j)) : M.Face ≃ Fin s :=
  (Equiv.ofBijective (fun j : Fin s =>
      (Quotient.mk M.faceSetoid (marks j) : M.Face))
    (M.markedFaces_bijective marks hdistinct hexhaustive)).symm

@[simp] theorem markedFaceEquiv_symm_apply {s : ℕ} (marks : Fin s → α)
    (hdistinct : ∀ i j, i ≠ j → ¬ M.faceSetoid (marks i) (marks j))
    (hexhaustive : ∀ f, ∃ j, M.faceSetoid f (marks j)) (j : Fin s) :
    (M.markedFaceEquiv marks hdistinct hexhaustive).symm j =
      (Quotient.mk M.faceSetoid (marks j) : M.Face) := rfl

@[simp] theorem markedFaceEquiv_mk_mark {s : ℕ} (marks : Fin s → α)
    (hdistinct : ∀ i j, i ≠ j → ¬ M.faceSetoid (marks i) (marks j))
    (hexhaustive : ∀ f, ∃ j, M.faceSetoid f (marks j)) (j : Fin s) :
    M.markedFaceEquiv marks hdistinct hexhaustive
      (Quotient.mk M.faceSetoid (marks j)) = j :=
  (M.markedFaceEquiv marks hdistinct hexhaustive).apply_symm_apply j

/-- Flip each actual face at its unique raw mark, retaining the original map. -/
def markedFaceOrientation [Finite α] {s : ℕ} (marks : Fin s → α)
    (hdistinct : ∀ i j, i ≠ j → ¬ M.faceSetoid (marks i) (marks j))
    (hexhaustive : ∀ f, ∃ j, M.faceSetoid f (marks j)) : FaceOrientation M :=
  M.chosenFaceOrientation.changeFaces (fun q =>
    M.chosenFaceOrientation.endpoint
      (marks (M.markedFaceEquiv marks hdistinct hexhaustive q)))

@[simp] theorem markedFaceOrientation_endpoint_mark [Finite α] {s : ℕ}
    (marks : Fin s → α)
    (hdistinct : ∀ i j, i ≠ j → ¬ M.faceSetoid (marks i) (marks j))
    (hexhaustive : ∀ f, ∃ j, M.faceSetoid f (marks j)) (j : Fin s) :
    (M.markedFaceOrientation marks hdistinct hexhaustive).endpoint (marks j) = false := by
  simp only [markedFaceOrientation, FaceOrientation.changeFaces, markedFaceEquiv_mk_mark, Bool.xor_self]

/-- The original raw mark, now proved to be an actual start flag. -/
def markedFaceStartFlag [Finite α] {s : ℕ} (marks : Fin s → α)
    (hdistinct : ∀ i j, i ≠ j → ¬ M.faceSetoid (marks i) (marks j))
    (hexhaustive : ∀ f, ∃ j, M.faceSetoid f (marks j)) (j : Fin s) :
    (M.markedFaceOrientation marks hdistinct hexhaustive).StartFlag :=
  ⟨marks j, M.markedFaceOrientation_endpoint_mark marks hdistinct hexhaustive j⟩

@[simp] theorem markedFaceStartFlag_val [Finite α] {s : ℕ}
    (marks : Fin s → α)
    (hdistinct : ∀ i j, i ≠ j → ¬ M.faceSetoid (marks i) (marks j))
    (hexhaustive : ∀ f, ∃ j, M.faceSetoid f (marks j)) (j : Fin s) :
    (M.markedFaceStartFlag marks hdistinct hexhaustive j).val = marks j := rfl

end FlagMap
end
end GinibreProducts.Ribbon
