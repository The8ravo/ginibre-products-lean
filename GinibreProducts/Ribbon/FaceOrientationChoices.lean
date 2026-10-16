import GinibreProducts.Ribbon.FaceOrientation
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Independent choices of the prescribed face directions

Relative to one prescribed orientation, every other orientation is obtained
by reversing an independently chosen subset of actual face classes.  On a
two-face ribbon, fixing the first face leaves exactly two distinct choices
on the second face.  No condition on the strip move is imposed.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FaceOrientation

variable {α : Type*} {M : FlagMap α} (O : FaceOrientation M)

private theorem ext_endpoint {A B : FaceOrientation M}
    (h : A.endpoint = B.endpoint) : A = B := by
  cases A
  cases B
  cases h
  rfl

/-- Reverse endpoint roles on exactly the specified actual faces. -/
def changeFaces (choice : M.Face → Bool) : FaceOrientation M where
  endpoint f := Bool.xor (O.endpoint f) (choice (Quotient.mk M.faceSetoid f))
  along f := by
    have hface : (Quotient.mk M.faceSetoid (M.r0 f) : M.Face) =
        Quotient.mk M.faceSetoid f :=
      Quotient.sound (M.faceSetoid.symm (M.face_r0 f))
    change Bool.xor (O.endpoint (M.r0 f))
        (choice (Quotient.mk M.faceSetoid (M.r0 f))) =
      !(Bool.xor (O.endpoint f) (choice (Quotient.mk M.faceSetoid f)))
    rw [O.along, hface]
    cases O.endpoint f <;> cases choice (Quotient.mk M.faceSetoid f) <;> rfl
  corner f := by
    have hface : (Quotient.mk M.faceSetoid (M.r1 f) : M.Face) =
        Quotient.mk M.faceSetoid f :=
      Quotient.sound (M.faceSetoid.symm (M.face_r1 f))
    change Bool.xor (O.endpoint (M.r1 f))
        (choice (Quotient.mk M.faceSetoid (M.r1 f))) =
      !(Bool.xor (O.endpoint f) (choice (Quotient.mk M.faceSetoid f)))
    rw [O.corner, hface]
    cases O.endpoint f <;> cases choice (Quotient.mk M.faceSetoid f) <;> rfl

theorem endpoint_difference_r0 (Q : FaceOrientation M) (f : α) :
    Bool.xor (O.endpoint (M.r0 f)) (Q.endpoint (M.r0 f)) =
      Bool.xor (O.endpoint f) (Q.endpoint f) := by
  rw [O.along, Q.along]
  cases O.endpoint f <;> cases Q.endpoint f <;> rfl

theorem endpoint_difference_r1 (Q : FaceOrientation M) (f : α) :
    Bool.xor (O.endpoint (M.r1 f)) (Q.endpoint (M.r1 f)) =
      Bool.xor (O.endpoint f) (Q.endpoint f) := by
  rw [O.corner, Q.corner]
  cases O.endpoint f <;> cases Q.endpoint f <;> rfl

theorem endpoint_difference_of_face (Q : FaceOrientation M) {f g : α}
    (h : M.faceSetoid f g) :
    Bool.xor (O.endpoint f) (Q.endpoint f) =
      Bool.xor (O.endpoint g) (Q.endpoint g) := by
  change Relation.EqvGen (fun f g => M.r0 f = g ∨ M.r1 f = g) f g at h
  induction h with
  | rel f g h =>
      rcases h with rfl | rfl
      · exact (O.endpoint_difference_r0 Q f).symm
      · exact (O.endpoint_difference_r1 Q f).symm
  | refl f => rfl
  | symm f g _ ih => exact ih.symm
  | trans f g h _ _ hfg hgh => exact hfg.trans hgh

/-- Compare the two prescribed directions on each actual face. -/
def faceDifference (Q : FaceOrientation M) : M.Face → Bool :=
  Quotient.lift (fun f => Bool.xor (O.endpoint f) (Q.endpoint f))
    (fun _ _ h => O.endpoint_difference_of_face Q h)

/-- Face directions have exactly one independent Boolean choice per face. -/
def choicesEquiv : FaceOrientation M ≃ (M.Face → Bool) where
  toFun := O.faceDifference
  invFun := O.changeFaces
  left_inv Q := by
    apply ext_endpoint
    funext f
    change Bool.xor (O.endpoint f) (Bool.xor (O.endpoint f) (Q.endpoint f)) = Q.endpoint f
    cases O.endpoint f <;> cases Q.endpoint f <;> rfl
  right_inv choice := by
    funext q
    induction q using Quotient.inductionOn with
    | h f =>
        change Bool.xor (O.endpoint f)
          (Bool.xor (O.endpoint f) (choice (Quotient.mk M.faceSetoid f))) =
            choice (Quotient.mk M.faceSetoid f)
        cases O.endpoint f <;> cases choice (Quotient.mk M.faceSetoid f) <;> rfl

private def boolFunctionFixedEquiv : {f : Bool → Bool // f false = false} ≃ Bool where
  toFun f := f.val true
  invFun b := ⟨fun t => if t then b else false, rfl⟩
  left_inv f := by
    apply Subtype.ext
    funext b
    cases b with
    | false => exact f.property.symm
    | true => rfl
  right_inv b := rfl

/-- Keep the first face direction and retain the two distinct choices for
the second.  The equivalence acts on actual endpoint colourings. -/
def secondFaceChoicesEquiv (e : M.Face ≃ Bool) :
    {Q : FaceOrientation M // O.faceDifference Q (e.symm false) = false} ≃ Bool := by
  let E : FaceOrientation M ≃ (Bool → Bool) :=
    O.choicesEquiv.trans (Equiv.arrowCongr e (Equiv.refl Bool))
  exact (E.subtypeEquiv (fun _ => Iff.rfl)).trans boolFunctionFixedEquiv

theorem card_secondFaceChoices (e : M.Face ≃ Bool) :
    Nat.card {Q : FaceOrientation M // O.faceDifference Q (e.symm false) = false} = 2 := by
  rw [Nat.card_congr (O.secondFaceChoicesEquiv e)]
  simp

end GinibreProducts.Ribbon.FaceOrientation
