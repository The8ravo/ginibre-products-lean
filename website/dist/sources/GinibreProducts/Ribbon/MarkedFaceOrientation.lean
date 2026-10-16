import GinibreProducts.Ribbon.VertexParity
import GinibreProducts.Ribbon.FaceOrientationChoices

/-!
# Face directions fixed by the actual indexed flag marks

The two free face moves admit an endpoint two-colouring on every finite
flag map. Each actual face is then flipped independently so that its one
indexed raw flag mark has the start role. This constructs the orientation
without changing the raw map or assuming an orientation exists.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

namespace FaceOrientation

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
  rw [hO j, hQ j] at hdifference
  cases ha : O.endpoint f <;> cases hb : Q.endpoint f <;> simp_all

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

theorem markedFaceEquiv_same_face {s : ℕ} (marks : Fin s → α)
    (hdistinct : ∀ i j, i ≠ j → ¬ M.faceSetoid (marks i) (marks j))
    (hexhaustive : ∀ f, ∃ j, M.faceSetoid f (marks j)) (f : α) :
    M.faceSetoid f
      (marks (M.markedFaceEquiv marks hdistinct hexhaustive
        (Quotient.mk M.faceSetoid f))) := by
  apply Quotient.exact
  exact ((M.markedFaceEquiv marks hdistinct hexhaustive).symm_apply_apply
    (Quotient.mk M.faceSetoid f)).symm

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
  change Bool.xor (M.chosenFaceOrientation.endpoint (marks j))
    (M.chosenFaceOrientation.endpoint
      (marks (M.markedFaceEquiv marks hdistinct hexhaustive
        (Quotient.mk M.faceSetoid (marks j))))) = false
  rw [M.markedFaceEquiv_mk_mark]
  cases M.chosenFaceOrientation.endpoint (marks j) <;> rfl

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

theorem markedFaceOrientation_unique [Finite α] {s : ℕ} (marks : Fin s → α)
    (hdistinct : ∀ i j, i ≠ j → ¬ M.faceSetoid (marks i) (marks j))
    (hexhaustive : ∀ f, ∃ j, M.faceSetoid f (marks j))
    (Q : FaceOrientation M) (hQ : ∀ j, Q.endpoint (marks j) = false) :
    M.markedFaceOrientation marks hdistinct hexhaustive = Q :=
  FaceOrientation.eq_of_marks _ Q marks hexhaustive
    (M.markedFaceOrientation_endpoint_mark marks hdistinct hexhaustive) hQ

end FlagMap
end
end GinibreProducts.Ribbon
