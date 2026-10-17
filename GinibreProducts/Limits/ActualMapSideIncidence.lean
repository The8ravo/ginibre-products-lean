import GinibreProducts.Limits.ActualModerateGraphSum
import GinibreProducts.Ribbon.MarkedSideIncidence
import GinibreProducts.Ribbon.MarkedFaceOrientation

/-!
# Constructed face-side charts above every actual map class

The raw marked class is unchanged.  Its chosen vertex presentation already
contains one original flag on each face.  These marks determine the face
orientation and all the incidence and following-corner charts needed by
the literal class sum.  No chart family is supplied as a hypothesis.

The final sums are literal charted graph arrays.  Their identification with
the original matching reconstruction fibres remains a separate identity.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits.ActualModerateGraphSum
noncomputable section

open Ribbon Ribbon.ActualMapClass Estimates Decorations Tails

def markedPresentationMarks {E s V : ℕ} (q : Classes E s V) :
    Fin s → (presentation q).Flag :=
  (ActualMapSurjection.presentationRepresentative q).val.marks

theorem markedPresentationMarks_distinct {E s V : ℕ} (q : Classes E s V) :
    ∀ i j : Fin s, i ≠ j →
      ¬ (presentation q).flagMap.faceSetoid
        (markedPresentationMarks q i) (markedPresentationMarks q j) :=
  (ActualMapSurjection.presentationRepresentative q).property.2.2.2.1

theorem markedPresentationMarks_exhaustive {E s V : ℕ} (q : Classes E s V) :
    ∀ f : (presentation q).Flag, ∃ j : Fin s,
      (presentation q).flagMap.faceSetoid f (markedPresentationMarks q j) :=
  (ActualMapSurjection.presentationRepresentative q).property.2.2.2.2

/-- The face directions are determined by the original raw class marks. -/
def markedPresentationOrientation {E s V : ℕ} (q : Classes E s V) :
    FaceOrientation (presentation q).flagMap :=
  (presentation q).flagMap.markedFaceOrientation (markedPresentationMarks q)
    (markedPresentationMarks_distinct q) (markedPresentationMarks_exhaustive q)

@[simp] theorem markedPresentationOrientation_mark {E s V : ℕ}
    (q : Classes E s V) (j : Fin s) :
    (markedPresentationOrientation q).endpoint (markedPresentationMarks q j) = false :=
  (presentation q).flagMap.markedFaceOrientation_endpoint_mark (markedPresentationMarks q)
    (markedPresentationMarks_distinct q) (markedPresentationMarks_exhaustive q) j

/-- A mark-preserving actual flag isomorphism also preserves the prescribed
face directions once the original marks are start endpoints. -/
theorem markedPresentationOrientation_compat {α : Type} {E s V : ℕ}
    (q : Classes E s V) (M : FlagMap α) (O : FaceOrientation M)
    (marks : Fin s → α)
    (hexhaustive : ∀ f, ∃ j, M.faceSetoid f (marks j))
    (hstart : ∀ j, O.endpoint (marks j) = false)
    (e : FlagIso M (presentation q).flagMap)
    (hmarks : ∀ j, e.equiv (marks j) = markedPresentationMarks q j)
    (f : α) :
    (markedPresentationOrientation q).endpoint (e.equiv f) = O.endpoint f := by
  let Q : FaceOrientation M :=
    { endpoint := fun a => (markedPresentationOrientation q).endpoint (e.equiv a)
      along := fun a => by
        rw [e.map0, (markedPresentationOrientation q).along]
      corner := fun a => by
        rw [e.map1, (markedPresentationOrientation q).corner] }
  have hQ : ∀ j, Q.endpoint (marks j) = false := by
    intro j
    change (markedPresentationOrientation q).endpoint (e.equiv (marks j)) = false
    rw [hmarks j]
    exact markedPresentationOrientation_mark q j
  have hOQ := FaceOrientation.eq_of_marks O Q marks hexhaustive hstart hQ
  exact (congrArg (fun R : FaceOrientation M => R.endpoint f) hOQ).symm

/-- Every counted actual class supplies its own literal marked side data. -/
def markedSideData {E s V : ℕ} (q : Classes E s V) :
    MarkedSideIncidence.Data (presentation q) (markedPresentationOrientation q) s where
  marks := markedPresentationMarks q
  endpoint_false := markedPresentationOrientation_mark q
  distinct := markedPresentationMarks_distinct q
  exhaustive := markedPresentationMarks_exhaustive q

theorem markedSideData_faceLabels {E s V : ℕ} (q : Classes E s V) :
    (markedSideData q).faceLabels =
      (presentation q).flagMap.markedFaceEquiv (markedPresentationMarks q)
        (markedPresentationMarks_distinct q) (markedPresentationMarks_exhaustive q) := by
  symm
  apply (markedSideData q).faceLabels_unique
  intro j
  exact (presentation q).flagMap.markedFaceEquiv_mk_mark (markedPresentationMarks q)
    (markedPresentationMarks_distinct q) (markedPresentationMarks_exhaustive q) j

end
end GinibreProducts.Limits.ActualModerateGraphSum
