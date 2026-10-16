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

/-- The actual finite class and regular-mode sum, now with every face,
side, and retained-corner chart constructed from its raw marked class. -/
def canonicalLiteralActualMapDefectSum (N K s h : ℕ) (n : Fin s → ℕ) : ℝ :=
  literalActualMapDefectSum (N := N) (K := K) (s := s) (h := h)
    (fun _ q => (markedSideData q).cornerOwner)
    (fun _ q => (markedSideData q).d) n
    (fun _ q => (markedSideData q).incidence)

theorem canonicalLiteralActualMap_moderate_le {N K s h : ℕ}
    (hN : 0 < N) (hK : 0 < K) (hs : 0 < s) (hh : 0 < h)
    {M : ℝ} (hM : 0 < M) (n : Fin s → ℕ)
    (hModerate : h ≤ 6 * ∑ f, n f)
    (hn : ∀ f, (n f : ℝ) ≤ M * edgeScale N K) :
    canonicalLiteralActualMapDefectSum N K s h n ≤
      moderateMajorant
        (actualModerateSectorConstant (1 / (6 * (s : ℝ) * M))
          (literalSectorConstant s M) s) s h := by
  have hc : 0 < 1 / (6 * (s : ℝ) * M) := by positivity
  exact sum_literalActualMap_sectors_le hN hK s h hs hh _ M hc hM.le
    (moderate_scale_comparison hs hM n hModerate hn) n hModerate hn
    (fun _ q => (markedSideData q).cornerOwner)
    (fun _ q => (markedSideData q).d)
    (fun _ q => (markedSideData q).incidence)

/-- One cutoff controls all the constructed actual-class arrays throughout
the fixed upper perimeter window, before the matrix parameters and support. -/
theorem canonicalLiteralActualMap_moderate_tail (s : ℕ) (hs : 0 < s)
    {M : ℝ} (hM : 0 < M) {η : ℝ} (hη : 0 < η) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ (N K : ℕ), 0 < N → 0 < K →
      ∀ (n : Fin s → ℕ),
      (∀ f, (n f : ℝ) ≤ M * edgeScale N K) → ∀ t : Finset ℕ,
      (∑ h ∈ t.filter (fun h => H ≤ h ∧ h ≤ 6 * ∑ f, n f),
        canonicalLiteralActualMapDefectSum N K s h n) < η := by
  obtain ⟨H, hH, htail⟩ := literalActualMap_moderate_tail s hs hM hη
  refine ⟨H, hH, ?_⟩
  intro N K hN hK n hn t
  exact htail N K hN hK n hn
    (fun _ _ q => (markedSideData q).cornerOwner)
    (fun _ _ q => (markedSideData q).d)
    (fun _ _ q => (markedSideData q).incidence) t

end
end GinibreProducts.Limits.ActualModerateGraphSum
