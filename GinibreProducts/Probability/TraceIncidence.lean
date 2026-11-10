import GinibreProducts.Probability.TraceWick
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! # Corners and coordinate incidence for the actual trace words

Each face has one more corner than it has slots. The last and first corners
remain separate until the closing relation identifies their labels. This
module does not require different corners to carry different numerical labels.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts
noncomputable section
namespace TraceExpansion

abbrev ExtendedTraceCorners {s : ℕ} (K : ℕ) (n : Fin s → ℕ) :=
  Σ j : Fin s, Fin ((traceLetters K (n j)).length + 1)

/-- Independent labels of all extended corners are exactly the labels used
by the finite ordered trace expansion. -/
def mixedTraceLabelsEquiv {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) :
    MixedTraceLabels N K n ≃ (ExtendedTraceCorners K n → Fin N) where
  toFun labels c :=
    (Fin.cons (labels c.1).1 (labels c.1).2 :
      Fin ((traceLetters K (n c.1)).length + 1) → Fin N) c.2
  invFun assign j :=
    (assign ⟨j, 0⟩, fun t => assign ⟨j, t.succ⟩)
  left_inv labels := by
    funext j
    apply Prod.ext
    · rfl
    · funext t
      rfl
  right_inv assign := by
    funext c
    rcases c with ⟨j, t⟩
    exact congrFun (Fin.cons_self_tail (fun u => assign ⟨j, u⟩)) t

@[simp] theorem mixedTraceLabelsEquiv_apply {s : ℕ} (N K : ℕ)
    (n : Fin s → ℕ) (labels : MixedTraceLabels N K n)
    (j : Fin s) (t : Fin ((traceLetters K (n j)).length + 1)) :
    mixedTraceLabelsEquiv N K n labels ⟨j, t⟩ =
      (Fin.cons (labels j).1 (labels j).2 :
        Fin ((traceLetters K (n j)).length + 1) → Fin N) t := rfl

def beforeCorner {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (t : MixedTraceSlots K n) : ExtendedTraceCorners K n :=
  ⟨t.1, t.2.castSucc⟩

def afterCorner {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (t : MixedTraceSlots K n) : ExtendedTraceCorners K n :=
  ⟨t.1, t.2.succ⟩

def startCorner {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (j : Fin s) : ExtendedTraceCorners K n := ⟨j, 0⟩

def finalCorner {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (j : Fin s) : ExtendedTraceCorners K n :=
  ⟨j, Fin.last (traceLetters K (n j)).length⟩

def slotLetter {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (t : MixedTraceSlots K n) : MatrixLetter K :=
  (traceLetters K (n t.1)).get t.2

def slotColor {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (t : MixedTraceSlots K n) : Fin K := (slotLetter K n t).1

/-- Transposition reverses the row/column incidence of a slot. -/
def rowCorner {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (t : MixedTraceSlots K n) : ExtendedTraceCorners K n :=
  if (slotLetter K n t).2 then afterCorner K n t else beforeCorner K n t

def colCorner {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (t : MixedTraceSlots K n) : ExtendedTraceCorners K n :=
  if (slotLetter K n t).2 then beforeCorner K n t else afterCorner K n t

theorem mixedTraceCoordinates_eq_incidence {s : ℕ} (N K : ℕ)
    (n : Fin s → ℕ) (labels : MixedTraceLabels N K n)
    (t : MixedTraceSlots K n) :
    mixedTraceCoordinates N K n labels t =
      (slotColor K n t,
        mixedTraceLabelsEquiv N K n labels (rowCorner K n t),
        mixedTraceLabelsEquiv N K n labels (colCorner K n t)) := by
  simp only [mixedTraceCoordinates, traceCoordinates, pathCoordinates]
  cases hb : ((traceLetters K (n t.1)).get t.2).2 <;>
    simp only [List.get_eq_getElem] at hb <;>
    simp [letterCoordinate, rowCorner, colCorner, slotColor, slotLetter,
      beforeCorner, afterCorner, mixedTraceLabelsEquiv, hb, Fin.cons_succ]

theorem traceClosingDelta_eq_cornerDelta {s : ℕ} (N K : ℕ)
    (n : Fin s → ℕ) (labels : MixedTraceLabels N K n) (j : Fin s) :
    traceClosingDelta N K (n j) (labels j) =
      if mixedTraceLabelsEquiv N K n labels (finalCorner K n j) =
        mixedTraceLabelsEquiv N K n labels (startCorner K n j)
      then (1 : ℝ) else 0 := rfl

end TraceExpansion
end
end GinibreProducts
