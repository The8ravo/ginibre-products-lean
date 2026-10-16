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

/-- Symmetric generating relation closing each trace face. -/
def ClosingCornerRelation {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (u v : ExtendedTraceCorners K n) : Prop :=
  ∃ j : Fin s,
    (u = finalCorner K n j ∧ v = startCorner K n j) ∨
    (u = startCorner K n j ∧ v = finalCorner K n j)

abbrev ClosingCompatible {s : ℕ} {N K : ℕ} {n : Fin s → ℕ}
    (assign : ExtendedTraceCorners K n → Fin N) : Prop :=
  ∀ j : Fin s, assign (finalCorner K n j) = assign (startCorner K n j)

/-- The recursive endpoint is the last extended-corner label. -/
theorem terminalVertex_eq_last {Index : Type*} {m : ℕ}
    (i : Index) (labels : Fin m → Index) :
    terminalVertex i labels =
      (Fin.cons i labels : Fin (m + 1) → Index) (Fin.last m) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
      simp only [terminalVertex, ih, Fin.cons_self_tail, Fin.cons_last]

/-- Each coordinate uses the corner just before and the corner just after
the slot; the letter itself supplies its orientation. -/
theorem pathCoordinates_apply {Index Coord : Type*} {m : ℕ}
    (A : Fin m → Index → Index → Coord) (i : Index)
    (labels : Fin m → Index) (t : Fin m) :
    pathCoordinates A i labels t =
      A t ((Fin.cons i labels : Fin (m + 1) → Index) t.castSucc) (labels t) := by
  induction m generalizing i with
  | zero => exact Fin.elim0 t
  | succ m ih =>
      refine Fin.cases ?_ (fun t => ?_) t
      · rfl
      · simp only [pathCoordinates, Fin.cons_succ, Fin.castSucc_succ]
        rw [ih]
        simp only [Fin.cons_self_tail]
        rfl

theorem mixedTraceCoordinates_eq_incidence {s : ℕ} (N K : ℕ)
    (n : Fin s → ℕ) (labels : MixedTraceLabels N K n)
    (t : MixedTraceSlots K n) :
    mixedTraceCoordinates N K n labels t =
      (slotColor K n t,
        mixedTraceLabelsEquiv N K n labels (rowCorner K n t),
        mixedTraceLabelsEquiv N K n labels (colCorner K n t)) := by
  simp only [mixedTraceCoordinates, traceCoordinates, pathCoordinates_apply]
  cases hb : ((traceLetters K (n t.1)).get t.2).2 <;>
    simp only [List.get_eq_getElem] at hb <;>
    simp [letterCoordinate, rowCorner, colCorner, slotColor, slotLetter,
      beforeCorner, afterCorner, mixedTraceLabelsEquiv, hb, Fin.cons_succ]

theorem traceClosingDelta_eq_cornerDelta {s : ℕ} (N K : ℕ)
    (n : Fin s → ℕ) (labels : MixedTraceLabels N K n) (j : Fin s) :
    traceClosingDelta N K (n j) (labels j) =
      if mixedTraceLabelsEquiv N K n labels (finalCorner K n j) =
        mixedTraceLabelsEquiv N K n labels (startCorner K n j)
      then (1 : ℝ) else 0 := by
  unfold traceClosingDelta
  rw [terminalVertex_eq_last]
  rfl

theorem mixedTraceClosingDelta_eq_indicator {s : ℕ} (N K : ℕ)
    (n : Fin s → ℕ) (labels : MixedTraceLabels N K n) :
    mixedTraceClosingDelta N K n labels =
      if ClosingCompatible (mixedTraceLabelsEquiv N K n labels)
      then (1 : ℝ) else 0 := by
  unfold mixedTraceClosingDelta
  simp_rw [traceClosingDelta_eq_cornerDelta N K n labels]
  classical
  by_cases h : ClosingCompatible (mixedTraceLabelsEquiv N K n labels)
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro j _
    exact if_pos (h j)
  · rw [if_neg h]
    obtain ⟨j, hj⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

theorem mixedTraceCoordinates_equiv_symm {s : ℕ} (N K : ℕ)
    (n : Fin s → ℕ) (assign : ExtendedTraceCorners K n → Fin N)
    (t : MixedTraceSlots K n) :
    mixedTraceCoordinates N K n ((mixedTraceLabelsEquiv N K n).symm assign) t =
      (slotColor K n t, assign (rowCorner K n t), assign (colCorner K n t)) := by
  simpa only [Equiv.apply_symm_apply] using
    mixedTraceCoordinates_eq_incidence N K n
      ((mixedTraceLabelsEquiv N K n).symm assign) t

theorem mixedTraceClosingDelta_equiv_symm {s : ℕ} (N K : ℕ)
    (n : Fin s → ℕ) (assign : ExtendedTraceCorners K n → Fin N) :
    mixedTraceClosingDelta N K n ((mixedTraceLabelsEquiv N K n).symm assign) =
      if ClosingCompatible assign then (1 : ℝ) else 0 := by
  simpa only [Equiv.apply_symm_apply] using
    mixedTraceClosingDelta_eq_indicator N K n
      ((mixedTraceLabelsEquiv N K n).symm assign)

theorem closingCompatible_iff_respects_relation {s : ℕ} {N K : ℕ}
    {n : Fin s → ℕ} (assign : ExtendedTraceCorners K n → Fin N) :
    ClosingCompatible assign ↔
      ∀ u v, ClosingCornerRelation K n u v → assign u = assign v := by
  constructor
  · intro h u v huv
    obtain ⟨j, huv | huv⟩ := huv
    · rcases huv with ⟨rfl, rfl⟩
      exact h j
    · rcases huv with ⟨rfl, rfl⟩
      exact (h j).symm
  · intro h j
    exact h _ _ ⟨j, Or.inl ⟨rfl, rfl⟩⟩

end TraceExpansion
end
end GinibreProducts
