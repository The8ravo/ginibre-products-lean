import GinibreProducts.Ribbon.SuppressionSideOwner
import GinibreProducts.Ribbon.OrientedCorners

/-!
# Every actual corner is retained or internal to one ordered side

The first position of a suppressed side interval is its retained corner.
All its other positions are the literal internal corners of that side.
The decomposition preserves the actual reduced-side owner at every
position, so it also preserves the side on which a mark is counted.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

private def positivePositionEquiv {α : Type*} (L : α → ℕ) (hL : ∀ a, 0 < L a) :
    α ⊕ (Σ a : α, Fin (L a - 1)) ≃ (Σ a : α, Fin (L a)) where
  toFun
    | .inl a => ⟨a, ⟨0, hL a⟩⟩
    | .inr ⟨a, i⟩ => ⟨a, ⟨i.val + 1, by have := i.isLt; have := hL a; omega⟩⟩
  invFun x := if hi : x.2.val = 0 then .inl x.1
    else .inr ⟨x.1, ⟨x.2.val - 1, by have := x.2.isLt; omega⟩⟩
  left_inv x := by
    cases x with
    | inl a => rfl
    | inr x =>
        rcases x with ⟨a, i⟩
        change (if hi : i.val + 1 = 0 then _ else _) = _
        rw [dif_neg (by omega : ¬ i.val + 1 = 0)]
        apply congrArg Sum.inr
        apply Sigma.ext rfl
        apply heq_of_eq
        apply Fin.ext
        omega
  right_inv x := by
    rcases x with ⟨a, i⟩
    by_cases hi : i.val = 0
    · simp only [dif_pos hi]
      apply congrArg (fun j : Fin (L a) => (⟨a, j⟩ : Σ b : α, Fin (L b)))
      exact Fin.ext hi.symm
    · simp only [dif_neg hi]
      apply congrArg (fun j : Fin (L a) => (⟨a, j⟩ : Σ b : α, Fin (L b)))
      apply Fin.ext
      change i.val - 1 + 1 = i.val
      omega

namespace RibbonSuppressionTransport

variable {F H : FiniteOrientedRibbon} (t : RibbonSuppressionTransport F H)

abbrev InternalCornerIndex := Σ a : H.orientation.StartFlag, Fin (t.returnWidth a - 1)

abbrev CornerIndex := H.orientation.StartFlag ⊕ t.InternalCornerIndex

def cornerIndexOwner : t.CornerIndex → H.orientation.StartFlag
  | .inl a => a
  | .inr x => x.1

/-- Index zero is retained; positive indices retain their exact original
boundary occurrence and the exact side whose interval contains them. -/
def cornerStartIndexEquiv (hfirst : t.FirstReturnCompatible) (ha : t.EveryStartArrives) :
    t.CornerIndex ≃ F.orientation.StartFlag :=
  (positivePositionEquiv t.returnWidth t.returnWidth_pos).trans
    ((Equiv.sigmaCongrRight fun a => t.sideIntervalEquiv hfirst ha a).trans
      (Equiv.sigmaFiberEquiv (t.sideOwner ha)))

theorem cornerStartIndexEquiv_retained (hfirst : t.FirstReturnCompatible)
    (ha : t.EveryStartArrives) (a : H.orientation.StartFlag) :
    t.cornerStartIndexEquiv hfirst ha (.inl a) = t.startFlagEmbedding a := by
  exact (t.sideIntervalEquiv_val hfirst ha a ⟨0, t.returnWidth_pos a⟩).trans rfl

theorem cornerStartIndexEquiv_internal (hfirst : t.FirstReturnCompatible)
    (ha : t.EveryStartArrives) (a : H.orientation.StartFlag)
    (i : Fin (t.returnWidth a - 1)) :
    t.cornerStartIndexEquiv hfirst ha (.inr ⟨a, i⟩) =
      (F.orientation.boundaryStep^[i.val + 1]) (t.startFlagEmbedding a) :=
  t.sideIntervalEquiv_val hfirst ha a
    ⟨i.val + 1, by have := i.isLt; have := t.returnWidth_pos a; omega⟩

theorem cornerStartIndexEquiv_owner (hfirst : t.FirstReturnCompatible)
    (ha : t.EveryStartArrives) (x : t.CornerIndex) :
    t.sideOwner ha (t.cornerStartIndexEquiv hfirst ha x) = t.cornerIndexOwner x := by
  cases x with
  | inl a => exact (t.sideIntervalEquiv hfirst ha a ⟨0, t.returnWidth_pos a⟩).property
  | inr x =>
      rcases x with ⟨a, i⟩
      exact (t.sideIntervalEquiv hfirst ha a
        ⟨i.val + 1, by have := i.isLt; have := t.returnWidth_pos a; omega⟩).property

/-- This partitions every actual corner, including the retained corners
at arbitrary core degrees, without identifying repeated colours. -/
def cornerIndexEquiv (hfirst : t.FirstReturnCompatible) (ha : t.EveryStartArrives) :
    t.CornerIndex ≃ F.map.Corner :=
  (t.cornerStartIndexEquiv hfirst ha).trans F.orientation.cornerStartEquiv.symm

theorem cornerIndexEquiv_retained (hfirst : t.FirstReturnCompatible)
    (ha : t.EveryStartArrives) (a : H.orientation.StartFlag) :
    t.cornerIndexEquiv hfirst ha (.inl a) =
      Quotient.mk F.map.cornerSetoid (t.startFlagEmbedding a).val := by
  change F.orientation.cornerStartEquiv.symm
    (t.cornerStartIndexEquiv hfirst ha (.inl a)) = _
  rw [t.cornerStartIndexEquiv_retained hfirst ha]
  rfl

/-- The partition follows the same quotient-side map supplied by the
actual history; it is therefore valid for marked-side coefficient sums. -/
theorem cornerIndexEquiv_followingSide (history : t.IsSuppression)
    (x : t.CornerIndex) :
    t.sides (F.orientation.cornerFollowingSideEquiv
      (t.cornerIndexEquiv history.firstReturnCompatible history.everyStartArrives x)) =
        H.orientation.sideStartEquiv.symm (t.cornerIndexOwner x) := by
  change t.sides (F.orientation.cornerFollowingSideEquiv
    (Quotient.mk F.map.cornerSetoid
      (t.cornerStartIndexEquiv history.firstReturnCompatible history.everyStartArrives x).val)) = _
  rw [F.orientation.cornerFollowingSideEquiv_start,
    history.sides_eq_sideOwner history.everyStartArrives,
    t.cornerStartIndexEquiv_owner history.firstReturnCompatible history.everyStartArrives]
  rfl

end RibbonSuppressionTransport
end
end GinibreProducts.Ribbon
