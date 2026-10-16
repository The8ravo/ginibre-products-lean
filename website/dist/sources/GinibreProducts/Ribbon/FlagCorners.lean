import GinibreProducts.Ribbon.Flags

/-! A corner occurrence is labeled by the polygon side immediately
following it. This label does not identify distinct visits to a vertex. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SignedPairing

variable {α : Type*} (P : SignedPairing α) (next : Equiv.Perm α)

/-- The side immediately following an endpoint corner in face orientation. -/
def cornerSide (f : P.Flag) : α := if f.2 then next f.1 else f.1

@[simp] theorem cornerSide_start (e : α) :
    P.cornerSide next (e, false) = e := rfl

@[simp] theorem cornerSide_end (e : α) :
    P.cornerSide next (e, true) = next e := rfl

@[simp] theorem cornerSide_around (f : P.Flag) :
    P.cornerSide next (P.around next f) = P.cornerSide next f := by
  rcases f with ⟨e, b⟩
  cases b <;> simp [cornerSide]

/-- Polygon corner occurrences are in bijection with following-side
occurrences, even when several corners have one supporting vertex. -/
def cornerEquiv : (P.flagMap next).Corner ≃ α where
  toFun := Quotient.lift (P.cornerSide next) (by
    intro f g h
    change f = g ∨ P.around next f = g at h
    rcases h with rfl | rfl
    · rfl
    · exact (P.cornerSide_around next f).symm)
  invFun e := Quotient.mk (P.flagMap next).cornerSetoid (e, false)
  left_inv c := by
    induction c using Quotient.inductionOn with
    | h f =>
      rcases f with ⟨e, b⟩
      cases b
      · rfl
      · change Quotient.mk (P.flagMap next).cornerSetoid (next e, false) =
          Quotient.mk (P.flagMap next).cornerSetoid (e, true)
        apply Quotient.sound
        right
        exact (P.around_start next (next e)).trans (by simp)
  right_inv e := rfl

@[simp] theorem cornerEquiv_start (e : α) :
    P.cornerEquiv next
      (Quotient.mk (P.flagMap next).cornerSetoid (e, false)) = e := rfl

@[simp] theorem cornerEquiv_end (e : α) :
    P.cornerEquiv next
      (Quotient.mk (P.flagMap next).cornerSetoid (e, true)) = next e := rfl

/-- The end of a polygon side and the start of its next side are the
same corner occurrence, before taking any vertex quotient. -/
theorem end_corner_eq_next_start (e : α) :
    Quotient.mk (P.flagMap next).cornerSetoid (e, true) =
      Quotient.mk (P.flagMap next).cornerSetoid (next e, false) := by
  apply Quotient.sound
  exact Or.inr rfl

end GinibreProducts.Ribbon.SignedPairing
