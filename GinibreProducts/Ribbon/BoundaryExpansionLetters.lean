import GinibreProducts.Ribbon.BoundaryExpansion
import GinibreProducts.Series.PartialContour

/-!
# The literal word of a boundary expansion

Inserted partial contours retain their actual finite matching and their
literal word phase. Terminal letters recover the retained core side, and
the seam equations join successive blocks. These finite local equations
give the word on every expanded occurrence and every successor, without
assuming a completed trace word or a no-interior-turn condition.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SignedPairing

open GinibreProducts.Series.TreeContour

variable {α : Type*} {K : ℕ} [NeZero K]

/-- The signed matching of a partial contour uses its actual partner and
the transpose direction of its literal periodic letter. -/
def partialContourPairing {phase : ZMod (2 * K)} {L : ℕ}
    (T : PartialGinibreContour K phase L) : SignedPairing (Fin L) where
  partner :=
    { toFun := T.val.partner
      invFun := T.val.partner
      left_inv := T.val.involutive
      right_inv := T.val.involutive }
  involutive := T.val.involutive
  free := T.val.no_fixed
  transpose i := (ginibreLetter K (phase + (i.val : ZMod (2 * K)))).2

@[simp] theorem partialContourPairing_partner {phase : ZMod (2 * K)} {L : ℕ}
    (T : PartialGinibreContour K phase L) (i : Fin L) :
    (partialContourPairing T).partner i = T.val.partner i := rfl

@[simp] theorem partialContourPairing_transpose {phase : ZMod (2 * K)} {L : ℕ}
    (T : PartialGinibreContour K phase L) (i : Fin L) :
    (partialContourPairing T).transpose i =
      (ginibreLetter K (phase + (i.val : ZMod (2 * K)))).2 := rfl

theorem partialContourPairing_opposite {phase : ZMod (2 * K)} {L : ℕ}
    (T : PartialGinibreContour K phase L) (i : Fin L) :
    (partialContourPairing T).transpose i ≠
      (partialContourPairing T).transpose ((partialContourPairing T).partner i) := by
  have h := congrArg Prod.snd (T.property i)
  change (ginibreLetter K (phase + (i.val : ZMod (2 * K)))).2 =
    !(ginibreLetter K (phase + ((T.val.partner i).val : ZMod (2 * K)))).2 at h
  simp only [partialContourPairing_transpose, partialContourPairing_partner, h]
  exact Bool.not_ne_self _

def boundaryExpandPhase (ℓ : α → ℕ) (phase : α → ZMod (2 * K))
    (t : BoundarySlots ℓ) : ZMod (2 * K) := phase t.1 + (t.2.val : ZMod (2 * K))

/-- The original core colour is used at the retained last slot. The
interior colour is the literal letter colour of the inserted contour. -/
def boundaryExpandColor (ℓ : α → ℕ) (phase : α → ZMod (2 * K))
    (coreColor : α → Fin K) (t : BoundarySlots ℓ) : Fin K :=
  Fin.lastCases (coreColor t.1)
    (fun i => (ginibreLetter K (phase t.1 + (i.val : ZMod (2 * K)))).1) t.2

@[simp] theorem boundaryExpandColor_interior (ℓ : α → ℕ)
    (phase : α → ZMod (2 * K)) (coreColor : α → Fin K) (a : α) (i : Fin (ℓ a)) :
    boundaryExpandColor ℓ phase coreColor ⟨a, i.castSucc⟩ =
      (ginibreLetter K (phase a + (i.val : ZMod (2 * K)))).1 := by
  simp only [boundaryExpandColor, Fin.lastCases_castSucc]

@[simp] theorem boundaryExpandColor_last (ℓ : α → ℕ)
    (phase : α → ZMod (2 * K)) (coreColor : α → Fin K) (a : α) :
    boundaryExpandColor ℓ phase coreColor ⟨a, Fin.last (ℓ a)⟩ = coreColor a := by
  simp only [boundaryExpandColor, Fin.lastCases_last]

/-- Actual finite matchings are inserted, with their word-determined signs. -/
def boundaryExpandPartialPairing (P : SignedPairing α) (ℓ : α → ℕ)
    (phase : α → ZMod (2 * K))
    (T : ∀ a : α, PartialGinibreContour K (phase a) (ℓ a)) :
    SignedPairing (BoundarySlots ℓ) :=
  P.boundaryExpand ℓ (fun a => partialContourPairing (T a))

omit [NeZero K] in
theorem boundaryExpandPhase_next (ℓ : α → ℕ) (next : Equiv.Perm α)
    (phase : α → ZMod (2 * K))
    (hseam : ∀ a, phase (next a) = phase a + (ℓ a : ZMod (2 * K)) + 1)
    (t : BoundarySlots ℓ) :
    boundaryExpandPhase ℓ phase (boundaryExpandNext ℓ next t) =
      boundaryExpandPhase ℓ phase t + 1 := by
  rcases t with ⟨a, i⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [boundaryExpandNext_apply_last]
    simp only [boundaryExpandPhase, Fin.val_zero, Fin.val_last, Nat.cast_zero, add_zero]
    exact hseam a
  · rw [boundaryExpandNext_apply_interior]
    change phase a + ((i.val + 1 : ℕ) : ZMod (2 * K)) =
      (phase a + (i.val : ZMod (2 * K))) + 1
    rw [Nat.cast_add, Nat.cast_one, add_assoc]

/-- Terminal and interior letters agree with the actual expanded pairing
and original core colours at every literal occurrence. -/
theorem boundaryExpand_letter (P : SignedPairing α) (ℓ : α → ℕ)
    (phase : α → ZMod (2 * K)) (coreColor : α → Fin K)
    (T : ∀ a : α, PartialGinibreContour K (phase a) (ℓ a))
    (hterminal : ∀ a, ginibreLetter K (phase a + (ℓ a : ZMod (2 * K))) =
      (coreColor a, P.transpose a)) (t : BoundarySlots ℓ) :
    (boundaryExpandColor ℓ phase coreColor t,
      (boundaryExpandPartialPairing P ℓ phase T).transpose t) =
        ginibreLetter K (boundaryExpandPhase ℓ phase t) := by
  rcases t with ⟨a, i⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa only [boundaryExpandPartialPairing, boundaryExpand_transpose_last,
      boundaryExpandColor_last, boundaryExpandPhase, Fin.val_last] using (hterminal a).symm
  · simp only [boundaryExpandPartialPairing, boundaryExpand_transpose_interior,
      boundaryExpandColor_interior, partialContourPairing_transpose, boundaryExpandPhase,
      Fin.val_castSucc]

/-- Original compatible core colours and the inserted contour matchings
give actual factor-colour compatibility of the full expanded matching. -/
theorem boundaryExpand_color_partner (P : SignedPairing α) (ℓ : α → ℕ)
    (phase : α → ZMod (2 * K)) (coreColor : α → Fin K)
    (T : ∀ a : α, PartialGinibreContour K (phase a) (ℓ a))
    (hcore : ∀ a, coreColor (P.partner a) = coreColor a) (t : BoundarySlots ℓ) :
    boundaryExpandColor ℓ phase coreColor
      ((boundaryExpandPartialPairing P ℓ phase T).partner t) =
        boundaryExpandColor ℓ phase coreColor t := by
  rcases t with ⟨a, i⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa only [boundaryExpandPartialPairing, boundaryExpand_partner_last,
      boundaryExpandColor_last] using hcore a
  · simpa only [boundaryExpandPartialPairing, boundaryExpand_partner_interior,
      partialContourPairing_partner, boundaryExpandColor_interior, reverseLetter] using
        (congrArg Prod.fst ((T a).property i)).symm

end GinibreProducts.Ribbon.SignedPairing
