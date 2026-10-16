import GinibreProducts.Ribbon.TraceContourLetters
import GinibreProducts.Probability.WickQuotient

/-!
# Actual single-trace Wick matchings in contour coordinates

This equivalence changes only side coordinates.  The Wick matching retains
its literal matrix colors and transpose flags, and its noncrossing condition
is tested in the actual cyclic boundary order.  Its identification with the
graph-defect-minus-one fibre is a separate topological theorem.
-/

set_option autoImplicit false

noncomputable section

namespace GinibreProducts.Ribbon

open GinibreProducts.TraceExpansion
open GinibreProducts.Series.TreeContour
open GinibreProducts.Probability

variable (K n : ℕ) [NeZero K] [NeZero n]

/-- Noncrossing is tested on the positions of the actual Wick side occurrences. -/
def OneTraceNoncrossing (M : PerfectMatching (OneTraceSlots K n)) : Prop :=
  ∀ t u, ¬ Crossing
    (oneTraceSlotEquivZMod K n t) (oneTraceSlotEquivZMod K n (M.partner t))
    (oneTraceSlotEquivZMod K n u) (oneTraceSlotEquivZMod K n (M.partner u))

/-- Opposite transpose flags, read from the actual trace word. -/
def OneTraceOpposite (M : PerfectMatching (OneTraceSlots K n)) : Prop :=
  ∀ t, (slotLetter K (fun _ : Fin 1 => n) t).2 ≠
    (slotLetter K (fun _ : Fin 1 => n) (M.partner t)).2

/-- Actual color-compatible Wick matchings satisfying the contour conditions. -/
abbrev OneTraceContourMatching :=
  {M : PerfectMatching (OneTraceSlots K n) //
    WickQuotient.traceColorCompatible K (fun _ : Fin 1 => n) M ∧
      OneTraceOpposite K n M ∧ OneTraceNoncrossing K n M}

omit [NeZero K] in
private theorem letter_eq_reverse_iff (a b : Fin K × Bool) :
    a = reverseLetter b ↔ a.1 = b.1 ∧ a.2 ≠ b.2 := by
  rcases a with ⟨a, sa⟩
  rcases b with ⟨b, sb⟩
  cases sa <;> cases sb <;> simp [reverseLetter]

/-- A contour matching written on the original trace slots. -/
def ginibreContourToTraceMatching (T : NonemptyGinibreContour K n 0) :
    PerfectMatching (OneTraceSlots K n) where
  partner t := (oneTraceSlotEquivZMod K n).symm
    (T.1.partner (oneTraceSlotEquivZMod K n t))
  involutive t := by
    simp only [Equiv.apply_symm_apply]
    rw [T.1.involutive (oneTraceSlotEquivZMod K n t), Equiv.symm_apply_apply]
  no_fixed t := by
    intro h
    apply T.1.no_fixed (oneTraceSlotEquivZMod K n t)
    simpa only [Equiv.apply_symm_apply] using congrArg (oneTraceSlotEquivZMod K n) h

@[simp] theorem ginibreContourToTraceMatching_partner_image
    (T : NonemptyGinibreContour K n 0) (t : OneTraceSlots K n) :
    oneTraceSlotEquivZMod K n ((ginibreContourToTraceMatching K n T).partner t) =
      T.1.partner (oneTraceSlotEquivZMod K n t) :=
  (oneTraceSlotEquivZMod K n).apply_symm_apply _

theorem ginibreContourToTraceMatching_letter_reverse
    (T : NonemptyGinibreContour K n 0) (t : OneTraceSlots K n) :
    slotLetter K (fun _ : Fin 1 => n) t = reverseLetter
      (slotLetter K (fun _ : Fin 1 => n)
        ((ginibreContourToTraceMatching K n T).partner t)) := by
  rw [slotLetter_oneTrace_eq_ginibreLetter, slotLetter_oneTrace_eq_ginibreLetter,
    ginibreContourToTraceMatching_partner_image]
  simpa only [zero_add] using T.2 (oneTraceSlotEquivZMod K n t)

def ginibreContourToContourMatching (T : NonemptyGinibreContour K n 0) :
    OneTraceContourMatching K n :=
  ⟨ginibreContourToTraceMatching K n T, by
    refine ⟨?_, ?_, ?_⟩
    · intro t
      exact ((letter_eq_reverse_iff K _ _).mp
        (ginibreContourToTraceMatching_letter_reverse K n T t)).1
    · intro t
      exact ((letter_eq_reverse_iff K _ _).mp
        (ginibreContourToTraceMatching_letter_reverse K n T t)).2
    · intro t u
      simpa only [ginibreContourToTraceMatching_partner_image] using
        T.1.noncrossing (oneTraceSlotEquivZMod K n t) (oneTraceSlotEquivZMod K n u)⟩

/-- The same actual Wick matching on its literal cyclic side positions. -/
def contourMatchingToGinibreContour (M : OneTraceContourMatching K n) :
    NonemptyGinibreContour K n 0 :=
  ⟨{ partner := fun a => oneTraceSlotEquivZMod K n
        (M.1.partner ((oneTraceSlotEquivZMod K n).symm a))
     involutive := by
       intro a
       simp only [Equiv.symm_apply_apply]
       rw [M.1.involutive ((oneTraceSlotEquivZMod K n).symm a), Equiv.apply_symm_apply]
     no_fixed := by
       intro a h
       apply M.1.no_fixed ((oneTraceSlotEquivZMod K n).symm a)
       simpa only [Equiv.symm_apply_apply] using
         congrArg (oneTraceSlotEquivZMod K n).symm h
     noncrossing := by
       intro a c
       simpa only [Equiv.apply_symm_apply] using
         M.2.2.2 ((oneTraceSlotEquivZMod K n).symm a)
           ((oneTraceSlotEquivZMod K n).symm c) }, by
    intro a
    have hletter := (letter_eq_reverse_iff K _ _).mpr
      ⟨M.2.1 ((oneTraceSlotEquivZMod K n).symm a),
        M.2.2.1 ((oneTraceSlotEquivZMod K n).symm a)⟩
    rw [slotLetter_oneTrace_eq_ginibreLetter,
      slotLetter_oneTrace_eq_ginibreLetter] at hletter
    simpa only [zero_add, Equiv.apply_symm_apply] using hletter⟩

/-- No contour or Wick side occurrences are quotiented out by this equivalence. -/
def oneTraceContourMatchingEquiv :
    OneTraceContourMatching K n ≃ NonemptyGinibreContour K n 0 where
  toFun := contourMatchingToGinibreContour K n
  invFun := ginibreContourToContourMatching K n
  left_inv M := by
    apply Subtype.ext
    apply WickMatching.perfectMatching_ext
    intro t
    change (oneTraceSlotEquivZMod K n).symm
      (oneTraceSlotEquivZMod K n
        (M.1.partner ((oneTraceSlotEquivZMod K n).symm
          (oneTraceSlotEquivZMod K n t)))) = M.1.partner t
    simp only [Equiv.symm_apply_apply]
  right_inv T := by
    apply Subtype.ext
    apply Contour.ext
    funext a
    change oneTraceSlotEquivZMod K n
      ((oneTraceSlotEquivZMod K n).symm
        (T.1.partner (oneTraceSlotEquivZMod K n
          ((oneTraceSlotEquivZMod K n).symm a)))) = T.1.partner a
    simp only [Equiv.apply_symm_apply]

@[simp] theorem contourMatchingToGinibreContour_partner_image
    (M : OneTraceContourMatching K n) (t : OneTraceSlots K n) :
    (contourMatchingToGinibreContour K n M).1.partner
        (oneTraceSlotEquivZMod K n t) =
      oneTraceSlotEquivZMod K n (M.1.partner t) := by
  change oneTraceSlotEquivZMod K n
    (M.1.partner ((oneTraceSlotEquivZMod K n).symm
      (oneTraceSlotEquivZMod K n t))) = _
  rw [Equiv.symm_apply_apply]

end GinibreProducts.Ribbon
