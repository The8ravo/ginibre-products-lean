import GinibreProducts.Probability.TraceIncidence
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Abel

/-!
# Cyclic boundary order of the trace polygons

Each nonempty trace word has one cyclically ordered face boundary.  The
permutation also handles empty words: there are no slots in an empty fiber.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

open GinibreProducts.TraceExpansion

/-- The next matrix letter on each labelled trace boundary.  The `Lex`
wrapper supplies the order used by the finite Wick matching; the permutation
itself only rotates the slot within its own trace. -/
def traceNext {s : ℕ} (K : ℕ) (n : Fin s → ℕ) :
    Equiv.Perm (MixedTraceSlots K n) :=
  (ofLex : MixedTraceSlots K n ≃
      Σ j : Fin s, Fin (traceLetters K (n j)).length).trans
    ((Equiv.sigmaCongrRight fun j =>
      finRotate (traceLetters K (n j)).length).trans toLex)

@[simp] theorem traceNext_apply {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (j : Fin s) (u : Fin (traceLetters K (n j)).length) :
    traceNext K n (toLex ⟨j, u⟩) =
      toLex ⟨j, finRotate (traceLetters K (n j)).length u⟩ := rfl

@[simp] theorem traceNext_symm_apply {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (j : Fin s) (u : Fin (traceLetters K (n j)).length) :
    (traceNext K n).symm (toLex ⟨j, u⟩) =
      toLex ⟨j, (finRotate (traceLetters K (n j)).length).symm u⟩ := rfl

theorem traceNext_face {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (t : MixedTraceSlots K n) :
    (traceNext K n t).1 = t.1 := by
  rcases t with ⟨j, u⟩
  rfl

theorem traceNext_symm_face {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (t : MixedTraceSlots K n) :
    ((traceNext K n).symm t).1 = t.1 := by
  rcases t with ⟨j, u⟩
  rfl

theorem traceNext_iterate_apply {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (j : Fin s) (u : Fin (traceLetters K (n j)).length) (m : ℕ) :
    (traceNext K n)^[m] (toLex ⟨j, u⟩) =
      toLex ⟨j, (finRotate (traceLetters K (n j)).length)^[m] u⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simpa only [Function.iterate_succ', Function.comp_apply,
        traceNext_apply] using congrArg (traceNext K n) ih

/-- Rotation reaches every slot of one nonempty trace face.  The two slots
themselves supply the nonemptiness hypothesis. -/
theorem traceNext_reaches {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (j : Fin s) (u v : Fin (traceLetters K (n j)).length) :
    ∃ m : ℕ,
      (traceNext K n)^[m] (toLex ⟨j, u⟩) = toLex ⟨j, v⟩ := by
  let q := (traceLetters K (n j)).length
  haveI : NeZero q := u.neZero
  let d : Fin q := v - u
  refine ⟨d.val, ?_⟩
  rw [traceNext_iterate_apply]
  have hrot : (finRotate q)^[d.val] u = v := by
    rw [← finCycle_eq_finRotate_iterate (k := d), finCycle_apply]
    dsimp [d]
    abel
  exact congrArg (fun w : Fin q => (toLex ⟨j, w⟩ : MixedTraceSlots K n)) hrot

theorem traceNext_reaches_same_face {s : ℕ} (K : ℕ)
    (n : Fin s → ℕ) (t u : MixedTraceSlots K n) (h : t.1 = u.1) :
    ∃ m : ℕ, (traceNext K n)^[m] t = u := by
  rcases t with ⟨j, a⟩
  rcases u with ⟨k, b⟩
  change j = k at h
  subst k
  exact traceNext_reaches K n j a b

/-- The successor of a nonlast finite slot is its cyclic successor, viewed
as a corner of the extended path. -/
private theorem finRotate_castSucc_eq_succ_of_lt {m : ℕ}
    (u : Fin m) (h : u.val + 1 < m) :
    (finRotate m u).castSucc = u.succ := by
  cases m with
  | zero => exact u.elim0
  | succ m =>
      have hu : u ≠ Fin.last m := by
        intro he
        have hv := congrArg Fin.val he
        simp only [Fin.val_last] at hv
        omega
      apply Fin.ext
      simpa only [Fin.val_castSucc, Fin.val_succ] using
        (coe_finRotate_of_ne_last hu)

/-- Consecutive letters share a literal extended corner before imposing any
numeric label equalities. -/
theorem afterCorner_eq_beforeCorner_traceNext_of_not_last
    {s : ℕ} (K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (u : Fin (traceLetters K (n j)).length)
    (h : u.val + 1 < (traceLetters K (n j)).length) :
    afterCorner K n (toLex ⟨j, u⟩) =
      beforeCorner K n (traceNext K n (toLex ⟨j, u⟩)) := by
  change (⟨j, u.succ⟩ : ExtendedTraceCorners K n) =
    ⟨j, (finRotate (traceLetters K (n j)).length u).castSucc⟩
  congr 1
  exact (finRotate_castSucc_eq_succ_of_lt u h).symm

/-- The wrap from the last slot to the first has two distinct extended
corners, subsequently joined by the trace-closing relation. -/
private theorem finRotate_last_corners {m : ℕ}
    (u : Fin m) (h : u.val + 1 = m) :
    u.succ = Fin.last m ∧ (finRotate m u).castSucc = 0 := by
  cases m with
  | zero => exact u.elim0
  | succ m =>
      have hu : u = Fin.last m := by
        apply Fin.ext
        simp only [Fin.val_last]
        omega
      subst u
      constructor
      · exact Fin.succ_last m
      · simp only [finRotate_last]
        rfl

/-- At the last letter the path's final corner and the next letter's start
corner are kept separate until the trace-closing relation identifies them. -/
theorem lastSlot_corners {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (j : Fin s) (u : Fin (traceLetters K (n j)).length)
    (h : u.val + 1 = (traceLetters K (n j)).length) :
    afterCorner K n (toLex ⟨j, u⟩) = finalCorner K n j ∧
      beforeCorner K n (traceNext K n (toLex ⟨j, u⟩)) =
        startCorner K n j := by
  obtain ⟨ha, hb⟩ := finRotate_last_corners u h
  constructor
  · change (⟨j, u.succ⟩ : ExtendedTraceCorners K n) =
      ⟨j, Fin.last (traceLetters K (n j)).length⟩
    rw [ha]
  · change (⟨j,
        (finRotate (traceLetters K (n j)).length u).castSucc⟩ :
        ExtendedTraceCorners K n) = ⟨j, 0⟩
    rw [hb]

/-- The next boundary slot starts where this one ends, except at the cyclic
closure, where the distinct final and initial corners are identified by the
trace-closing relation. -/
theorem traceNext_corner_eq_or_closure {s : ℕ} (K : ℕ)
    (n : Fin s → ℕ) (t : MixedTraceSlots K n) :
    afterCorner K n t = beforeCorner K n (traceNext K n t) ∨
      ∃ j : Fin s, t.1 = j ∧
        afterCorner K n t = finalCorner K n j ∧
        beforeCorner K n (traceNext K n t) = startCorner K n j := by
  rcases t with ⟨j, u⟩
  by_cases h : u.val + 1 < (traceLetters K (n j)).length
  · exact Or.inl (afterCorner_eq_beforeCorner_traceNext_of_not_last K n j u h)
  · right
    refine ⟨j, rfl, ?_⟩
    have hu : u.val + 1 = (traceLetters K (n j)).length := by
      have := u.isLt
      omega
    exact lastSlot_corners K n j u hu

end GinibreProducts.Ribbon
