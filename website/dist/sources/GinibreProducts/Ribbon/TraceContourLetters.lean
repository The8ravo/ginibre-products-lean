import GinibreProducts.Ribbon.TraceBoundary
import GinibreProducts.Probability.TraceLetterLookup

/-!
# The literal single-trace word as a periodic Ginibre contour

The actual Wick slots of one trace are identified with their cyclic numerical
positions.  This equivalence preserves both the matrix color and the Boolean
transpose flag, and sends the actual boundary successor to addition by one.
No assertion about which matchings have tree topology is assumed here.
-/

noncomputable section

namespace GinibreProducts.Ribbon

open GinibreProducts.TraceExpansion
open GinibreProducts.Series.TreeContour

/-- The actual Wick slots of a single trace of power `n`. -/
abbrev OneTraceSlots (K n : ℕ) := MixedTraceSlots K (fun _ : Fin 1 => n)

/-- A power vector on the one labelled face is its constant value. -/
theorem oneTracePowers_eq_const (n : Fin 1 → ℕ) :
    n = (fun _ : Fin 1 => n 0) := by
  funext j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  rfl

/-- Remove the unique face index without identifying any side occurrences. -/
def oneTraceSlotEquivFin (K n : ℕ) :
    OneTraceSlots K n ≃ Fin (traceLetters K n).length where
  toFun t := t.2
  invFun u := toLex ⟨0, u⟩
  left_inv t := by
    rcases t with ⟨j, u⟩
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  right_inv _ := rfl

variable (K n : ℕ) [NeZero K] [NeZero n]

/-- Preserve the numerical position while replacing the list-length index by
the cyclic residue class of modulus `2*K*n`. -/
def traceFinEquivZMod :
    Fin (traceLetters K n).length ≃ ZMod (2 * K * n) where
  toFun u := (u.val : ZMod (2 * K * n))
  invFun a := ⟨a.val, by simpa only [length_traceLetters] using a.val_lt⟩
  left_inv u := by
    apply Fin.ext
    exact ZMod.val_natCast_of_lt (by simpa only [length_traceLetters] using u.isLt)
  right_inv a := ZMod.natCast_zmod_val a

/-- Actual single-trace Wick slots are the literal cyclic side positions. -/
def oneTraceSlotEquivZMod : OneTraceSlots K n ≃ ZMod (2 * K * n) :=
  (oneTraceSlotEquivFin K n).trans (traceFinEquivZMod K n)

@[simp] theorem oneTraceSlotEquivZMod_apply (t : OneTraceSlots K n) :
    oneTraceSlotEquivZMod K n t = (t.2.val : ZMod (2 * K * n)) := rfl

@[simp] theorem oneTraceSlotEquivZMod_val (t : OneTraceSlots K n) :
    (oneTraceSlotEquivZMod K n t).val = t.2.val := by
  change (t.2.val : ZMod (2 * K * n)).val = t.2.val
  exact ZMod.val_natCast_of_lt (by simpa only [length_traceLetters] using t.2.isLt)

@[simp] theorem oneTraceSlotEquivZMod_symm_slot_val (a : ZMod (2 * K * n)) :
    ((oneTraceSlotEquivZMod K n).symm a).2.val = a.val := rfl

/-- The literal word period is the canonical reduction of the side position. -/
@[simp] theorem periodMap_oneTraceSlotEquivZMod (t : OneTraceSlots K n) :
    periodMap K n (oneTraceSlotEquivZMod K n t) = (t.2.val : ZMod (2 * K)) := by
  change (ZMod.castHom (dvd_mul_right (2 * K) n) (ZMod (2 * K)))
    (t.2.val : ZMod (2 * K * n)) = _
  exact map_natCast _ _

/-- Both the color and the transpose flag agree with the triangular periodic
word.  Ascending letters have flag `false`; descending letters have flag `true`.
-/
theorem slotLetter_oneTrace_eq_ginibreLetter (t : OneTraceSlots K n) :
    slotLetter K (fun _ : Fin 1 => n) t =
      ginibreLetter K (periodMap K n (oneTraceSlotEquivZMod K n t)) := by
  rw [periodMap_oneTraceSlotEquivZMod]
  exact traceLetters_get_eq_ginibreLetter K n t.2

/-- Finite cyclic successor agrees with addition in the residue ring. -/
private theorem natCast_finRotate {L : ℕ} [NeZero L] (u : Fin L) :
    ((finRotate L u).val : ZMod L) = (u.val : ZMod L) + 1 := by
  rw [finRotate_apply, Fin.val_add, ZMod.natCast_mod, Nat.cast_add]
  congr 1
  simp only [Fin.val_one', ZMod.natCast_mod, Nat.cast_one]

private theorem natCast_finRotate_of_eq {L M : ℕ} [NeZero L] [NeZero M]
    (h : L = M) (u : Fin L) :
    ((finRotate L u).val : ZMod M) = (u.val : ZMod M) + 1 := by
  subst M
  exact natCast_finRotate u

/-- The actual trace-boundary permutation is sent to cyclic successor. -/
theorem oneTraceSlotEquivZMod_traceNext (t : OneTraceSlots K n) :
    oneTraceSlotEquivZMod K n (traceNext K (fun _ : Fin 1 => n) t) =
      oneTraceSlotEquivZMod K n t + 1 := by
  haveI : NeZero (traceLetters K n).length :=
    ⟨by simpa only [length_traceLetters] using (NeZero.ne (2 * K * n))⟩
  rcases t with ⟨j, u⟩
  change ((finRotate (traceLetters K n).length u).val : ZMod (2 * K * n)) =
    (u.val : ZMod (2 * K * n)) + 1
  exact natCast_finRotate_of_eq (length_traceLetters K n) u

end GinibreProducts.Ribbon
