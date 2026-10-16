import GinibreProducts.Probability.TraceExpansion
import GinibreProducts.Series.TreeContour

/-! # Periodic letters in the literal ordered trace word

The lookup results identify the actual matrix-factor order with the
triangular colored word used for plane-tree contours. The Boolean flag is
the transpose indicator: ascending letters have flag `false`, and descending
letters have flag `true`.
-/

set_option autoImplicit false

namespace GinibreProducts.TraceExpansion

open Series.TreeContour

/-- One literal Gram block is the triangular contour word. -/
theorem gramLetters_get_eq_ginibreLetter (K : ℕ) [NeZero K]
    (u : Fin (gramLetters K).length) :
    (gramLetters K).get u = ginibreLetter K (u.val : ZMod (2 * K)) := by
  have hu : u.val < 2 * K := by simpa only [length_gramLetters] using u.isLt
  have hval : (u.val : ZMod (2 * K)).val = u.val :=
    ZMod.val_natCast_of_lt hu
  by_cases huK : u.val < K
  · rw [List.get_eq_getElem]
    unfold gramLetters
    rw [List.getElem_append_left (by simpa only [List.length_ofFn] using huK),
      List.getElem_ofFn]
    simp only [ginibreLetter, hval, huK, ↓reduceDIte]
  · have hle : K ≤ u.val := Nat.le_of_not_gt huK
    rw [List.get_eq_getElem]
    unfold gramLetters
    rw [List.getElem_append_right (by simpa only [List.length_ofFn] using hle),
      List.getElem_reverse, List.getElem_ofFn]
    simp only [ginibreLetter, hval, huK, ↓reduceDIte, List.length_ofFn]
    apply Prod.ext
    · apply Fin.ext
      change K - 1 - (u.val - K) = 2 * K - 1 - u.val
      omega
    · rfl

/-- Every letter in the actual trace word is read at its residue in one
Gram period. This retains the exact order and the transpose flag. -/
theorem traceLetters_get_eq_ginibreLetter (K n : ℕ) [NeZero K]
    (u : Fin (traceLetters K n).length) :
    (traceLetters K n).get u = ginibreLetter K (u.val : ZMod (2 * K)) := by
  induction n with
  | zero => exact Fin.elim0 u
  | succ n ih =>
      rw [List.get_eq_getElem]
      change (gramLetters K ++ traceLetters K n)[u.val]'u.isLt = _
      by_cases hu : u.val < (gramLetters K).length
      · rw [List.getElem_append_left hu]
        simpa only [List.get_eq_getElem] using
          gramLetters_get_eq_ginibreLetter K ⟨u.val, hu⟩
      · have hle : (gramLetters K).length ≤ u.val := Nat.le_of_not_gt hu
        rw [List.getElem_append_right hle]
        have htail : u.val - (gramLetters K).length < (traceLetters K n).length := by
          have huLen := u.isLt
          simp only [traceLetters, List.length_append] at huLen
          omega
        let v : Fin (traceLetters K n).length :=
          ⟨u.val - (gramLetters K).length, htail⟩
        change (traceLetters K n).get v = _
        rw [ih v]
        congr 1
        change ((u.val - (gramLetters K).length : ℕ) : ZMod (2 * K)) =
          (u.val : ZMod (2 * K))
        rw [Nat.cast_sub hle, length_gramLetters, ZMod.natCast_self, sub_zero]

end GinibreProducts.TraceExpansion
