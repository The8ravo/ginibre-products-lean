import GinibreProducts.Ribbon.TraceGluing
import Mathlib.Data.List.Chain
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.OfFn
import Lean.Elab.Tactic.Omega

/-!
# Matrix levels along the literal trace words

The source's Gram word traverses the levels `0,1,...,K,...,1,0`.
These lemmas derive that walk from the actual ordered matrix letters, including
the transpose signs and every cyclic boundary of a trace.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

open GinibreProducts.TraceExpansion

/-- Matrix level at the polygon start of a letter. -/
def letterStartLevel {K : ℕ} (c : MatrixLetter K) : ℕ :=
  c.1.val + c.2.toNat

/-- Matrix level at the polygon end of a letter. -/
def letterEndLevel {K : ℕ} (c : MatrixLetter K) : ℕ :=
  c.1.val + (!c.2).toNat

/-- Consecutive matrix letters have matching polygon levels. -/
def LetterLevelFits {K : ℕ} (c d : MatrixLetter K) : Prop :=
  letterEndLevel c = letterStartLevel d

private theorem ascending_chain (K : ℕ) :
    (List.ofFn (fun a : Fin K => ((a, false) : MatrixLetter K))).IsChain
      LetterLevelFits := by
  rw [List.isChain_ofFn]
  intro i hi
  simp only [LetterLevelFits, letterEndLevel, letterStartLevel, Bool.not_false,
    Bool.toNat_true, Bool.toNat_false, Nat.add_zero]

private theorem descending_chain (K : ℕ) :
    (List.ofFn (fun a : Fin K => ((a, true) : MatrixLetter K))).reverse.IsChain
      LetterLevelFits := by
  rw [List.isChain_reverse, List.isChain_ofFn]
  intro i hi
  simp only [LetterLevelFits, letterEndLevel, letterStartLevel, Bool.not_true,
    Bool.toNat_false, Bool.toNat_true, Nat.add_zero]

/-- A matrix word that runs continuously from level zero back to level zero. -/
def IsClosedLevelWord {K : ℕ} (w : List (MatrixLetter K)) : Prop :=
  w.IsChain LetterLevelFits ∧
  (∀ c ∈ w.head?, letterStartLevel c = 0) ∧
  (∀ c ∈ w.getLast?, letterEndLevel c = 0)

private theorem closedWord_nil (K : ℕ) :
    IsClosedLevelWord ([] : List (MatrixLetter K)) := by
  simp [IsClosedLevelWord]

private theorem closedWord_append {K : ℕ} {u v : List (MatrixLetter K)}
    (hu : IsClosedLevelWord u) (hv : IsClosedLevelWord v) :
    IsClosedLevelWord (u ++ v) := by
  rcases hu with ⟨huc, hus, hue⟩
  rcases hv with ⟨hvc, hvs, hve⟩
  refine ⟨huc.append hvc ?_, ?_, ?_⟩
  · intro c hc d hd
    exact (hue c hc).trans (hvs d hd).symm
  · intro c hc
    cases u with
    | nil => simpa using hvs c hc
    | cons a u => simpa using hus c hc
  · intro c hc
    cases v with
    | nil => exact hue c (by simpa only [List.append_nil] using hc)
    | cons a v =>
        apply hve c
        simpa only [List.getLast?_append_of_ne_nil u (List.cons_ne_nil a v)] using hc

private theorem ofFn_head?_succ {α : Type*} {m : ℕ} (f : Fin (m + 1) → α) :
    (List.ofFn f).head? = some (f 0) := by
  rw [List.ofFn_succ]
  rfl

private theorem ofFn_getLast?_succ {α : Type*} {m : ℕ}
    (f : Fin (m + 1) → α) :
    (List.ofFn f).getLast? = some (f (Fin.last m)) := by
  have hne : (List.ofFn f) ≠ [] := by simp
  rw [List.getLast?_eq_getLast_of_ne_nil hne]
  exact congrArg some (List.getLast_ofFn_succ f)

private theorem gramLetters_closedLevelWord (K : ℕ) :
    IsClosedLevelWord (gramLetters K) := by
  cases K with
  | zero =>
      simpa [gramLetters] using closedWord_nil 0
  | succ k =>
      let asc : List (MatrixLetter (k + 1)) :=
        List.ofFn (fun a : Fin (k + 1) => (a, false))
      let desc : List (MatrixLetter (k + 1)) :=
        (List.ofFn (fun a : Fin (k + 1) => (a, true))).reverse
      have hahead : asc.head? = some (((0 : Fin (k + 1)), false)) := by
        simpa only [asc] using
          (ofFn_head?_succ (fun a : Fin (k + 1) =>
            ((a, false) : MatrixLetter (k + 1))))
      have halast : asc.getLast? = some ((Fin.last k, false)) := by
        simpa only [asc] using
          (ofFn_getLast?_succ (fun a : Fin (k + 1) =>
            ((a, false) : MatrixLetter (k + 1))))
      have hdhead : desc.head? = some ((Fin.last k, true)) := by
        simpa only [desc, List.head?_reverse] using
          (ofFn_getLast?_succ (fun a : Fin (k + 1) =>
            ((a, true) : MatrixLetter (k + 1))))
      have hdlast : desc.getLast? = some (((0 : Fin (k + 1)), true)) := by
        simpa only [desc, List.getLast?_reverse] using
          (ofFn_head?_succ (fun a : Fin (k + 1) =>
            ((a, true) : MatrixLetter (k + 1))))
      change IsClosedLevelWord (asc ++ desc)
      refine ⟨(ascending_chain (k + 1)).append (descending_chain (k + 1)) ?_,
        ?_, ?_⟩
      · intro c hc d hd
        rw [halast] at hc
        rw [hdhead] at hd
        simp only [Option.mem_some_iff] at hc hd
        subst c
        subst d
        simp [LetterLevelFits, letterEndLevel, letterStartLevel]
      · intro c hc
        have h : (asc ++ desc).head? = some (((0 : Fin (k + 1)), false)) := by
          simp [List.head?_append, hahead]
        rw [h] at hc
        simp only [Option.mem_some_iff] at hc
        subst c
        simp [letterStartLevel]
      · intro c hc
        have h : (asc ++ desc).getLast? = some (((0 : Fin (k + 1)), true)) := by
          have hdne : desc ≠ [] := by simp [desc]
          rw [List.getLast?_append_of_ne_nil asc hdne]
          exact hdlast
        rw [h] at hc
        simp only [Option.mem_some_iff] at hc
        subst c
        simp [letterEndLevel]

private theorem traceLetters_closedLevelWord (K n : ℕ) :
    IsClosedLevelWord (traceLetters K n) := by
  induction n with
  | zero =>
      simpa [traceLetters] using closedWord_nil K
  | succ n ih =>
      change IsClosedLevelWord (gramLetters K ++ traceLetters K n)
      exact closedWord_append (gramLetters_closedLevelWord K) ih

/-- Adjacent letters in any closed level word have matching levels, including
the cyclic step from the final letter back to the first. -/
private theorem closedWord_rotate {K : ℕ} {w : List (MatrixLetter K)}
    (hw : IsClosedLevelWord w) (u : Fin w.length) :
    LetterLevelFits (w.get u) (w.get (finRotate w.length u)) := by
  rcases hw with ⟨hchain, hstart, hend⟩
  cases w with
  | nil => exact u.elim0
  | cons a l =>
      let m := l.length
      by_cases hnext : u.val + 1 < (a :: l).length
      · have hnotlast : u ≠ Fin.last m := by
          intro he
          have hv := congrArg Fin.val he
          simp only [Fin.val_last] at hv
          simp only [List.length_cons] at hnext
          omega
        have hrot : (finRotate (a :: l).length u).val = u.val + 1 := by
          simpa only [List.length_cons, m] using
            (coe_finRotate_of_ne_last hnotlast)
        have h := hchain.getElem u.val hnext
        simpa only [List.get_eq_getElem, hrot] using h
      · have hu : u = Fin.last m := by
          apply Fin.ext
          simp only [Fin.val_last]
          have := u.isLt
          simp only [List.length_cons] at hnext this
          omega
        subst u
        have hr : finRotate (a :: l).length (Fin.last m) = 0 := by
          simpa only [List.length_cons, m] using (finRotate_last (n := m))
        rw [hr]
        have hs : letterStartLevel ((a :: l).get 0) = 0 :=
          hstart _ (by simp [List.head?_eq_getElem?, List.get_eq_getElem])
        have he : letterEndLevel ((a :: l).get (Fin.last m)) = 0 :=
          hend _ (by simp [List.getLast?_eq_getElem?, List.get_eq_getElem, m])
        exact he.trans hs.symm

/-- The actual repeated Gram word preserves the matrix level at every
cyclic succession of matrix-letter slots. -/
theorem traceLetters_cyclic_level (K n : ℕ)
    (u : Fin (traceLetters K n).length) :
    letterEndLevel ((traceLetters K n).get u) =
      letterStartLevel ((traceLetters K n).get
        (finRotate (traceLetters K n).length u)) :=
  closedWord_rotate (traceLetters_closedLevelWord K n) u

private theorem rawLevel_flag {K : ℕ} (c : MatrixLetter K) (b : Bool) :
    c.1.val + Bool.toNat (Bool.xor b c.2) =
      if b then letterEndLevel c else letterStartLevel c := by
  rcases c with ⟨a, t⟩
  cases b <;> cases t <;> rfl

/-- Around a trace-polygon corner, the row/column endpoint of the literal
matrix factors has one and the same matrix level. The statement includes the
last-to-first wrap of every trace and the ascending-to-descending peak. -/
theorem traceFlagLevel_r1_raw {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (f : MixedTraceSlots K n × Bool) :
    (slotColor K n ((traceFlagMap K n M).r1 f).1).val +
        Bool.toNat ((traceSignedPairing K n M).rawEndpoint
          ((traceFlagMap K n M).r1 f)) =
      (slotColor K n f.1).val +
        Bool.toNat ((traceSignedPairing K n M).rawEndpoint f) := by
  rcases f with ⟨⟨j, u⟩, b⟩
  cases b with
  | false =>
      simp only [traceFlagMap_r1, SignedPairing.around_start,
        traceNext_symm_apply,
        SignedPairing.rawEndpoint, traceSignedPairing_transpose,
        Bool.true_xor, Bool.false_xor]
      let w := traceLetters K (n j)
      let prev := (finRotate w.length).symm u
      have h := traceLetters_cyclic_level K (n j) prev
      have hnext : finRotate w.length prev = u :=
        Equiv.apply_symm_apply _ _
      rw [hnext] at h
      change letterEndLevel (w.get prev) = letterStartLevel (w.get u)
      exact h
  | true =>
      simp only [traceFlagMap_r1, SignedPairing.around_end,
        traceNext_apply,
        SignedPairing.rawEndpoint, traceSignedPairing_transpose,
        Bool.false_xor, Bool.true_xor]
      let w := traceLetters K (n j)
      have h := traceLetters_cyclic_level K (n j) u
      change letterStartLevel (w.get (finRotate w.length u)) =
        letterEndLevel (w.get u)
      exact h.symm

end GinibreProducts.Ribbon

