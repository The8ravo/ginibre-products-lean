import Mathlib.Data.List.Basic
import Mathlib.Logic.Equiv.Basic
import Lean.Elab.Tactic.Omega

/-!
# Canonical cuts used in chain reconstruction

Cutting an actual chain at its lower turns must retain the ordered corner
occurrences, including their strip data.  The construction here works for
arbitrary corner payloads.  It gives mutually inverse cutting and joining
maps: a word is its initial segment without a cut, followed by its ordered
cut occurrences and the segments between consecutive cuts.

This is a local reconstruction theorem.  The passage from a Wick gluing to
its pruned ribbon graph is developed separately; no global counting formula
is asserted in this file.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.Reconstruction

variable {α : Type*} (p : α → Prop)

/-- A segment containing no lower turn.  Occurrences remain ordered. -/
abbrev UncutWord := {w : List α // ∀ a ∈ w, ¬ p a}

/-- A selected occurrence of a lower turn, retaining its entire payload. -/
abbrev CutLetter := {a : α // p a}

/-- A cut and the segment following it, up to the next cut. -/
abbrev CutSegment := CutLetter p × UncutWord p

/-- The initial segment, followed by all lower turns and their suffixes. -/
abbrev CutData := UncutWord p × List (CutSegment p)

def emptyUncut : UncutWord p := ⟨[], by simp⟩

def consUncut (a : α) (ha : ¬ p a) (w : UncutWord p) : UncutWord p :=
  ⟨a :: w.val, by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact w.property b hb⟩

def appendUncut (u v : UncutWord p) : UncutWord p :=
  ⟨u.val ++ v.val, by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact u.property a ha
    · exact v.property a ha⟩

/-- Prefixing an uncut segment does not create or identify a cut. -/
def prependUncut (u : UncutWord p) (d : CutData p) : CutData p :=
  (appendUncut p u d.1, d.2)

/-- Canonical cutting.  Each test concerns the original occurrence, rather
than just its color or its supporting vertex. -/
def splitCuts [DecidablePred p] : List α → CutData p
  | [] => (emptyUncut p, [])
  | a :: w =>
      let d := splitCuts w
      if ha : p a then
        (emptyUncut p, (⟨a, ha⟩, d.1) :: d.2)
      else
        (consUncut p a ha d.1, d.2)

def joinSegments : List (CutSegment p) → List α
  | [] => []
  | (a, w) :: rest => a.val :: (w.val ++ joinSegments rest)

/-- Restore all original corner occurrences in their original order. -/
def joinCuts (d : CutData p) : List α :=
  d.1.val ++ joinSegments p d.2

@[simp] theorem joinCuts_splitCuts [DecidablePred p] (w : List α) :
    joinCuts p (splitCuts p w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      by_cases ha : p a
      · simpa only [splitCuts, dif_pos ha, joinCuts, emptyUncut,
          List.nil_append, joinSegments] using congrArg (List.cons a) ih
      · simpa only [splitCuts, dif_neg ha, joinCuts, consUncut,
          List.cons_append] using congrArg (List.cons a) ih

theorem splitCuts_prependUncut [DecidablePred p]
    (u : UncutWord p) (w : List α) :
    splitCuts p (u.val ++ w) = prependUncut p u (splitCuts p w) := by
  have aux : ∀ (v : List α) (hv : ∀ a ∈ v, ¬ p a) (z : List α),
      splitCuts p (v ++ z) = prependUncut p ⟨v, hv⟩ (splitCuts p z) := by
    intro v
    induction v with
    | nil => intro _ _; rfl
    | cons a v ih =>
        intro hv z
        have ha : ¬ p a := hv a (by simp)
        have hv' : ∀ b ∈ v, ¬ p b := by
          intro b hb
          exact hv b (by simp [hb])
        have heq := ih hv' z
        simp only [List.cons_append, splitCuts, dif_neg ha]
        rw [heq]
        rfl
  exact aux u.val u.property w

theorem splitCuts_joinSegments [DecidablePred p]
    (l : List (CutSegment p)) :
    splitCuts p (joinSegments p l) = (emptyUncut p, l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rcases a with ⟨a, u⟩
      simp only [joinSegments, splitCuts, dif_pos a.property]
      rw [splitCuts_prependUncut, ih]
      simp [prependUncut, appendUncut, emptyUncut]

@[simp] theorem splitCuts_joinCuts [DecidablePred p] (d : CutData p) :
    splitCuts p (joinCuts p d) = d := by
  rcases d with ⟨u, l⟩
  rw [joinCuts, splitCuts_prependUncut, splitCuts_joinSegments]
  simp [prependUncut, appendUncut, emptyUncut]

/-- A genuine bijection between the ordered original word and its pieces.
No reconstruction identity is supplied as a hypothesis. -/
def cutEquiv [DecidablePred p] : List α ≃ CutData p where
  toFun := splitCuts p
  invFun := joinCuts p
  left_inv := joinCuts_splitCuts p
  right_inv := splitCuts_joinCuts p

theorem splitCuts_injective [DecidablePred p] :
    Function.Injective (splitCuts p) := (cutEquiv p).injective

theorem joinCuts_injective [DecidablePred p] :
    Function.Injective (joinCuts p) := (cutEquiv p).symm.injective

/-- The number of lower-turn occurrences, including repeated equal colors. -/
def cutCount [DecidablePred p] (w : List α) : ℕ :=
  (w.filter fun a => decide (p a)).length

@[simp] theorem length_splitCuts [DecidablePred p] (w : List α) :
    (splitCuts p w).2.length = cutCount p w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      by_cases ha : p a <;>
        simp [splitCuts, ha, cutCount, ih]

theorem cutCount_joinCuts [DecidablePred p] (d : CutData p) :
    cutCount p (joinCuts p d) = d.2.length := by
  rw [← length_splitCuts, splitCuts_joinCuts]

/-- Direct chains are exactly the words with at most one lower turn. -/
def IsDirect [DecidablePred p] (w : List α) : Prop := cutCount p w ≤ 1

theorem isDirect_iff_segments [DecidablePred p] (w : List α) :
    IsDirect p w ↔ (splitCuts p w).2.length ≤ 1 := by
  rw [length_splitCuts]
  rfl

/-- Cutting never reorders, removes, or duplicates the strip payloads. -/
theorem map_joinCuts_splitCuts [DecidablePred p] {β : Type*}
    (f : α → β) (w : List α) :
    (joinCuts p (splitCuts p w)).map f = w.map f := by
  rw [joinCuts_splitCuts]

/-- Split a nonempty list at its last occurrence.  The recursion retains
equal-valued occurrences as distinct positions. -/
def splitLast {β : Type*} : β → List β → List β × β
  | a, [] => ([], a)
  | a, b :: rest =>
      let d := splitLast b rest
      (a :: d.1, d.2)

theorem splitLast_restore {β : Type*} (a : β) (rest : List β) :
    (splitLast a rest).1 ++ [(splitLast a rest).2] = a :: rest := by
  induction rest generalizing a with
  | nil => rfl
  | cons b rest ih =>
      simpa only [splitLast, List.cons_append] using
        congrArg (List.cons a) (ih b)

theorem splitLast_append_singleton {β : Type*}
    (a : β) (rest : List β) (z : β) :
    splitLast a (rest ++ [z]) = (a :: rest, z) := by
  induction rest generalizing a with
  | nil => rfl
  | cons b rest ih =>
      simp only [List.cons_append, splitLast, ih]

/-- The first and last lower turns are assigned to the end chains.  The
middle data exclude these exterior turns and contain every other turn.
Both endpoint occurrences are retained even when their colors agree. -/
abbrev ExteriorCutData :=
  UncutWord p × CutLetter p × CutData p × CutLetter p × UncutWord p

/-- Assemble the cuts from the two ends and the intervening block data. -/
def exteriorSegments (d : ExteriorCutData p) : CutData p :=
  (d.1, (d.2.1, d.2.2.1.1) ::
    (d.2.2.1.2 ++ [(d.2.2.2.1, d.2.2.2.2)]))

theorem exteriorSegments_length (d : ExteriorCutData p) :
    (exteriorSegments p d).2.length = d.2.2.1.2.length + 2 := by
  simp only [exteriorSegments, List.length_cons, List.length_append,
    List.length_nil]

/-- Find the first and last lower turns of an actual cut list. -/
def splitExterior (d : CutData p) (h : 2 ≤ d.2.length) : ExteriorCutData p :=
  match d with
  | (u, []) => False.elim (by simp at h)
  | (u, [a]) => False.elim (by simp at h)
  | (u, a :: b :: rest) =>
      let q := splitLast b rest
      (u, a.1, (a.2, q.1), q.2.1, q.2.2)

theorem splitExterior_exteriorSegments (d : ExteriorCutData p) :
    splitExterior p (exteriorSegments p d)
      (by rw [exteriorSegments_length]; exact Nat.le_add_left 2 _) = d := by
  rcases d with ⟨u, a, ⟨v, l⟩, z, w⟩
  cases l with
  | nil => rfl
  | cons b l =>
      simp only [exteriorSegments, List.cons_append, splitExterior,
        splitLast_append_singleton]

theorem exteriorSegments_splitExterior (d : CutData p)
    (h : 2 ≤ d.2.length) :
    exteriorSegments p (splitExterior p d h) = d := by
  rcases d with ⟨u, l⟩
  cases l with
  | nil => simp at h
  | cons a l =>
      cases l with
      | nil => simp at h
      | cons b rest =>
          change (u, a :: ((splitLast b rest).1 ++ [(splitLast b rest).2])) =
            (u, a :: b :: rest)
          rw [splitLast_restore]

/-- The unique decomposition at the first and last internal lower turns. -/
def exteriorEquiv :
    {d : CutData p // 2 ≤ d.2.length} ≃ ExteriorCutData p where
  toFun d := splitExterior p d.val d.property
  invFun d := ⟨exteriorSegments p d, by
    rw [exteriorSegments_length]
    exact Nat.le_add_left 2 _⟩
  left_inv d := Subtype.ext (exteriorSegments_splitExterior p d.val d.property)
  right_inv := splitExterior_exteriorSegments p

/-- Original words with at least two lower turns correspond bijectively to
the two finite end pieces and their intervening cut word. -/
def wordExteriorEquiv [DecidablePred p] :
    {w : List α // 2 ≤ cutCount p w} ≃ ExteriorCutData p :=
  { toFun := fun w =>
      splitExterior p (splitCuts p w.val) (by
        rw [length_splitCuts]
        exact w.property)
    invFun := fun d => ⟨joinCuts p (exteriorSegments p d), by
      rw [cutCount_joinCuts, exteriorSegments_length]
      exact Nat.le_add_left 2 _⟩
    left_inv := fun w => Subtype.ext (by
      change joinCuts p (exteriorSegments p
        (splitExterior p (splitCuts p w.val) _)) = w.val
      rw [exteriorSegments_splitExterior, joinCuts_splitCuts])
    right_inv := fun d => by
      simp only [splitCuts_joinCuts]
      exact splitExterior_exteriorSegments p d }

end GinibreProducts.Ribbon.Reconstruction
