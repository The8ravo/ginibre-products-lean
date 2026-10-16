import GinibreProducts.Ribbon.BoundaryPhaseWord
import GinibreProducts.Ribbon.BoundaryExpansionLetters
import GinibreProducts.Ribbon.TraceWordReconstruction

/-!
# Decoding the actual labelled boundary occurrences

Each labelled boundary is one actual permutation orbit. Its chosen top
occurrence determines the start by inverse steps in that whole orbit.
The phase increment proves its exact length and its complete trace word.
The resulting chart preserves every occurrence and its original face label.

For an expanded core, the local seam and terminal equations and the given
independent partial contours supply the phase and letter conditions. Neither
a completed trace word nor a trace chart is an input.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.BoundaryTraceDecoder
noncomputable section

open GinibreProducts.TraceExpansion
open GinibreProducts.Series.TreeContour

variable {α : Type*} {K s : ℕ}

/-- Literal face labels, phases, and one actual top occurrence on each face. -/
structure Data (p : Equiv.Perm α) (K s : ℕ) where
  label : α → Fin s
  label_next : ∀ x, label (p x) = label x
  label_cycle : ∀ x y, label x = label y → p.SameCycle x y
  phase : α → ZMod (2 * K)
  phase_next : ∀ x, phase (p x) = phase x + 1
  mark : Fin s → α
  mark_label : ∀ j, label (mark j) = j
  mark_phase : ∀ j, phase (mark j) = (K : ZMod (2 * K))

private theorem finiteNext_eq_finRotate (L : ℕ) [NeZero L] (i : Fin L) :
    BoundaryPhaseWord.finiteNext L i = finRotate L i := by
  apply Fin.ext
  rw [BoundaryPhaseWord.finiteNext_val, finRotate_apply]
  simp only [Fin.add_def, Fin.val_one', Nat.add_mod_mod]

private theorem finCongr_rotate {m n : ℕ} (h : m = n) (i : Fin m) :
    finCongr h (finRotate m i) = finRotate n (finCongr h i) := by
  subst n
  rfl

section Circuit

variable [Fintype α] [NeZero K]
variable (p : Equiv.Perm α) (root : α) (phase : α → ZMod (2 * K))
variable (hstep : ∀ x, phase (p x) = phase x + 1)
variable (hcycle : ∀ x y : α, p.SameCycle x y) (hroot : phase root = 0)

private def circuitOccurrenceEquiv :
    Fin (traceLetters K (BoundaryPhaseWord.topCount phase)).length ≃ α :=
  (BoundaryPhaseWord.traceIndexEquiv p root phase hstep hcycle hroot).symm.trans
    (BoundaryPhaseWord.indexEquiv p root hcycle)

private theorem circuitOccurrenceEquiv_apply
    (i : Fin (traceLetters K (BoundaryPhaseWord.topCount phase)).length) :
    circuitOccurrenceEquiv p root phase hstep hcycle hroot i = (p^[i.val]) root := by
  change BoundaryPhaseWord.indexEquiv p root hcycle
      ((BoundaryPhaseWord.traceIndexEquiv p root phase hstep hcycle hroot).symm i) = _
  rw [BoundaryPhaseWord.indexEquiv_apply]
  rfl

private theorem circuitOccurrenceEquiv_next
    (i : Fin (traceLetters K (BoundaryPhaseWord.topCount phase)).length) :
    circuitOccurrenceEquiv p root phase hstep hcycle hroot
        (finRotate (traceLetters K (BoundaryPhaseWord.topCount phase)).length i) =
      p (circuitOccurrenceEquiv p root phase hstep hcycle hroot i) := by
  haveI : Nonempty α := ⟨root⟩
  haveI : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  let hlen : Fintype.card α =
      (traceLetters K (BoundaryPhaseWord.topCount phase)).length :=
    (BoundaryPhaseWord.card_eq_twice_mul_topCount p root phase hstep hcycle hroot).trans
      (length_traceLetters K (BoundaryPhaseWord.topCount phase)).symm
  change BoundaryPhaseWord.indexEquiv p root hcycle
      (finCongr hlen.symm (finRotate _ i)) =
    p (BoundaryPhaseWord.indexEquiv p root hcycle (finCongr hlen.symm i))
  rw [finCongr_rotate]
  simpa only [finiteNext_eq_finRotate] using
    BoundaryPhaseWord.indexEquiv_next p root hcycle (finCongr hlen.symm i)

private theorem circuitOccurrenceEquiv_letter
    (letter : α → MatrixLetter K)
    (hletter : ∀ x, letter x = ginibreLetter K (phase x))
    (i : Fin (traceLetters K (BoundaryPhaseWord.topCount phase)).length) :
    letter (circuitOccurrenceEquiv p root phase hstep hcycle hroot i) =
      (traceLetters K (BoundaryPhaseWord.topCount phase)).get i := by
  have h := BoundaryPhaseWord.traceLetters_get_recovered
    p root phase hstep hcycle hroot letter hletter
      ((BoundaryPhaseWord.traceIndexEquiv p root phase hstep hcycle hroot).symm i)
  change (traceLetters K (BoundaryPhaseWord.topCount phase)).get
      ((BoundaryPhaseWord.traceIndexEquiv p root phase hstep hcycle hroot)
        ((BoundaryPhaseWord.traceIndexEquiv p root phase hstep hcycle hroot).symm i)) =
    letter (circuitOccurrenceEquiv p root phase hstep hcycle hroot i) at h
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

end Circuit

namespace Data

variable {p : Equiv.Perm α} (D : Data p K s)

abbrev Face (j : Fin s) := {x : α // D.label x = j}

/-- Restriction of the original successor to this original labelled orbit. -/
def next (j : Fin s) : Equiv.Perm (D.Face j) :=
  p.subtypePerm (fun x => by rw [D.label_next])

@[simp] theorem next_val (j : Fin s) (x : D.Face j) :
    (D.next j x).val = p x.val := rfl

@[simp] theorem next_symm_val (j : Fin s) (x : D.Face j) :
    ((D.next j).symm x).val = p.symm x.val := rfl

theorem cycle (j : Fin s) (x y : D.Face j) : (D.next j).SameCycle x y := by
  apply Equiv.Perm.SameCycle.subtypePerm
  exact D.label_cycle x.val y.val (x.property.trans y.property.symm)

def facePhase (j : Fin s) (x : D.Face j) : ZMod (2 * K) := D.phase x.val

theorem facePhase_next (j : Fin s) (x : D.Face j) :
    D.facePhase j (D.next j x) = D.facePhase j x + 1 := D.phase_next x.val

def marked (j : Fin s) : D.Face j := ⟨D.mark j, D.mark_label j⟩

/-- The inverse is taken in the whole original face, retaining the mark's occurrence. -/
def start (j : Fin s) : D.Face j :=
  BoundaryPhaseWord.markedStart (D.next j) K (D.marked j)

theorem start_val (j : Fin s) :
    (D.start j).val = (p.symm^[K]) (D.mark j) := by
  have main (n : ℕ) :
      (((D.next j).symm^[n]) (D.marked j)).val =
        (p.symm^[n]) (D.mark j) := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change p.symm (((D.next j).symm^[n]) (D.marked j)).val =
          p.symm ((p.symm^[n]) (D.mark j))
        rw [ih]
  exact main K

section Finite

variable [Fintype α] [NeZero K]

omit [Fintype α] in
omit [NeZero K] in
theorem phase_start (j : Fin s) : D.facePhase j (D.start j) = 0 :=
  BoundaryPhaseWord.phase_markedStart (D.next j) (D.facePhase j)
    (D.facePhase_next j) (D.marked j) (D.mark_phase j)

/-- The power counts actual top occurrences in the original labelled fibre. -/
def powers (j : Fin s) : ℕ := BoundaryPhaseWord.topCount (D.facePhase j)

theorem powers_pos (j : Fin s) : 0 < D.powers j :=
  BoundaryPhaseWord.topCount_pos (D.next j) (D.start j) (D.facePhase j)
    (D.facePhase_next j) (D.cycle j) (D.phase_start j)

theorem card_face (j : Fin s) : Fintype.card (D.Face j) = 2 * K * D.powers j :=
  BoundaryPhaseWord.card_eq_twice_mul_topCount (D.next j) (D.start j)
    (D.facePhase j) (D.facePhase_next j) (D.cycle j) (D.phase_start j)

/-- Exact positions in this labelled face, starting at the inverse-shifted mark. -/
def faceOccurrenceEquiv (j : Fin s) :
    Fin (traceLetters K (D.powers j)).length ≃ D.Face j :=
  circuitOccurrenceEquiv (D.next j) (D.start j) (D.facePhase j)
    (D.facePhase_next j) (D.cycle j) (D.phase_start j)

theorem faceOccurrenceEquiv_apply (j : Fin s)
    (i : Fin (traceLetters K (D.powers j)).length) :
    D.faceOccurrenceEquiv j i = ((D.next j)^[i.val]) (D.start j) :=
  circuitOccurrenceEquiv_apply (D.next j) (D.start j) (D.facePhase j)
    (D.facePhase_next j) (D.cycle j) (D.phase_start j) i

theorem faceOccurrenceEquiv_next (j : Fin s)
    (i : Fin (traceLetters K (D.powers j)).length) :
    D.faceOccurrenceEquiv j (finRotate (traceLetters K (D.powers j)).length i) =
      D.next j (D.faceOccurrenceEquiv j i) :=
  circuitOccurrenceEquiv_next (D.next j) (D.start j) (D.facePhase j)
    (D.facePhase_next j) (D.cycle j) (D.phase_start j) i

/-- Combine the actual per-face charts without changing their labels. -/
def occurrences : MixedTraceSlots K D.powers ≃ α :=
  (ofLex : MixedTraceSlots K D.powers ≃
      Σ j : Fin s, Fin (traceLetters K (D.powers j)).length).trans
    ((Equiv.sigmaCongrRight D.faceOccurrenceEquiv).trans
      (Equiv.sigmaFiberEquiv D.label))

@[simp] theorem occurrences_apply (j : Fin s)
    (i : Fin (traceLetters K (D.powers j)).length) :
    D.occurrences (toLex ⟨j, i⟩) = (D.faceOccurrenceEquiv j i).val := rfl

theorem occurrences_next (t : MixedTraceSlots K D.powers) :
    D.occurrences (traceNext K D.powers t) = p (D.occurrences t) := by
  rcases t with ⟨j, i⟩
  change D.occurrences (traceNext K D.powers (toLex ⟨j, i⟩)) =
    p (D.occurrences (toLex ⟨j, i⟩))
  rw [traceNext_apply, D.occurrences_apply, D.faceOccurrenceEquiv_next]
  rfl

theorem occurrences_letter (P : SignedPairing α) (color : α → Fin K)
    (hletter : ∀ x, (color x, P.transpose x) = ginibreLetter K (D.phase x))
    (t : MixedTraceSlots K D.powers) :
    (color (D.occurrences t), P.transpose (D.occurrences t)) =
      slotLetter K D.powers t := by
  rcases t with ⟨j, i⟩
  exact circuitOccurrenceEquiv_letter (D.next j) (D.start j) (D.facePhase j)
    (D.facePhase_next j) (D.cycle j) (D.phase_start j)
      (fun x : D.Face j => (color x.val, P.transpose x.val))
      (fun x => hletter x.val) i

/-- The chart is constructed from the literal orbit and local phase letters. -/
def traceWordChart (P : SignedPairing α) (color : α → Fin K)
    (hletter : ∀ x, (color x, P.transpose x) = ginibreLetter K (D.phase x)) :
    TraceWordChart P p K color D.powers where
  slots := D.occurrences.symm
  next_image x := by
    apply D.occurrences.injective
    rw [D.occurrences.apply_symm_apply, D.occurrences_next,
      D.occurrences.apply_symm_apply]
  letter_image x := by
    obtain ⟨t, rfl⟩ := D.occurrences.surjective x
    rw [D.occurrences.symm_apply_apply]
    exact D.occurrences_letter P color hletter t

theorem slots_label (P : SignedPairing α) (color : α → Fin K)
    (hletter : ∀ x, (color x, P.transpose x) = ginibreLetter K (D.phase x)) (x : α) :
    ((D.traceWordChart P color hletter).slots x).1 = D.label x := by
  obtain ⟨t, rfl⟩ := D.occurrences.surjective x
  rcases t with ⟨j, i⟩
  change (D.occurrences.symm (D.occurrences (toLex ⟨j, i⟩))).1 =
    D.label (D.occurrences (toLex ⟨j, i⟩))
  rw [D.occurrences.symm_apply_apply]
  exact (D.faceOccurrenceEquiv j i).property.symm

theorem trace_length_pos (j : Fin s) : 0 < (traceLetters K (D.powers j)).length := by
  rw [length_traceLetters]
  exact Nat.mul_pos (Nat.mul_pos (by decide) (NeZero.pos K)) (D.powers_pos j)

def zeroSlot (j : Fin s) : MixedTraceSlots K D.powers :=
  toLex ⟨j, ⟨0, D.trace_length_pos j⟩⟩

theorem mark_index_lt (j : Fin s) : K < (traceLetters K (D.powers j)).length := by
  have hmul : K ≤ K * D.powers j := Nat.le_mul_of_pos_right K (D.powers_pos j)
  have hK := NeZero.pos K
  rw [length_traceLetters, Nat.mul_assoc]
  omega

def markSlot (j : Fin s) : MixedTraceSlots K D.powers :=
  toLex ⟨j, ⟨K, D.mark_index_lt j⟩⟩

theorem occurrences_zero (j : Fin s) :
    D.occurrences (D.zeroSlot j) = (p.symm^[K]) (D.mark j) := by
  change (D.faceOccurrenceEquiv j ⟨0, D.trace_length_pos j⟩).val = _
  rw [D.faceOccurrenceEquiv_apply]
  exact D.start_val j

theorem occurrences_mark (j : Fin s) : D.occurrences (D.markSlot j) = D.mark j := by
  change (D.faceOccurrenceEquiv j ⟨K, D.mark_index_lt j⟩).val = _
  rw [D.faceOccurrenceEquiv_apply]
  exact congrArg Subtype.val
    (BoundaryPhaseWord.forward_markedStart (K := K) (D.next j) (D.marked j))

/-- Position zero is the inverse-`K` predecessor in the whole actual face. -/
theorem slots_start (P : SignedPairing α) (color : α → Fin K)
    (hletter : ∀ x, (color x, P.transpose x) = ginibreLetter K (D.phase x)) (j : Fin s) :
    (D.traceWordChart P color hletter).slots ((p.symm^[K]) (D.mark j)) = D.zeroSlot j := by
  change D.occurrences.symm ((p.symm^[K]) (D.mark j)) = _
  apply D.occurrences.injective
  rw [D.occurrences.apply_symm_apply, D.occurrences_zero]

/-- The chosen original top occurrence is exactly position `K`, not another period. -/
theorem slots_mark (P : SignedPairing α) (color : α → Fin K)
    (hletter : ∀ x, (color x, P.transpose x) = ginibreLetter K (D.phase x)) (j : Fin s) :
    (D.traceWordChart P color hletter).slots (D.mark j) = D.markSlot j := by
  change D.occurrences.symm (D.mark j) = _
  apply D.occurrences.injective
  rw [D.occurrences.apply_symm_apply, D.occurrences_mark]

end Finite
end Data
end
end GinibreProducts.Ribbon.BoundaryTraceDecoder

namespace GinibreProducts.Ribbon.SignedPairing
noncomputable section

open GinibreProducts.TraceExpansion
open GinibreProducts.Series.TreeContour

variable {α : Type*} {K s : ℕ}

/-- Entering a block and advancing to a finite position retains that occurrence. -/
private theorem decoder_iterate_first (ℓ : α → ℕ) (next : Equiv.Perm α)
    (a : α) (i : Fin (ℓ a + 1)) :
    ((boundaryExpandNext ℓ next)^[i.val]) (⟨a, 0⟩ : BoundarySlots ℓ) = ⟨a, i⟩ := by
  have main : ∀ n : ℕ, ∀ hn : n ≤ ℓ a,
      ((boundaryExpandNext ℓ next)^[n]) (⟨a, 0⟩ : BoundarySlots ℓ) =
        ⟨a, ⟨n, by omega⟩⟩ := by
    intro n
    induction n with
    | zero => intro hn; simp
    | succ n ih =>
        intro hn
        rw [Function.iterate_succ_apply', ih (by omega)]
        let j : Fin (ℓ a) := ⟨n, by omega⟩
        change boundaryExpandNext ℓ next ⟨a, j.castSucc⟩ = ⟨a, j.succ⟩
        exact boundaryExpandNext_apply_interior ℓ next a j
  exact main i.val (by have := i.isLt; omega)

private theorem decoder_first_sameCycle_slot (ℓ : α → ℕ) (next : Equiv.Perm α)
    (a : α) (i : Fin (ℓ a + 1)) :
    (boundaryExpandNext ℓ next).SameCycle (⟨a, 0⟩ : BoundarySlots ℓ) ⟨a, i⟩ := by
  refine ⟨(i.val : ℤ), ?_⟩
  simpa only [zpow_natCast, Equiv.Perm.coe_pow] using decoder_iterate_first ℓ next a i

private theorem decoder_first_sameCycle_next (ℓ : α → ℕ) (next : Equiv.Perm α)
    (a : α) :
    (boundaryExpandNext ℓ next).SameCycle (⟨a, 0⟩ : BoundarySlots ℓ) ⟨next a, 0⟩ := by
  have h := (decoder_first_sameCycle_slot ℓ next a (Fin.last (ℓ a))).apply_right
  simpa only [boundaryExpandNext_apply_last] using h

/-- An expansion preserves the original labelled boundary orbits. -/
theorem boundaryExpand_sameCycle_of_core_sameCycle [Finite α]
    (ℓ : α → ℕ) (next : Equiv.Perm α) {a b : α} (h : next.SameCycle a b)
    (i : Fin (ℓ a + 1)) (j : Fin (ℓ b + 1)) :
    (boundaryExpandNext ℓ next).SameCycle (⟨a, i⟩ : BoundarySlots ℓ) ⟨b, j⟩ := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  have hi : (next^[n]) a = b := by simpa only [Equiv.Perm.coe_pow] using hn
  have main : ∀ m : ℕ, (boundaryExpandNext ℓ next).SameCycle
      (⟨a, 0⟩ : BoundarySlots ℓ) ⟨(next^[m]) a, 0⟩ := by
    intro m
    induction m with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (decoder_first_sameCycle_next ℓ next ((next^[m]) a))
  have hab : (boundaryExpandNext ℓ next).SameCycle
      (⟨a, 0⟩ : BoundarySlots ℓ) ⟨b, 0⟩ := by
    cases hi
    exact main n
  exact (decoder_first_sameCycle_slot ℓ next a i).symm.trans
    (hab.trans (decoder_first_sameCycle_slot ℓ next b j))

theorem boundaryExpand_label_next (ℓ : α → ℕ) (next : Equiv.Perm α)
    (label : α → Fin s) (hlabel : ∀ a, label (next a) = label a)
    (t : BoundarySlots ℓ) :
    label (boundaryExpandNext ℓ next t).1 = label t.1 := by
  rcases t with ⟨a, i⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [boundaryExpandNext_apply_last]
    exact hlabel a
  · rw [boundaryExpandNext_apply_interior]

/-- Local expansion equations and actual marked occurrences supply the decoder data. -/
def boundaryExpandTraceDecoderData [Fintype α] [NeZero K]
    (ℓ : α → ℕ) (next : Equiv.Perm α) (label : α → Fin s)
    (hlabel : ∀ a, label (next a) = label a)
    (hcycle : ∀ a b, label a = label b → next.SameCycle a b)
    (phase : α → ZMod (2 * K))
    (hseam : ∀ a, phase (next a) = phase a + (ℓ a : ZMod (2 * K)) + 1)
    (mark : Fin s → BoundarySlots ℓ) (hmarkLabel : ∀ j, label (mark j).1 = j)
    (hmarkPhase : ∀ j, boundaryExpandPhase ℓ phase (mark j) = (K : ZMod (2 * K))) :
    BoundaryTraceDecoder.Data (boundaryExpandNext ℓ next) K s where
  label t := label t.1
  label_next := boundaryExpand_label_next ℓ next label hlabel
  label_cycle x y h := boundaryExpand_sameCycle_of_core_sameCycle ℓ next
    (hcycle x.1 y.1 h) x.2 y.2
  phase := boundaryExpandPhase ℓ phase
  phase_next := boundaryExpandPhase_next ℓ next phase hseam
  mark := mark
  mark_label := hmarkLabel
  mark_phase := hmarkPhase

/-- Decode independent partial contours into the actual labelled trace-slot chart. -/
def boundaryExpandTraceWordChart [Fintype α] [NeZero K]
    (P : SignedPairing α) (ℓ : α → ℕ) (next : Equiv.Perm α)
    (label : α → Fin s) (hlabel : ∀ a, label (next a) = label a)
    (hcycle : ∀ a b, label a = label b → next.SameCycle a b)
    (phase : α → ZMod (2 * K)) (coreColor : α → Fin K)
    (T : ∀ a : α, PartialGinibreContour K (phase a) (ℓ a))
    (hseam : ∀ a, phase (next a) = phase a + (ℓ a : ZMod (2 * K)) + 1)
    (hterminal : ∀ a, ginibreLetter K (phase a + (ℓ a : ZMod (2 * K))) =
      (coreColor a, P.transpose a))
    (mark : Fin s → BoundarySlots ℓ) (hmarkLabel : ∀ j, label (mark j).1 = j)
    (hmarkPhase : ∀ j, boundaryExpandPhase ℓ phase (mark j) = (K : ZMod (2 * K))) :
    TraceWordChart (boundaryExpandPartialPairing P ℓ phase T)
      (boundaryExpandNext ℓ next) K (boundaryExpandColor ℓ phase coreColor)
      (boundaryExpandTraceDecoderData ℓ next label hlabel hcycle phase hseam
        mark hmarkLabel hmarkPhase).powers :=
  (boundaryExpandTraceDecoderData ℓ next label hlabel hcycle phase hseam
    mark hmarkLabel hmarkPhase).traceWordChart
      (boundaryExpandPartialPairing P ℓ phase T) (boundaryExpandColor ℓ phase coreColor)
      (boundaryExpand_letter P ℓ phase coreColor T hterminal)

end
end GinibreProducts.Ribbon.SignedPairing
