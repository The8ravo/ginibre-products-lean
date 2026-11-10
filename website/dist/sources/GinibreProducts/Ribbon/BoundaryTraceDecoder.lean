import GinibreProducts.Ribbon.BoundaryEnumeration
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.BigOperators
import GinibreProducts.Ribbon.BoundaryExpansionLetters
import GinibreProducts.Ribbon.BoundaryExpansionIntervals
import GinibreProducts.Ribbon.TraceWordReconstruction
import GinibreProducts.Probability.TraceSlotLayers
import Mathlib.Logic.Equiv.Basic

/-! Phase shifts give equal occurrence counts in each residue fibre.
The finite orbit chart reads the literal boundary from a chosen mark. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.BoundaryPhaseWord

variable {α : Type*} {K : ℕ} [NeZero K]

omit [NeZero K] in
theorem phase_iterate (p : Equiv.Perm α) (phase : α → ZMod (2 * K))
    (hstep : ∀ x, phase (p x) = phase x + 1) (x : α) (n : ℕ) :
    phase ((p^[n]) x) = phase x + (n : ZMod (2 * K)) := by
  induction n with
  | zero => simp only [Function.iterate_zero, id_eq, Nat.cast_zero, add_zero]
  | succ n ih =>
      rw [Function.iterate_succ_apply', hstep, ih, Nat.cast_add, Nat.cast_one, add_assoc]

omit [NeZero K] in
theorem phase_symm (p : Equiv.Perm α) (phase : α → ZMod (2 * K))
    (hstep : ∀ x, phase (p x) = phase x + 1) (x : α) :
    phase (p.symm x) = phase x - 1 := by
  apply (eq_sub_iff_add_eq).mpr
  have h := hstep (p.symm x)
  rw [p.apply_symm_apply] at h
  exact h.symm

omit [NeZero K] in
theorem phase_symm_iterate (p : Equiv.Perm α) (phase : α → ZMod (2 * K))
    (hstep : ∀ x, phase (p x) = phase x + 1) (x : α) (n : ℕ) :
    phase ((p.symm^[n]) x) = phase x - (n : ZMod (2 * K)) := by
  induction n with
  | zero => simp only [Function.iterate_zero, id_eq, Nat.cast_zero, sub_zero]
  | succ n ih =>
      rw [Function.iterate_succ_apply', phase_symm p phase hstep, ih,
        Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub]

/-- A chosen top occurrence determines its own original zero-phase start. -/
def markedStart (p : Equiv.Perm α) (distance : ℕ) (mark : α) : α :=
  (p.symm^[distance]) mark

omit [NeZero K] in
theorem phase_markedStart (p : Equiv.Perm α) (phase : α → ZMod (2 * K))
    (hstep : ∀ x, phase (p x) = phase x + 1) (mark : α)
    (hmark : phase mark = (K : ZMod (2 * K))) : phase (markedStart p K mark) = 0 := by
  rw [markedStart, phase_symm_iterate p phase hstep, hmark, sub_self]

omit [NeZero K] in
theorem forward_markedStart (p : Equiv.Perm α) (mark : α) :
    (p^[K]) (markedStart p K mark) = mark := (p.right_inv.iterate K) mark

section Circuit

variable [Fintype α]

noncomputable def topCount (phase : α → ZMod (2 * K)) : ℕ :=
  Nat.card {x : α // phase x = (K : ZMod (2 * K))}

variable (p : Equiv.Perm α) (root : α)

private theorem finEquiv_val {n : ℕ} [NeZero n] (i : Fin n) :
    (ZMod.finEquiv n i).val = i.val := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => rfl

/-- Powers from the chosen actual occurrence enumerate the true circuit. -/
noncomputable def indexEquiv (hcycle : ∀ x y : α, p.SameCycle x y) :
    Fin (Fintype.card α) ≃ α := by
  letI : Nonempty α := ⟨root⟩
  letI : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  exact (ZMod.finEquiv _).toEquiv.trans (BoundaryEnumeration.equiv p root hcycle)

theorem indexEquiv_apply (hcycle : ∀ x y : α, p.SameCycle x y)
    (i : Fin (Fintype.card α)) : indexEquiv p root hcycle i = (p^[i.val]) root := by
  letI : Nonempty α := ⟨root⟩
  letI : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  change (p ^ (ZMod.finEquiv _ i).val) root = _
  rw [finEquiv_val, Equiv.Perm.coe_pow]

theorem indexEquiv_next (hcycle : ∀ x y : α, p.SameCycle x y)
    (i : Fin (Fintype.card α)) :
    indexEquiv p root hcycle (finRotate _ i) = p (indexEquiv p root hcycle i) := by
  letI : Nonempty α := ⟨root⟩
  letI : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  change BoundaryEnumeration.equiv p root hcycle (ZMod.finEquiv _ (finRotate _ i)) =
    p (BoundaryEnumeration.equiv p root hcycle (ZMod.finEquiv _ i))
  rw [finRotate_apply, map_add, map_one, BoundaryEnumeration.equiv_add_one]

/-- Every residue occurs equally often, by shifting the original permutation. -/
theorem card_eq_twice_mul_topCount (phase : α → ZMod (2 * K))
    (hstep : ∀ x, phase (p x) = phase x + 1) :
    Fintype.card α = 2 * K * topCount phase := by
  classical
  have hcard (j : ZMod (2 * K)) :
      Fintype.card {x : α // phase x = j} = topCount phase := by
    let d := j - (K : ZMod (2 * K))
    let shift : Equiv.Perm α := p ^ d.val
    have hshift (x : α) : phase (shift x) = phase x + d := by
      rw [show shift x = (p^[d.val]) x from congrFun (Equiv.Perm.coe_pow p d.val) x,
        phase_iterate p phase hstep, ZMod.natCast_zmod_val]
    have hphase (x : α) : phase x = (K : ZMod (2 * K)) ↔ phase (shift x) = j := by
      rw [hshift, ← eq_sub_iff_add_eq, show d = j - (K : ZMod (2 * K)) from rfl, sub_sub_cancel]
    simpa only [topCount, Nat.card_eq_fintype_card] using
      (Fintype.card_congr (Equiv.subtypeEquiv shift hphase)).symm
  calc
    Fintype.card α = Fintype.card (Σ j, {x : α // phase x = j}) :=
      Fintype.card_congr (Equiv.sigmaFiberEquiv phase).symm
    _ = 2 * K * topCount phase := by simp [hcard, ZMod.card]

end Circuit
end GinibreProducts.Ribbon.BoundaryPhaseWord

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
  (finCongr ((length_traceLetters K _).trans
    (BoundaryPhaseWord.card_eq_twice_mul_topCount p phase hstep).symm)).trans
    (BoundaryPhaseWord.indexEquiv p root hcycle)

private theorem circuitOccurrenceEquiv_apply
    (i : Fin (traceLetters K (BoundaryPhaseWord.topCount phase)).length) :
    circuitOccurrenceEquiv p root phase hstep hcycle i = (p^[i.val]) root := by
  rw [circuitOccurrenceEquiv, Equiv.trans_apply, BoundaryPhaseWord.indexEquiv_apply]
  rfl

private theorem circuitOccurrenceEquiv_next
    (i : Fin (traceLetters K (BoundaryPhaseWord.topCount phase)).length) :
    circuitOccurrenceEquiv p root phase hstep hcycle
        (finRotate (traceLetters K (BoundaryPhaseWord.topCount phase)).length i) =
      p (circuitOccurrenceEquiv p root phase hstep hcycle i) := by
  simp only [circuitOccurrenceEquiv, Equiv.trans_apply, finCongr_rotate,
    BoundaryPhaseWord.indexEquiv_next]

include hroot in
private theorem circuitOccurrenceEquiv_letter
    (letter : α → MatrixLetter K)
    (hletter : ∀ x, letter x = ginibreLetter K (phase x))
    (i : Fin (traceLetters K (BoundaryPhaseWord.topCount phase)).length) :
    letter (circuitOccurrenceEquiv p root phase hstep hcycle i) =
      (traceLetters K (BoundaryPhaseWord.topCount phase)).get i := by
  rw [traceLetters_get_eq_ginibreLetter, hletter, circuitOccurrenceEquiv_apply,
    BoundaryPhaseWord.phase_iterate p phase hstep, hroot, zero_add]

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

section Finite

variable [Fintype α] [NeZero K]

omit [Fintype α] in
omit [NeZero K] in
theorem phase_start (j : Fin s) : D.facePhase j (D.start j) = 0 :=
  BoundaryPhaseWord.phase_markedStart (D.next j) (D.facePhase j)
    (D.facePhase_next j) (D.marked j) (D.mark_phase j)

/-- The power counts actual top occurrences in the original labelled fibre. -/
def powers (j : Fin s) : ℕ := BoundaryPhaseWord.topCount (D.facePhase j)

omit [NeZero K] in
theorem powers_pos (j : Fin s) : 0 < D.powers j := by
  letI : Nonempty {x : D.Face j // D.facePhase j x = (K : ZMod (2 * K))} :=
    ⟨⟨D.marked j, D.mark_phase j⟩⟩
  exact Nat.card_pos

theorem card_face (j : Fin s) : Fintype.card (D.Face j) = 2 * K * D.powers j :=
  BoundaryPhaseWord.card_eq_twice_mul_topCount (D.next j) (D.facePhase j)
    (D.facePhase_next j)

/-- Exact positions in this labelled face, starting at the inverse-shifted mark. -/
def faceOccurrenceEquiv (j : Fin s) :
    Fin (traceLetters K (D.powers j)).length ≃ D.Face j :=
  circuitOccurrenceEquiv (D.next j) (D.start j) (D.facePhase j)
    (D.facePhase_next j) (D.cycle j)

theorem faceOccurrenceEquiv_apply (j : Fin s)
    (i : Fin (traceLetters K (D.powers j)).length) :
    D.faceOccurrenceEquiv j i = ((D.next j)^[i.val]) (D.start j) :=
  circuitOccurrenceEquiv_apply (D.next j) (D.start j) (D.facePhase j)
    (D.facePhase_next j) (D.cycle j) i

theorem faceOccurrenceEquiv_next (j : Fin s)
    (i : Fin (traceLetters K (D.powers j)).length) :
    D.faceOccurrenceEquiv j (finRotate (traceLetters K (D.powers j)).length i) =
      D.next j (D.faceOccurrenceEquiv j i) :=
  circuitOccurrenceEquiv_next (D.next j) (D.start j) (D.facePhase j)
    (D.facePhase_next j) (D.cycle j) i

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

theorem mark_index_lt (j : Fin s) : K < (traceLetters K (D.powers j)).length := by
  have hmul : K ≤ K * D.powers j := Nat.le_mul_of_pos_right K (D.powers_pos j)
  have hK := NeZero.pos K
  rw [length_traceLetters, Nat.mul_assoc]
  omega

def markSlot (j : Fin s) : MixedTraceSlots K D.powers :=
  toLex ⟨j, ⟨K, D.mark_index_lt j⟩⟩

/-- The chosen original top occurrence is exactly position `K`. -/
theorem slots_mark (P : SignedPairing α) (color : α → Fin K)
    (hletter : ∀ x, (color x, P.transpose x) = ginibreLetter K (D.phase x)) (j : Fin s) :
    (D.traceWordChart P color hletter).slots (D.mark j) = D.markSlot j := by
  apply D.occurrences.symm_apply_eq.mpr
  change D.mark j = (D.faceOccurrenceEquiv j ⟨K, D.mark_index_lt j⟩).val
  rw [D.faceOccurrenceEquiv_apply]
  exact congrArg Subtype.val
    (BoundaryPhaseWord.forward_markedStart (K := K) (D.next j) (D.marked j)).symm

end Finite
end Data
end
end GinibreProducts.Ribbon.BoundaryTraceDecoder

namespace GinibreProducts.Ribbon.SignedPairing
noncomputable section

open GinibreProducts.TraceExpansion
open GinibreProducts.Series.TreeContour

variable {α : Type*} {K s : ℕ}

private theorem decoder_first_sameCycle_slot (ℓ : α → ℕ) (next : Equiv.Perm α)
    (a : α) (i : Fin (ℓ a + 1)) :
    (boundaryExpandNext ℓ next).SameCycle (⟨a, 0⟩ : BoundarySlots ℓ) ⟨a, i⟩ := by
  refine ⟨(i.val : ℤ), ?_⟩
  simpa only [zpow_natCast, Equiv.Perm.coe_pow] using boundaryExpand_iterate_from_first ℓ next a i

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

end
end GinibreProducts.Ribbon.SignedPairing

namespace GinibreProducts.Ribbon
noncomputable section

open GinibreProducts.TraceExpansion
open GinibreProducts.Series.TreeContour

namespace TraceWordChart

private theorem chart_ext {α : Type*} {K s : ℕ} {n : Fin s → ℕ}
    {P : SignedPairing α} {p : Equiv.Perm α} {color : α → Fin K}
    {A B : TraceWordChart P p K color n} (h : A.slots = B.slots) : A = B := by
  cases A
  cases B
  cases h
  rfl

end TraceWordChart

private theorem mixedTraceSlot_ext {K s : ℕ} {n : Fin s → ℕ}
    {t u : MixedTraceSlots K n}
    (hface : t.1 = u.1) (hval : t.2.val = u.2.val) : t = u :=
  Sigma.ext hface ((Fin.heq_ext_iff (congrArg (fun j => (traceLetters K (n j)).length) hface)).mpr hval)

namespace BoundaryTraceDecoder.Data

variable {α : Type*} {K s : ℕ} [Fintype α] [NeZero K]
    {p : Equiv.Perm α} (D : BoundaryTraceDecoder.Data p K s)
    {P : SignedPairing α} {color : α → Fin K}

/-- Restrict the comparison chart to one actual labelled occurrence fibre. -/
def chartFaceEquiv {n : Fin s → ℕ} (C : TraceWordChart P p K color n)
    (hlabel : ∀ x, (C.slots x).1 = D.label x) (j : Fin s) :
    D.Face j ≃ Fin (traceLetters K (n j)).length :=
  (Equiv.subtypeEquiv (C.slots.trans ofLex) (by
    intro x
    change D.label x = j ↔ (C.slots x).1 = j
    rw [hlabel x])).trans (Equiv.sigmaSubtype j)

/-- Face powers are determined by the actual labelled occurrence counts. -/
theorem powers_eq_of_chart {n : Fin s → ℕ} (C : TraceWordChart P p K color n)
    (hlabel : ∀ x, (C.slots x).1 = D.label x) : D.powers = n := by
  funext j
  apply Nat.eq_of_mul_eq_mul_left
    (Nat.mul_pos (by decide : 0 < (2 : ℕ)) (NeZero.pos K))
  calc
    2 * K * D.powers j = Fintype.card (D.Face j) := (D.card_face j).symm
    _ = Fintype.card (Fin (traceLetters K (n j)).length) :=
      Fintype.card_congr (D.chartFaceEquiv C hlabel j)
    _ = 2 * K * n j := by rw [Fintype.card_fin, length_traceLetters]

/-- Identical literal top occurrences determine the whole original chart. -/
theorem traceWordChart_eq_of_marks
    (hletter : ∀ x, (color x, P.transpose x) = ginibreLetter K (D.phase x))
    (C : TraceWordChart P p K color D.powers)
    (hmarks : ∀ j, C.slots (D.mark j) = D.markSlot j) :
    D.traceWordChart P color hletter = C := by
  apply TraceWordChart.chart_ext (Equiv.ext fun x => ?_)
  let j := D.label x
  obtain ⟨m, hm⟩ := (D.label_cycle (D.mark j) x (D.mark_label j)).exists_nat_pow_eq
  rw [← hm, Equiv.Perm.coe_pow,
    Function.Semiconj.iterate_right (D.traceWordChart P color hletter).next_image,
    Function.Semiconj.iterate_right C.next_image, D.slots_mark P color hletter j, hmarks j]

/-- For arbitrary comparison powers, exact face labels and natural position K
give equality after the proved power transport. No phase-only mark is used. -/
theorem traceWordChart_heq_of_chart {n : Fin s → ℕ}
    (hletter : ∀ x, (color x, P.transpose x) = ginibreLetter K (D.phase x))
    (C : TraceWordChart P p K color n)
    (hlabel : ∀ x, (C.slots x).1 = D.label x)
    (hmarks : ∀ j, (C.slots (D.mark j)).2.val = K) :
    HEq (D.traceWordChart P color hletter) C := by
  have hpowers := D.powers_eq_of_chart C hlabel
  subst n
  have hchart : D.traceWordChart P color hletter = C :=
    D.traceWordChart_eq_of_marks hletter C (by
      intro j
      apply mixedTraceSlot_ext
      · exact (hlabel (D.mark j)).trans (D.mark_label j)
      · exact hmarks j)
  exact heq_of_eq hchart

end BoundaryTraceDecoder.Data
end
end GinibreProducts.Ribbon
