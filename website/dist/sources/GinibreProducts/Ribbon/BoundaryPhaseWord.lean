import GinibreProducts.Ribbon.BoundaryEnumeration
import GinibreProducts.Probability.TraceLetterLookup
import GinibreProducts.Series.ContourGluing
import Mathlib.Data.List.OfFn

/-!
# Recovering a trace word from literal boundary phases

Phases advance along actual occurrences. A closed circuit therefore has
a whole number of colour periods. Its top marks are individual original
occurrences, and choosing one top mark recovers its own phase-zero start
by inverse steps. The resulting finite index chart reads the exact original
trace word. No level-walk or no-interior-turn premise is needed.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.BoundaryPhaseWord

open GinibreProducts.Series.TreeContour
open GinibreProducts.TraceExpansion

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

omit [NeZero K] in
theorem markedStart_forward (p : Equiv.Perm α) (start : α) :
    markedStart p K ((p^[K]) start) = start := (p.left_inv.iterate K) start

omit [NeZero K] in
/-- Even a nonminimal return has a whole number of periods. Exact
occurrence counts below use the proved circuit chart, not this return alone. -/
theorem period_dvd_of_closed (p : Equiv.Perm α) (phase : α → ZMod (2 * K))
    (hstep : ∀ x, phase (p x) = phase x + 1) (x : α) (L : ℕ)
    (hclosed : (p^[L]) x = x) : 2 * K ∣ L := by
  have h := phase_iterate p phase hstep x L
  rw [hclosed] at h
  have hz : (L : ZMod (2 * K)) = 0 :=
    add_left_cancel (show phase x + (L : ZMod (2 * K)) = phase x + 0 by
      simpa only [add_zero] using h.symm)
  exact (ZMod.natCast_eq_zero_iff L (2 * K)).mp hz

private def residueOccurrenceEquiv (n m r : ℕ) (hr : r < m) :
    {i : Fin (n * m) // i.val % m = r} ≃ Fin n := by
  let e : Fin n × Fin m ≃ Fin (n * m) := finProdFinEquiv
  let rfin : Fin m := ⟨r, hr⟩
  refine
    { toFun := fun i => (e.symm i.val).1
      invFun := fun q => ⟨e (q, rfin), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · change (r + m * q.val) % m = r
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  · intro i
    apply Subtype.ext
    have hrem : (e.symm i.val).2 = rfin := Fin.ext i.property
    change e ((e.symm i.val).1, rfin) = i.val
    rw [← hrem]
    exact e.apply_symm_apply i.val
  · intro q
    change (e.symm (e (q, rfin))).1 = q
    rw [e.symm_apply_apply]

/-- The literal cyclic successor of finite side indices. -/
def finiteNext (L : ℕ) [NeZero L] (i : Fin L) : Fin L :=
  (contourFinEquiv L).symm (contourFinEquiv L i + 1)

@[simp] theorem finiteNext_val (L : ℕ) [NeZero L] (i : Fin L) :
    (finiteNext L i).val = (i.val + 1) % L := by
  change ((i.val : ZMod L) + 1).val = _
  rw [← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast]

section Circuit

variable [Fintype α]

noncomputable def topCount (phase : α → ZMod (2 * K)) : ℕ :=
  Nat.card {x : α // phase x = (K : ZMod (2 * K))}

variable (p : Equiv.Perm α) (root : α)

/-- Powers from the chosen actual occurrence enumerate the true circuit. -/
noncomputable def indexEquiv (hcycle : ∀ x y : α, p.SameCycle x y) :
    Fin (Fintype.card α) ≃ α := by
  letI : Nonempty α := ⟨root⟩
  letI : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  exact (contourFinEquiv (Fintype.card α)).trans (BoundaryEnumeration.equiv p root hcycle)

theorem indexEquiv_apply (hcycle : ∀ x y : α, p.SameCycle x y)
    (i : Fin (Fintype.card α)) : indexEquiv p root hcycle i = (p^[i.val]) root := by
  letI : Nonempty α := ⟨root⟩
  letI : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  change (p ^ (i.val : ZMod (Fintype.card α)).val) root = _
  rw [ZMod.val_natCast_of_lt i.isLt, Equiv.Perm.coe_pow]

theorem indexEquiv_next (hcycle : ∀ x y : α, p.SameCycle x y)
    (i : Fin (Fintype.card α)) :
    indexEquiv p root hcycle
        (@finiteNext (Fintype.card α)
          ⟨Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨root⟩)⟩ i) =
      p (indexEquiv p root hcycle i) := by
  letI : Nonempty α := ⟨root⟩
  letI : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  change BoundaryEnumeration.equiv p root hcycle
      (contourFinEquiv (Fintype.card α)
        ((contourFinEquiv (Fintype.card α)).symm
          (contourFinEquiv (Fintype.card α) i + 1))) =
    p (BoundaryEnumeration.equiv p root hcycle (contourFinEquiv (Fintype.card α) i))
  rw [Equiv.apply_symm_apply]
  exact BoundaryEnumeration.equiv_add_one p root hcycle _

omit [NeZero K] in
include root in
theorem card_period_dvd (phase : α → ZMod (2 * K))
    (hstep : ∀ x, phase (p x) = phase x + 1)
    (hcycle : ∀ x y : α, p.SameCycle x y) : 2 * K ∣ Fintype.card α := by
  apply period_dvd_of_closed p phase hstep root (Fintype.card α)
  have h := (BoundaryEnumeration.isCycleOn p hcycle).pow_card_apply (Finset.mem_univ root)
  simpa only [Finset.card_univ, Equiv.Perm.coe_pow] using h

omit [NeZero K] in
theorem phase_indexEquiv (phase : α → ZMod (2 * K))
    (hstep : ∀ x, phase (p x) = phase x + 1)
    (hcycle : ∀ x y : α, p.SameCycle x y) (hroot : phase root = 0)
    (i : Fin (Fintype.card α)) :
    phase (indexEquiv p root hcycle i) = (i.val : ZMod (2 * K)) := by
  rw [indexEquiv_apply, phase_iterate p phase hstep, hroot, zero_add]

private theorem natCast_eq_top_iff (i : ℕ) :
    (i : ZMod (2 * K)) = (K : ZMod (2 * K)) ↔ i % (2 * K) = K := by
  have hK : K < 2 * K := by have := NeZero.pos K; omega
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    simpa only [ZMod.val_natCast, ZMod.val_natCast_of_lt hK,
      Nat.mod_eq_of_lt hK] using hv
  · intro h
    apply ZMod.val_injective (2 * K)
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hK, h]

/-- Each top mark is one literal occurrence, with period number given by
its actual position divided by `2*K`. Repeated colours are not quotiented. -/
noncomputable def topOccurrenceEquiv (phase : α → ZMod (2 * K))
    (hstep : ∀ x, phase (p x) = phase x + 1)
    (hcycle : ∀ x y : α, p.SameCycle x y) (hroot : phase root = 0)
    {n : ℕ} (hlen : Fintype.card α = 2 * K * n) :
    {x : α // phase x = (K : ZMod (2 * K))} ≃ Fin n := by
  let marks : {i : Fin (Fintype.card α) // i.val % (2 * K) = K} ≃
      {x : α // phase x = (K : ZMod (2 * K))} :=
    Equiv.subtypeEquiv (indexEquiv p root hcycle) (by
      intro i
      rw [phase_indexEquiv p root phase hstep hcycle hroot]
      exact (natCast_eq_top_iff (K := K) i.val).symm)
  let e : Fin (Fintype.card α) ≃ Fin (n * (2 * K)) :=
    finCongr (hlen.trans (Nat.mul_comm (2 * K) n))
  let reindex : {i : Fin (Fintype.card α) // i.val % (2 * K) = K} ≃
      {i : Fin (n * (2 * K)) // i.val % (2 * K) = K} :=
    Equiv.subtypeEquiv e (fun _ => Iff.rfl)
  exact (marks.symm.trans reindex).trans
    (residueOccurrenceEquiv n (2 * K) K (by have := NeZero.pos K; omega))

@[simp] theorem topOccurrenceEquiv_val (phase : α → ZMod (2 * K))
    (hstep : ∀ x, phase (p x) = phase x + 1)
    (hcycle : ∀ x y : α, p.SameCycle x y) (hroot : phase root = 0)
    {n : ℕ} (hlen : Fintype.card α = 2 * K * n)
    (x : {x : α // phase x = (K : ZMod (2 * K))}) :
    (topOccurrenceEquiv p root phase hstep hcycle hroot hlen x).val =
      ((indexEquiv p root hcycle).symm x.val).val / (2 * K) := rfl

/-- Period `q` marks the actual occurrence after `K+2*K*q` original steps. -/
theorem topOccurrenceEquiv_symm_occurrence (phase : α → ZMod (2 * K))
    (hstep : ∀ x, phase (p x) = phase x + 1)
    (hcycle : ∀ x y : α, p.SameCycle x y) (hroot : phase root = 0)
    {n : ℕ} (hlen : Fintype.card α = 2 * K * n) (q : Fin n) :
    ((topOccurrenceEquiv p root phase hstep hcycle hroot hlen).symm q).val =
      (p^[K + 2 * K * q.val]) root := by
  change indexEquiv p root hcycle
      ((finCongr (hlen.trans (Nat.mul_comm (2 * K) n))).symm
        (finProdFinEquiv (q, (⟨K, by have := NeZero.pos K; omega⟩ : Fin (2 * K))))) = _
  rw [indexEquiv_apply, finCongr_symm_apply_coe]
  rfl

theorem card_eq_twice_mul_topCount (phase : α → ZMod (2 * K))
    (hstep : ∀ x, phase (p x) = phase x + 1)
    (hcycle : ∀ x y : α, p.SameCycle x y) (hroot : phase root = 0) :
    Fintype.card α = 2 * K * topCount phase := by
  obtain ⟨n, hlen⟩ := card_period_dvd p root phase hstep hcycle
  have hc : topCount phase = n := by
    unfold topCount
    rw [Nat.card_congr (topOccurrenceEquiv p root phase hstep hcycle hroot hlen),
      Nat.card_fin]
  rw [hc]
  exact hlen

theorem topCount_pos (phase : α → ZMod (2 * K))
    (hstep : ∀ x, phase (p x) = phase x + 1)
    (hcycle : ∀ x y : α, p.SameCycle x y) (hroot : phase root = 0) :
    0 < topCount phase := by
  have hp : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨root⟩
  have h := card_eq_twice_mul_topCount p root phase hstep hcycle hroot
  by_contra hn
  have hz : topCount phase = 0 := by omega
  rw [hz, Nat.mul_zero] at h
  omega

/-- The index chart preserves the complete original side position. -/
noncomputable def traceIndexEquiv (phase : α → ZMod (2 * K))
    (hstep : ∀ x, phase (p x) = phase x + 1)
    (hcycle : ∀ x y : α, p.SameCycle x y) (hroot : phase root = 0) :
    Fin (Fintype.card α) ≃ Fin (traceLetters K (topCount phase)).length :=
  finCongr ((card_eq_twice_mul_topCount p root phase hstep hcycle hroot).trans
    (length_traceLetters K (topCount phase)).symm)

@[simp] theorem traceIndexEquiv_val (phase : α → ZMod (2 * K))
    (hstep : ∀ x, phase (p x) = phase x + 1)
    (hcycle : ∀ x y : α, p.SameCycle x y) (hroot : phase root = 0)
    (i : Fin (Fintype.card α)) :
    (traceIndexEquiv p root phase hstep hcycle hroot i).val = i.val := rfl

theorem traceLetters_get_recovered (phase : α → ZMod (2 * K))
    (hstep : ∀ x, phase (p x) = phase x + 1)
    (hcycle : ∀ x y : α, p.SameCycle x y) (hroot : phase root = 0)
    (letter : α → MatrixLetter K)
    (hletter : ∀ x, letter x = ginibreLetter K (phase x))
    (i : Fin (Fintype.card α)) :
    (traceLetters K (topCount phase)).get
        (traceIndexEquiv p root phase hstep hcycle hroot i) =
      letter (indexEquiv p root hcycle i) := by
  rw [traceLetters_get_eq_ginibreLetter, hletter,
    phase_indexEquiv p root phase hstep hcycle hroot, traceIndexEquiv_val]

/-- The finite index chart also identifies the whole literal ordered list. -/
noncomputable def boundaryLetters (hcycle : ∀ x y : α, p.SameCycle x y)
    (letter : α → MatrixLetter K) : List (MatrixLetter K) :=
  List.ofFn (fun i => letter (indexEquiv p root hcycle i))

theorem boundaryLetters_eq_traceLetters (phase : α → ZMod (2 * K))
    (hstep : ∀ x, phase (p x) = phase x + 1)
    (hcycle : ∀ x y : α, p.SameCycle x y) (hroot : phase root = 0)
    (letter : α → MatrixLetter K)
    (hletter : ∀ x, letter x = ginibreLetter K (phase x)) :
    boundaryLetters p root hcycle letter = traceLetters K (topCount phase) := by
  apply List.ext_get
  · simpa only [boundaryLetters, List.length_ofFn, length_traceLetters] using
      card_eq_twice_mul_topCount p root phase hstep hcycle hroot
  · intro i hi₁ hi₂
    have hi : i < Fintype.card α := by
      simpa only [boundaryLetters, List.length_ofFn] using hi₁
    have hlookup := traceLetters_get_recovered p root phase hstep hcycle hroot letter hletter ⟨i, hi⟩
    calc
      (boundaryLetters p root hcycle letter).get ⟨i, hi₁⟩ =
          letter (indexEquiv p root hcycle ⟨i, hi⟩) := by
        dsimp only [boundaryLetters]
        rw [List.get_ofFn]
        apply congrArg (fun j => letter (indexEquiv p root hcycle j))
        exact Fin.ext rfl
      _ = (traceLetters K (topCount phase)).get ⟨i, hi₂⟩ := hlookup.symm

end Circuit
end GinibreProducts.Ribbon.BoundaryPhaseWord
