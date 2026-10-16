import GinibreProducts.Ribbon.BoundaryTraceDecoder
import GinibreProducts.Ribbon.TraceWordReconstruction
import GinibreProducts.Probability.TraceSlotLayers
import Mathlib.Logic.Equiv.Basic

/-!
# Uniqueness of the actual marked boundary decoder

A comparison chart first identifies each original labelled occurrence fibre,
so its face powers equal the decoder's actual top-occurrence counts. Once
the powers agree, one literal position-K mark on each actual face fixes the
whole chart by the original successor. The decoder's position zero remains
the inverse-K predecessor in the whole original face.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

open GinibreProducts.TraceExpansion
open GinibreProducts.Series.TreeContour

namespace TraceWordChart

/-- A word chart commutes with every literal forward iterate. -/
theorem slots_iterate {α : Type*} {K s : ℕ} {n : Fin s → ℕ}
    {P : SignedPairing α} {p : Equiv.Perm α} {color : α → Fin K}
    (C : TraceWordChart P p K color n) (x : α) (m : ℕ) :
    C.slots ((p^[m]) x) = (traceNext K n)^[m] (C.slots x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', C.next_image, ih,
        Function.iterate_succ_apply']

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
    (hface : t.1 = u.1) (hval : t.2.val = u.2.val) : t = u := by
  rcases t with ⟨j, i⟩
  rcases u with ⟨k, v⟩
  change j = k at hface
  subst k
  exact congrArg (fun w => (toLex ⟨j, w⟩ : MixedTraceSlots K n)) (Fin.ext hval)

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
theorem slots_eq_of_marks
    (hletter : ∀ x, (color x, P.transpose x) = ginibreLetter K (D.phase x))
    (C : TraceWordChart P p K color D.powers)
    (hmarks : ∀ j, C.slots (D.mark j) = D.markSlot j) :
    (D.traceWordChart P color hletter).slots = C.slots := by
  apply Equiv.ext
  intro x
  let j := D.label x
  have hcycle : p.SameCycle (D.mark j) x :=
    D.label_cycle _ _ (D.mark_label j)
  obtain ⟨m, hm⟩ := hcycle.exists_nat_pow_eq
  have hx : (p^[m]) (D.mark j) = x := by
    simpa only [Equiv.Perm.coe_pow] using hm
  rw [← hx, TraceWordChart.slots_iterate, TraceWordChart.slots_iterate,
    D.slots_mark P color hletter j, hmarks j]

theorem traceWordChart_eq_of_marks
    (hletter : ∀ x, (color x, P.transpose x) = ginibreLetter K (D.phase x))
    (C : TraceWordChart P p K color D.powers)
    (hmarks : ∀ j, C.slots (D.mark j) = D.markSlot j) :
    D.traceWordChart P color hletter = C :=
  TraceWordChart.chart_ext (D.slots_eq_of_marks hletter C hmarks)

theorem matching_eq_of_marks
    (hletter : ∀ x, (color x, P.transpose x) = ginibreLetter K (D.phase x))
    (C : TraceWordChart P p K color D.powers)
    (hmarks : ∀ j, C.slots (D.mark j) = D.markSlot j) :
    (D.traceWordChart P color hletter).matching = C.matching :=
  congrArg (fun E : TraceWordChart P p K color D.powers => E.matching)
    (D.traceWordChart_eq_of_marks hletter C hmarks)

/-- The comparison uses the same inverse-K predecessor, including its occurrence. -/
theorem slots_start_of_marks
    (hletter : ∀ x, (color x, P.transpose x) = ginibreLetter K (D.phase x))
    (C : TraceWordChart P p K color D.powers)
    (hmarks : ∀ j, C.slots (D.mark j) = D.markSlot j) (j : Fin s) :
    C.slots ((p.symm^[K]) (D.mark j)) = D.zeroSlot j := by
  rw [← D.slots_eq_of_marks hletter C hmarks]
  exact D.slots_start P color hletter j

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
  cases hchart
  rfl

end BoundaryTraceDecoder.Data
end
end GinibreProducts.Ribbon
