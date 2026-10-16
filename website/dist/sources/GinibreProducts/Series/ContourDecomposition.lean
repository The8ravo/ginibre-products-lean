import GinibreProducts.Series.TreeContour
import GinibreProducts.Series.TreeSpineIntervals

/-!
# Restriction of actual contour matchings

These elementary operations cut a pairing-invariant interval out of a
noncrossing contour.  They retain the side occurrences and their order.
The full first-spine decomposition into `K+1` periodic contours is not
asserted by this file.
-/

set_option autoImplicit false

namespace GinibreProducts.Series.TreeContour

variable {L M : ℕ} [NeZero L] [NeZero M]

/-- Natural-number coordinates for subtraction in a finite cyclic group. -/
theorem val_sub_eq_if (a b : ZMod L) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val
      else L - (b.val - a.val) := by
  by_cases h : b.val ≤ a.val
  · rw [if_pos h, ZMod.val_sub h]
  · rw [if_neg h]
    have hab : a.val < b.val := by omega
    have hne : b - a ≠ 0 := by
      intro he
      have he' : b = a := sub_eq_zero.mp he
      have := congrArg ZMod.val he'
      omega
    rw [← neg_sub b a, ZMod.neg_val, if_neg hne,
      ZMod.val_sub (le_of_lt hab)]

/-- Circular alternation is exactly the four possible linear cuts of the
same ordered quadruple.  This form is useful when passing to a subinterval. -/
theorem crossing_iff_val_order (a b c d : ZMod L) :
    Crossing a b c d ↔
      (a.val < c.val ∧ c.val < b.val ∧ b.val < d.val) ∨
      (c.val < b.val ∧ b.val < d.val ∧ d.val < a.val) ∨
      (b.val < d.val ∧ d.val < a.val ∧ a.val < c.val) ∨
      (d.val < a.val ∧ a.val < c.val ∧ c.val < b.val) := by
  have ha := a.val_lt
  have hb := b.val_lt
  have hc := c.val_lt
  have hd := d.val_lt
  simp only [Crossing, val_sub_eq_if]
  split_ifs <;> omega

/-- An increasing embedding of side occurrences preserves their circular
order, even though the two contours may have different lengths. -/
theorem crossing_embedding_iff (e : ZMod M ↪ ZMod L)
    (he : ∀ a b, (e a).val < (e b).val ↔ a.val < b.val)
    (a b c d : ZMod M) :
    Crossing (e a) (e b) (e c) (e d) ↔ Crossing a b c d := by
  simp only [crossing_iff_val_order, he]

/-- Restrict a contour to any increasing family of side occurrences closed
under its actual matching. -/
noncomputable def restrict (T : Contour L) (e : ZMod M ↪ ZMod L)
    (he : ∀ a b, (e a).val < (e b).val ↔ a.val < b.val)
    (hclosed : ∀ a, ∃ b, e b = T.partner (e a)) : Contour M := by
  classical
  let p : ZMod M → ZMod M := fun a => Classical.choose (hclosed a)
  have hp (a : ZMod M) : e (p a) = T.partner (e a) :=
    Classical.choose_spec (hclosed a)
  refine ⟨p, ?_, ?_, ?_⟩
  · intro a
    apply e.injective
    rw [hp, hp, T.involutive (e a)]
  · intro a h
    apply T.no_fixed (e a)
    rw [← hp, h]
  · intro a c h
    apply T.noncrossing (e a) (e c)
    rw [← hp, ← hp]
    exact (crossing_embedding_iff e he a (p a) c (p c)).2 h

theorem restrict_partner_image (T : Contour L) (e : ZMod M ↪ ZMod L)
    (he : ∀ a b, (e a).val < (e b).val ↔ a.val < b.val)
    (hclosed : ∀ a, ∃ b, e b = T.partner (e a)) (a : ZMod M) :
    e ((restrict T e he hclosed).partner a) = T.partner (e a) :=
  Classical.choose_spec (hclosed a)

/-- The occurrence at offset `a` in the literal interval `[start,start+M)`.
The condition on its endpoint prevents wraparound. -/
def intervalEmbedding (start : ℕ) (hbound : start + M ≤ L) : ZMod M ↪ ZMod L where
  toFun a := ((start + a.val : ℕ) : ZMod L)
  inj' := by
    intro a b hab
    apply ZMod.val_injective M
    have ha : start + a.val < L := lt_of_lt_of_le (by have := a.val_lt; omega) hbound
    have hb : start + b.val < L := lt_of_lt_of_le (by have := b.val_lt; omega) hbound
    have hv := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
    omega
omit [NeZero L] in

@[simp] theorem intervalEmbedding_val (start : ℕ) (hbound : start + M ≤ L)
    (a : ZMod M) : (intervalEmbedding start hbound a).val = start + a.val := by
  apply ZMod.val_natCast_of_lt
  have := a.val_lt
  omega

omit [NeZero L] in

theorem intervalEmbedding_order (start : ℕ) (hbound : start + M ≤ L)
    (a b : ZMod M) :
    (intervalEmbedding start hbound a).val < (intervalEmbedding start hbound b).val ↔
      a.val < b.val := by
  simp only [intervalEmbedding_val]
  omega

/-- Every actual paired partner inside the interval has a unique local
side-occurrence offset. -/
theorem interval_closed (T : Contour L) (start : ℕ) (hbound : start + M ≤ L)
    (hclosed : ∀ a : ZMod M,
      start ≤ (T.partner (intervalEmbedding start hbound a)).val ∧
      (T.partner (intervalEmbedding start hbound a)).val < start + M)
    (a : ZMod M) :
    ∃ b, intervalEmbedding start hbound b = T.partner (intervalEmbedding start hbound a) := by
  let x := T.partner (intervalEmbedding start hbound a)
  have hx := hclosed a
  have hoff : x.val - start < M := by dsimp [x]; omega
  refine ⟨((x.val - start : ℕ) : ZMod M), ?_⟩
  apply ZMod.val_injective L
  rw [intervalEmbedding_val, ZMod.val_natCast_of_lt hoff]
  dsimp [x] at *
  omega

/-- Cut out an actual pairing-invariant nonempty interval. -/
noncomputable def restrictInterval (T : Contour L) (start : ℕ)
    (hbound : start + M ≤ L)
    (hclosed : ∀ a : ZMod M,
      start ≤ (T.partner (intervalEmbedding start hbound a)).val ∧
      (T.partner (intervalEmbedding start hbound a)).val < start + M) : Contour M :=
  restrict T (intervalEmbedding start hbound) (intervalEmbedding_order start hbound)
    (interval_closed T start hbound hclosed)

variable {P : ℕ} {Label : Type*}

/-- Periodic compatibility passes to the restricted contour with its exact
new phase.  This uses the proved partner identity of the restriction. -/
noncomputable def restrictPeriodic
    (qL : ZMod L →+ ZMod P) (qM : ZMod M →+ ZMod P)
    (word : ZMod P → Label) (reverse : Label → Label) (phase offset : ZMod P)
    (T : PeriodicContour qL word reverse phase)
    (e : ZMod M ↪ ZMod L)
    (he : ∀ a b, (e a).val < (e b).val ↔ a.val < b.val)
    (hclosed : ∀ a, ∃ b, e b = T.1.partner (e a))
    (hq : ∀ a, qL (e a) = offset + qM a) :
    PeriodicContour qM word reverse (phase + offset) := by
  refine ⟨restrict T.1 e he hclosed, ?_⟩
  intro a
  have h := T.2 (e a)
  rw [← restrict_partner_image T.1 e he hclosed a] at h
  simpa only [hq, add_assoc] using h

theorem periodMap_apply_val (K m : ℕ) [NeZero K] [NeZero m]
    (a : ZMod (2 * K * m)) :
    periodMap K m a = (a.val : ZMod (2 * K)) := by
  change (ZMod.cast a : ZMod (2 * K)) = _
  exact ZMod.cast_eq_val a

theorem periodMap_interval (K m d : ℕ) [NeZero K] [NeZero m] [NeZero d]
    (start : ℕ) (hbound : start + 2 * K * d ≤ 2 * K * m)
    (a : ZMod (2 * K * d)) :
    periodMap K m (intervalEmbedding start hbound a) =
      (start : ZMod (2 * K)) + periodMap K d a := by
  rw [periodMap_apply_val, intervalEmbedding_val, Nat.cast_add, periodMap_apply_val]

/-- A whole-period interval closed under the original matching is an actual
smaller Ginibre contour.  Its root phase is the original phase shifted by
the starting side occurrence. -/
noncomputable def restrictGinibreContour (K m d : ℕ)
    [NeZero K] [NeZero m] [NeZero d]
    (phase : ZMod (2 * K)) (T : NonemptyGinibreContour K m phase)
    (start : ℕ) (hbound : start + 2 * K * d ≤ 2 * K * m)
    (hclosed : ∀ a : ZMod (2 * K * d),
      start ≤ (T.1.partner (intervalEmbedding start hbound a)).val ∧
      (T.1.partner (intervalEmbedding start hbound a)).val < start + 2 * K * d) :
    NonemptyGinibreContour K d (phase + (start : ZMod (2 * K))) :=
  restrictPeriodic (periodMap K m) (periodMap K d)
    (ginibreLetter K) reverseLetter phase (start : ZMod (2 * K)) T
    (intervalEmbedding start hbound) (intervalEmbedding_order start hbound)
    (interval_closed T.1 start hbound hclosed)
    (periodMap_interval K m d start hbound)

/-- The first `K` literal ascending side occurrences of a nonempty contour. -/
def ascendingSlot (K m : ℕ) (i : Fin K) : ZMod (2 * K * m) := (i.val : ℕ)

theorem ascendingSlot_val (K m : ℕ) [NeZero K] [NeZero m] (i : Fin K) :
    (ascendingSlot K m i).val = i.val := by
  apply ZMod.val_natCast_of_lt
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hmul : 2 * K ≤ 2 * K * m := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 * K) hm
  have hi := i.isLt
  omega

theorem periodMap_ascendingSlot (K m : ℕ) [NeZero K] [NeZero m] (i : Fin K) :
    (periodMap K m (ascendingSlot K m i)).val = i.val := by
  rw [periodMap_apply_val, ascendingSlot_val]
  apply ZMod.val_natCast_of_lt
  have hi := i.isLt
  omega

/-- The actual side occurrence paired with one ascending spine side. -/
def spineMate (K m : ℕ) [NeZero K]
    (T : NonemptyGinibreContour K m 0) (i : Fin K) : ℕ :=
  (T.1.partner (ascendingSlot K m i)).val

/-- Its color forces its exact residue in the descending half of the word. -/
theorem spineMate_residue (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) (i : Fin K) :
    i.val + spineMate K m T i % (2 * K) + 1 = 2 * K := by
  have h := T.2 (ascendingSlot K m i)
  simp only [zero_add] at h
  have hh := (ginibreLetter_eq_reverse_iff K _ _).1 h
  rw [periodMap_ascendingSlot, periodMap_apply_val, ZMod.val_natCast] at hh
  exact hh

/-- No first-spine side is paired inside the ascending segment. -/
theorem le_spineMate (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) (i : Fin K) :
    K ≤ spineMate K m T i := by
  have hres := spineMate_residue K m T i
  have hmod := Nat.mod_le (spineMate K m T i) (2 * K)
  have hi := i.isLt
  omega

/-- The actual first-spine mates are strictly nested. -/
theorem spineMate_strictAnti (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) {i j : Fin K} (hij : i.val < j.val) :
    spineMate K m T j < spineMate K m T i := by
  have hab : (ascendingSlot K m i).val < (ascendingSlot K m j).val := by
    simpa only [ascendingSlot_val] using hij
  have hbp : (ascendingSlot K m j).val <
      (T.1.partner (ascendingSlot K m i)).val := by
    rw [ascendingSlot_val]
    have h := le_spineMate K m T i
    have hj := j.isLt
    exact lt_of_lt_of_le hj h
  exact T.1.partner_nested hab hbp

end GinibreProducts.Series.TreeContour
