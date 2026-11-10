import GinibreProducts.Series.TreeContour
import Mathlib.Data.Finset.Max
import Lean.Elab.Tactic.Omega

/-!
# Intervals cut out by contour chords

A noncrossing matching closes the intervals between nested chords. Cyclic
order in the finite line coordinates lets the same results be used for
partial and full periodic contours.
-/

namespace GinibreProducts.Series.TreeContour

variable {L : ℕ} [NeZero L]

theorem crossing_of_val_order {a b c d : ZMod L}
    (hac : a.val < c.val) (hcb : c.val < b.val) (hbd : b.val < d.val) :
    Crossing a b c d := by
  unfold Crossing
  rw [ZMod.val_sub (by omega : a.val ≤ c.val),
    ZMod.val_sub (by omega : a.val ≤ b.val),
    ZMod.val_sub (by omega : a.val ≤ d.val)]
  omega
omit [NeZero L] in

theorem Contour.partner_injective (T : Contour L) : Function.Injective T.partner :=
  T.involutive.injective

theorem Contour.partner_val_ne (T : Contour L) {a b : ZMod L}
    (h : a.val ≠ b.val) : (T.partner a).val ≠ (T.partner b).val := by
  simpa only [ne_eq, (ZMod.val_injective L).eq_iff, T.partner_injective.eq_iff] using h

private theorem Contour.partner_val_eq_iff (T : Contour L) {a b : ZMod L} :
    (T.partner a).val = b.val ↔ a.val = (T.partner b).val := by
  simp only [(ZMod.val_injective L).eq_iff]
  constructor <;> intro h <;> simpa only [T.involutive _] using congrArg T.partner h

/-- An interior side is paired to another interior side of the same chord. -/
theorem Contour.partner_mem_openInterval (T : Contour L) {a x : ZMod L}
    (hax : a.val < x.val) (hxp : x.val < (T.partner a).val) :
    a.val < (T.partner x).val ∧ (T.partner x).val < (T.partner a).val := by
  refine ⟨?_, ?_⟩
  · have hne : (T.partner x).val ≠ a.val := by rw [ne_eq, T.partner_val_eq_iff]; omega
    by_contra hbad
    apply T.noncrossing (T.partner x) a
    simpa only [T.involutive x] using
      crossing_of_val_order (by omega : (T.partner x).val < a.val) hax hxp
  · have hne := T.partner_val_ne (by omega : x.val ≠ a.val)
    by_contra hbad
    exact T.noncrossing a x (crossing_of_val_order hax hxp (by omega))

/-- Between the mates of two consecutive opening sides, the pairing is closed.
The adjacency of the opening sides is the reason there is only one interval
between the two nested chords, rather than a union of two intervals.
-/
theorem Contour.partner_mem_between_mates (T : Contour L) {a b x : ZMod L}
    (hab : b.val = a.val + 1) (hbp : b.val < (T.partner b).val)
    (hleft : (T.partner b).val < x.val)
    (hright : x.val < (T.partner a).val) :
    (T.partner b).val < (T.partner x).val ∧
      (T.partner x).val < (T.partner a).val := by
  have houter := T.partner_mem_openInterval (by omega : a.val < x.val) hright
  refine ⟨?_, houter.2⟩
  have hnotb : (T.partner x).val ≠ b.val := by rw [ne_eq, T.partner_val_eq_iff]; omega
  have hneq := T.partner_val_ne (by omega : x.val ≠ b.val)
  by_contra hbad
  have hinner := T.partner_mem_openInterval (a := b) (x := T.partner x) (by omega) (by omega)
  rw [T.involutive x] at hinner
  omega

/-- The complementary open interval is also closed under pairing.
The interval here is a literal interval of side occurrences after the chord,
so it does not identify two equal-colored corners.
-/
theorem Contour.partner_mem_tail (T : Contour L) {x : ZMod L}
    (hx : (T.partner 0).val < x.val) :
    (T.partner 0).val < (T.partner x).val := by
  have hnotroot : (T.partner x).val ≠ (0 : ZMod L).val := by
    rw [ne_eq, T.partner_val_eq_iff]
    omega
  have hneq := T.partner_val_ne (a := x) (b := 0) (by simp only [ZMod.val_zero]; omega)
  by_contra hbad
  have hclosed := T.partner_mem_openInterval (a := 0) (x := T.partner x)
    (by simp only [ZMod.val_zero] at *; omega) (by omega)
  rw [T.involutive x] at hclosed
  omega

/-- Every nonempty noncrossing contour has an adjacent paired pair of sides.
This gives the literal leaf deletion step for the graph/contour correspondence.
-/
theorem Contour.exists_adjacent_pair (T : Contour L) :
    ∃ a : ZMod L, (T.partner a).val = a.val + 1 := by
  classical
  let openings : Finset (ZMod L) :=
    Finset.univ.filter (fun a => a.val < (T.partner a).val)
  have hzero : (0 : ZMod L).val < (T.partner 0).val := by
    rw [ZMod.val_zero, Nat.pos_iff_ne_zero, ne_eq, ZMod.val_eq_zero]
    exact T.no_fixed 0
  have mem_openings (a : ZMod L) : a ∈ openings ↔ a.val < (T.partner a).val := by
    simp [openings]
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image openings ZMod.val ⟨0, (mem_openings 0).2 hzero⟩
  have ha' := (mem_openings a).1 ha
  refine ⟨a, ?_⟩
  by_contra hnot
  have hgap : a.val + 1 < (T.partner a).val := by omega
  let x : ZMod L := ((a.val + 1 : ℕ) : ZMod L)
  have hxval : x.val = a.val + 1 :=
    ZMod.val_natCast_of_lt (lt_trans hgap (T.partner a).val_lt)
  have hinside := T.partner_mem_openInterval
    (by omega : a.val < x.val) (by omega : x.val < (T.partner a).val)
  have hxne : (T.partner x).val ≠ x.val := by
    simpa only [ne_eq, (ZMod.val_injective L).eq_iff] using T.no_fixed x
  have hmax' := hmax x ((mem_openings x).2 (by omega))
  omega

/-- Natural-number coordinates for subtraction in a finite cyclic group. -/
theorem val_sub_eq_if (a b : ZMod L) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val
      else L - (b.val - a.val) := by
  by_cases h : b.val ≤ a.val
  · rw [if_pos h, ZMod.val_sub h]
  · rw [if_neg h]
    have hab : a.val < b.val := by omega
    have hne : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_apply_ne ZMod.val (ne_of_gt hab))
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

variable {M : ℕ} [NeZero M]

/-- An increasing embedding of side occurrences preserves their circular
order, even though the two contours may have different lengths. -/
theorem crossing_embedding_iff (e : ZMod M ↪ ZMod L)
    (he : ∀ a b, (e a).val < (e b).val ↔ a.val < b.val)
    (a b c d : ZMod M) :
    Crossing (e a) (e b) (e c) (e d) ↔ Crossing a b c d := by
  simp only [crossing_iff_val_order, he]

theorem periodMap_apply_val (K m : ℕ) [NeZero K] [NeZero m]
    (a : ZMod (2 * K * m)) :
    periodMap K m a = (a.val : ZMod (2 * K)) := by
  change (ZMod.cast a : ZMod (2 * K)) = _
  exact ZMod.cast_eq_val a

end GinibreProducts.Series.TreeContour
