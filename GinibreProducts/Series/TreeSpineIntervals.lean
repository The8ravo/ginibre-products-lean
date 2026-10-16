import GinibreProducts.Series.TreeContour
import Mathlib.Data.Finset.Max
import Lean.Elab.Tactic.Omega

/-!
# Intervals cut out by contour chords

These are actual consequences of noncrossing, rather than fields of a proposed
decomposition.  They are used to cut the successive ascending-spine chords of a
periodic colored tree into independently paired contour intervals.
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
  intro heq
  have hab := T.partner_injective (ZMod.val_injective L heq)
  exact h (congrArg ZMod.val hab)

/-- An interior side is paired to another interior side of the same chord. -/
theorem Contour.partner_mem_openInterval (T : Contour L) {a x : ZMod L}
    (hax : a.val < x.val) (hxp : x.val < (T.partner a).val) :
    a.val < (T.partner x).val ∧ (T.partner x).val < (T.partner a).val := by
  have hneq := T.partner_val_ne (by omega : x.val ≠ a.val)
  have hupper : (T.partner x).val < (T.partner a).val := by
    by_contra hbad
    have hgt : (T.partner a).val < (T.partner x).val := by omega
    exact T.noncrossing a x (crossing_of_val_order hax hxp hgt)
  have hnotroot : (T.partner x).val ≠ a.val := by
    intro heq
    have heq' : T.partner x = a := ZMod.val_injective L heq
    have hxa : x = T.partner a := by
      simpa only [T.involutive x] using congrArg T.partner heq'
    have := congrArg ZMod.val hxa
    omega
  have hlower : a.val < (T.partner x).val := by
    by_contra hbad
    have hlt : (T.partner x).val < a.val := by omega
    have hc : Crossing (T.partner x) x a (T.partner a) :=
      crossing_of_val_order hlt hax hxp
    have hn := T.noncrossing (T.partner x) a
    rw [T.involutive x] at hn
    exact hn hc
  exact ⟨hlower, hupper⟩

/-- Successive opening sides before their first mate have nested mates. -/
theorem Contour.partner_nested (T : Contour L) {a b : ZMod L}
    (hab : a.val < b.val) (hbp : b.val < (T.partner a).val) :
    (T.partner b).val < (T.partner a).val :=
  (T.partner_mem_openInterval hab hbp).2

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
  have hnotb : (T.partner x).val ≠ b.val := by
    intro heq
    have hpxb : T.partner x = b := ZMod.val_injective L heq
    have hxeq : x = T.partner b := by
      simpa only [T.involutive x] using congrArg T.partner hpxb
    have := congrArg ZMod.val hxeq
    omega
  have hinnerlower : b.val < (T.partner x).val := by omega
  have hneq : (T.partner x).val ≠ (T.partner b).val :=
    T.partner_val_ne (by omega : x.val ≠ b.val)
  have hlower : (T.partner b).val < (T.partner x).val := by
    by_contra hbad
    have hinnerupper : (T.partner x).val < (T.partner b).val := by omega
    have hinner := T.partner_mem_openInterval hinnerlower hinnerupper
    rw [T.involutive x] at hinner
    omega
  exact ⟨hlower, houter.2⟩

/-- The complementary open interval is also closed under pairing.
The interval here is a literal interval of side occurrences after the chord,
so it does not identify two equal-colored corners.
-/
theorem Contour.partner_mem_tail (T : Contour L) {x : ZMod L}
    (hx : (T.partner 0).val < x.val) :
    (T.partner 0).val < (T.partner x).val := by
  have hx0 : x.val ≠ 0 := by omega
  have hpne0 : (T.partner x).val ≠ 0 := by
    intro hpzero
    have hpx : T.partner x = 0 := by
      apply ZMod.val_injective L
      simpa only [ZMod.val_zero] using hpzero
    have hxeq : x = T.partner 0 := by
      simpa only [T.involutive x] using congrArg T.partner hpx
    have := congrArg ZMod.val hxeq
    omega
  have hneq : (T.partner x).val ≠ (T.partner 0).val :=
    T.partner_val_ne (by simpa only [ZMod.val_zero] using hx0)
  by_contra hbad
  have hpinside : (T.partner x).val < (T.partner 0).val := by omega
  have hpos : (0 : ZMod L).val < (T.partner x).val := by
    simpa only [ZMod.val_zero] using Nat.pos_of_ne_zero hpne0
  have hclosed := T.partner_mem_openInterval hpos hpinside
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
    have hne : (T.partner 0).val ≠ 0 := by
      intro h
      apply T.no_fixed 0
      apply ZMod.val_injective L
      simpa only [ZMod.val_zero] using h
    simpa only [ZMod.val_zero] using Nat.pos_of_ne_zero hne
  have hnonempty : openings.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image openings ZMod.val hnonempty
  have ha' : a.val < (T.partner a).val := (Finset.mem_filter.mp ha).2
  refine ⟨a, ?_⟩
  by_contra hnot
  have hgap : a.val + 1 < (T.partner a).val := by omega
  let x : ZMod L := ((a.val + 1 : ℕ) : ZMod L)
  have hxval : x.val = a.val + 1 :=
    ZMod.val_natCast_of_lt (lt_trans hgap (T.partner a).val_lt)
  have hinside := T.partner_mem_openInterval
    (by omega : a.val < x.val) (by omega : x.val < (T.partner a).val)
  have hxne : (T.partner x).val ≠ x.val := by
    intro heq
    exact T.no_fixed x (ZMod.val_injective L heq)
  have hxopen : x.val < (T.partner x).val := by omega
  have hxmem : x ∈ openings :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxopen⟩
  have hmax' := hmax x hxmem
  omega

end GinibreProducts.Series.TreeContour
