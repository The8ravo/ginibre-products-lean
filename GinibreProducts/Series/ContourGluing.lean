import GinibreProducts.Series.TreeContour
import Mathlib.Data.Finset.Max
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Interval.Finset.Fin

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

/-!
# Gluing the actual side occurrences of a first-spine forest

The side occurrences are the opening sides, their closing sides, and the
occurrences of the ordered child contours.  The position map puts each child
immediately before its closing side, and puts the last child after all closing
sides.  In particular, the first child ends before the first closing side.
-/

set_option autoImplicit false

namespace GinibreProducts.Series.TreeContour

/-- A matching on a finite line.  The last field excludes alternating chords.
At length zero its set of side occurrences is empty. -/
@[ext] structure LinearMatching (N : ℕ) where
  partner : Fin N → Fin N
  involutive : Function.Involutive partner
  no_fixed : ∀ a, partner a ≠ a
  noncrossing : ∀ a c, ¬ (a.val < c.val ∧ c.val < (partner a).val ∧
    (partner a).val < (partner c).val)

def emptyLinearMatching : LinearMatching 0 where
  partner := Fin.elim0
  involutive a := Fin.elim0 a
  no_fixed a := Fin.elim0 a
  noncrossing a := Fin.elim0 a

/-- The exact finite-line coordinates of a nonzero cyclic contour. -/
def contourFinEquiv (N : ℕ) [NeZero N] : Fin N ≃ ZMod N where
  toFun a := (a.val : ZMod N)
  invFun a := ⟨a.val, a.val_lt⟩
  left_inv a := by apply Fin.ext; exact ZMod.val_natCast_of_lt a.isLt
  right_inv a := by apply ZMod.val_injective N; exact ZMod.val_natCast_of_lt a.val_lt

@[simp] theorem contourFinEquiv_val (N : ℕ) [NeZero N] (a : Fin N) :
    (contourFinEquiv N a).val = a.val := ZMod.val_natCast_of_lt a.isLt

@[simp] theorem contourFinEquiv_symm_val (N : ℕ) [NeZero N] (a : ZMod N) :
    ((contourFinEquiv N).symm a).val = a.val := rfl

def Contour.toLinear {N : ℕ} [NeZero N] (T : Contour N) : LinearMatching N where
  partner a := (contourFinEquiv N).symm (T.partner (contourFinEquiv N a))
  involutive a := by simp only [Equiv.apply_symm_apply, T.involutive _,
    Equiv.symm_apply_apply]
  no_fixed a := by
    intro h
    apply T.no_fixed (contourFinEquiv N a)
    simpa only [Equiv.apply_symm_apply] using congrArg (contourFinEquiv N) h
  noncrossing a c := by
    intro h
    apply T.noncrossing (contourFinEquiv N a) (contourFinEquiv N c)
    apply crossing_of_val_order
    · simpa only [contourFinEquiv_val] using h.1
    · simpa only [contourFinEquiv_val, contourFinEquiv_symm_val] using h.2.1
    · simpa only [contourFinEquiv_symm_val] using h.2.2

/-- Involutivity turns a linear noncrossing proof into cyclic noncrossing. -/
theorem noncrossing_of_linear {N : ℕ} [NeZero N]
    (p : ZMod N → ZMod N) (hp : Function.Involutive p)
    (hn : ∀ a c, ¬ (a.val < c.val ∧ c.val < (p a).val ∧
      (p a).val < (p c).val)) :
    ∀ a c, ¬ Crossing a (p a) c (p c) := by
  intro a c h
  rcases (crossing_iff_val_order a (p a) c (p c)).1 h with h | h | h | h
  · exact hn a c h
  · exact hn c (p a) (by simpa only [hp a] using h)
  · exact hn (p a) (p c) (by simpa only [hp a, hp c] using h)
  · exact hn (p c) a (by simpa only [hp c] using h)

variable {K : ℕ}

/-- Total length of the children strictly before child `j`. -/
def spinePrefix (n : Fin (K + 1) → ℕ) (j : Fin (K + 1)) : ℕ :=
  ∑ i ∈ Finset.Iio j, n i

theorem spinePrefix_add_le (n : Fin (K + 1) → ℕ) {i j : Fin (K + 1)}
    (hij : i < j) : spinePrefix n i + n i ≤ spinePrefix n j := by
  have hs : insert i (Finset.Iio i) ⊆ Finset.Iio j := by
    rw [Finset.Iio_insert]
    exact fun k hk => Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hk).trans_lt hij)
  simpa only [spinePrefix, Finset.sum_insert (by simp : i ∉ Finset.Iio i), Nat.add_comm] using
    Finset.sum_le_sum_of_subset (f := n) hs

theorem spinePrefix_add_le_sum (n : Fin (K + 1) → ℕ) (i : Fin (K + 1)) :
    spinePrefix n i + n i ≤ ∑ j, n j := by
  have hi : i ∉ Finset.Iio i := by simp
  have h := Finset.sum_le_sum_of_subset (f := n)
    (Finset.subset_univ (insert i (Finset.Iio i)))
  simpa only [Finset.sum_insert hi, spinePrefix, Nat.add_comm] using h

def spineChildStart (n : Fin (K + 1) → ℕ) (j : Fin (K + 1)) : ℕ :=
  K + j.val + spinePrefix n j

def spineChildEnd (n : Fin (K + 1) → ℕ) (j : Fin (K + 1)) : ℕ :=
  spineChildStart n j + n j

@[simp] theorem spinePrefix_zero (n : Fin (K + 1) → ℕ) : spinePrefix n 0 = 0 := by
  rw [spinePrefix, ← bot_eq_zero, Finset.Iio_bot, Finset.sum_empty]

theorem spinePrefix_succ (n : Fin (K + 1) → ℕ) (i : Fin K) :
    spinePrefix n i.succ = spinePrefix n i.castSucc + n i.castSucc := by
  have hs : Finset.Iio i.succ = insert i.castSucc (Finset.Iio i.castSucc) := by
    ext j
    simp only [Finset.mem_Iio, Finset.mem_insert, Fin.ext_iff, Fin.lt_def,
      Fin.val_castSucc, Fin.val_succ]
    omega
  have hi : i.castSucc ∉ Finset.Iio i.castSucc := by simp
  simp only [spinePrefix, hs, Finset.sum_insert hi]
  omega

@[simp] theorem spineChildStart_zero (n : Fin (K + 1) → ℕ) :
    spineChildStart n 0 = K := by simp [spineChildStart]

theorem spineChildStart_succ (n : Fin (K + 1) → ℕ) (i : Fin K) :
    spineChildStart n i.succ = spineChildEnd n i.castSucc + 1 := by
  dsimp [spineChildStart, spineChildEnd]
  rw [spinePrefix_succ]
  omega

@[simp] theorem spineChildEnd_last (n : Fin (K + 1) → ℕ) :
    spineChildEnd n (Fin.last K) = 2 * K + ∑ j, n j := by
  have hsum : (∑ j, n j) = n (Fin.last K) + spinePrefix n (Fin.last K) := by
    rw [← Finset.Iic_top, Fin.top_eq_last, ← Finset.Iio_insert,
      Finset.sum_insert (by simp), spinePrefix]
  simp only [spineChildEnd, spineChildStart, Fin.val_last, hsum]
  omega

theorem spineChildEnd_lt_start (n : Fin (K + 1) → ℕ)
    {i j : Fin (K + 1)} (hij : i < j) :
    spineChildEnd n i < spineChildStart n j := by
  have h := spinePrefix_add_le n hij
  have hij' : i.val < j.val := hij
  dsimp [spineChildStart, spineChildEnd]
  omega

theorem spineChildStart_le_end (n : Fin (K + 1) → ℕ) (j : Fin (K + 1)) :
    spineChildStart n j ≤ spineChildEnd n j := by
  dsimp [spineChildEnd]; omega

theorem spineChildEnd_le_length (n : Fin (K + 1) → ℕ) (j : Fin (K + 1)) :
    spineChildEnd n j ≤ 2 * K + ∑ i, n i := by
  have h := spinePrefix_add_le_sum n j
  have hj := j.isLt
  dsimp [spineChildEnd, spineChildStart]
  omega

theorem spineChildEnd_lt_length (n : Fin (K + 1) → ℕ) (j : Fin K) :
    spineChildEnd n j.castSucc < 2 * K + ∑ i, n i := by
  have h := spinePrefix_add_le_sum n j.castSucc
  have hj := j.isLt
  dsimp [spineChildEnd, spineChildStart]
  omega

/-- Openings, their closing sides, and the literal child-side occurrences. -/
abbrev SpineSlot (K : ℕ) (n : Fin (K + 1) → ℕ) :=
  Fin K ⊕ (Fin K ⊕ (Σ j : Fin (K + 1), Fin (n j)))

def spineSlotPosition (n : Fin (K + 1) → ℕ) : SpineSlot K n → ℕ
  | .inl i => i.val
  | .inr (.inl i) => spineChildEnd n (Fin.rev i).castSucc
  | .inr (.inr ⟨j, x⟩) => spineChildStart n j + x.val

theorem spineSlotPosition_lt (n : Fin (K + 1) → ℕ) (a : SpineSlot K n) :
    spineSlotPosition n a < 2 * K + ∑ i, n i := by
  rcases a with i | (i | ⟨j, x⟩)
  · dsimp [spineSlotPosition]; have hi := i.isLt; omega
  · exact spineChildEnd_lt_length n (Fin.rev i)
  · have h := spineChildEnd_le_length n j
    have hx := x.isLt
    dsimp [spineSlotPosition, spineChildEnd] at *
    omega

theorem spineSlotPosition_injective (n : Fin (K + 1) → ℕ) :
    Function.Injective (spineSlotPosition n) := by
  have sameBlock {i j : Fin (K + 1)} {x y : ℕ} (hx : x ≤ n i) (hy : y ≤ n j)
      (h : spineChildStart n i + x = spineChildStart n j + y) : i = j := by
    by_contra hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hsep := spineChildEnd_lt_start n hlt
      unfold spineChildEnd at hsep
      omega
    · have hsep := spineChildEnd_lt_start n hgt
      unfold spineChildEnd at hsep
      omega
  intro a b h
  rcases a with i | (i | ⟨j, x⟩) <;> rcases b with i' | (i' | ⟨j', x'⟩) <;>
    simp only [spineSlotPosition, spineChildEnd] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · have := i.isLt
    unfold spineChildStart at h
    omega
  · have := i.isLt
    unfold spineChildStart at h
    omega
  · have := i'.isLt
    unfold spineChildStart at h
    omega
  · have hi := sameBlock le_rfl le_rfl h
    obtain rfl := Fin.rev_injective (Fin.castSucc_injective K hi)
    rfl
  · have hj := sameBlock le_rfl x'.isLt.le h
    subst j'
    have := x'.isLt
    omega
  · have := i'.isLt
    unfold spineChildStart at h
    omega
  · have hj := sameBlock x.isLt.le le_rfl h
    subst j
    have := x.isLt
    omega
  · obtain rfl := sameBlock x.isLt.le x'.isLt.le h
    have hx : x = x' := Fin.ext (Nat.add_left_cancel h)
    cases hx
    rfl

/-- Ordered coordinates on all occurrences, with no quotient by tree symmetry. -/
noncomputable def spineSlotEquiv (n : Fin (K + 1) → ℕ) :
    SpineSlot K n ≃ Fin (2 * K + ∑ i, n i) := by
  classical
  let f : SpineSlot K n → Fin (2 * K + ∑ i, n i) :=
    fun a => ⟨spineSlotPosition n a, spineSlotPosition_lt n a⟩
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card f).2
  constructor
  · intro a b h
    exact spineSlotPosition_injective n (congrArg Fin.val h)
  · simp only [SpineSlot, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
    omega

@[simp] theorem spineSlotEquiv_val (n : Fin (K + 1) → ℕ) (a : SpineSlot K n) :
    (spineSlotEquiv n a).val = spineSlotPosition n a := rfl

/-- The root spine swaps each opening with its own closing side.  Child
occurrences keep their actual local partner. -/
def spineSlotPartner (n : Fin (K + 1) → ℕ) (T : ∀ j, LinearMatching (n j)) :
    SpineSlot K n → SpineSlot K n
  | .inl i => .inr (.inl i)
  | .inr (.inl i) => .inl i
  | .inr (.inr ⟨j, x⟩) => .inr (.inr ⟨j, (T j).partner x⟩)

theorem spineSlotPartner_involutive (n : Fin (K + 1) → ℕ)
    (T : ∀ j, LinearMatching (n j)) : Function.Involutive (spineSlotPartner n T) := by
  rintro (i | (i | ⟨j, x⟩))
  · rfl
  · rfl
  · simp only [spineSlotPartner, (T j).involutive x]

theorem spineSlotPartner_no_fixed (n : Fin (K + 1) → ℕ)
    (T : ∀ j, LinearMatching (n j)) (a : SpineSlot K n) :
    spineSlotPartner n T a ≠ a := by
  rcases a with i | (i | ⟨j, x⟩)
  · simp [spineSlotPartner]
  · simp [spineSlotPartner]
  · intro h
    have he : (T j).partner x = x := by
      simpa only [spineSlotPartner, Sum.inr.injEq, Sigma.mk.inj_iff,
        heq_eq_eq, true_and] using h
    exact (T j).no_fixed x he

theorem spineSlotPartner_noncrossing (n : Fin (K + 1) → ℕ)
    (T : ∀ j, LinearMatching (n j)) (a c : SpineSlot K n) :
    ¬ (spineSlotPosition n a < spineSlotPosition n c ∧
      spineSlotPosition n c < spineSlotPosition n (spineSlotPartner n T a) ∧
      spineSlotPosition n (spineSlotPartner n T a) <
        spineSlotPosition n (spineSlotPartner n T c)) := by
  have hstart (j : Fin (K + 1)) : K ≤ spineChildStart n j := by
    dsimp [spineChildStart]; omega
  have hend (j : Fin (K + 1)) : K ≤ spineChildEnd n j :=
    le_trans (hstart j) (spineChildStart_le_end n j)
  have hchild (j : Fin (K + 1)) (x : Fin (n j)) :
      spineChildStart n j + x.val < spineChildEnd n j := by
    dsimp [spineChildEnd]; exact Nat.add_lt_add_left x.isLt _
  intro h
  rcases a with i | (i | ⟨j, x⟩) <;>
    rcases c with i' | (i' | ⟨j', x'⟩) <;>
    dsimp [spineSlotPosition, spineSlotPartner] at h
  · have hij : (Fin.rev i').castSucc < (Fin.rev i).castSucc :=
      Fin.rev_lt_rev.mpr h.1
    have := spineChildEnd_lt_start n hij
    have := spineChildStart_le_end n (Fin.rev i).castSucc
    omega
  · have hi' := i'.isLt; have := hend (Fin.rev i).castSucc; omega
  · rcases lt_trichotomy j' (Fin.rev i).castSucc with hij | hij | hij
    · have := spineChildEnd_lt_start n hij
      have := hchild j' ((T j').partner x')
      have := spineChildStart_le_end n (Fin.rev i).castSucc
      omega
    · subst j'; have := hchild (Fin.rev i).castSucc ((T _).partner x'); omega
    · have := spineChildEnd_lt_start n hij; omega
  · have hi := i.isLt; have := hend (Fin.rev i).castSucc; omega
  · have hi := i.isLt; have := hend (Fin.rev i).castSucc; omega
  · have hi := i.isLt; have := hend (Fin.rev i).castSucc; omega
  · have hi' := i'.isLt; have := hstart j; omega
  · have hi' := i'.isLt; have := hstart j; omega
  · rcases lt_trichotomy j j' with hij | hij | hij
    · have := spineChildEnd_lt_start n hij
      have := hchild j ((T j).partner x)
      omega
    · subst j'
      exact (T j).noncrossing x x' (by omega)
    · have := spineChildEnd_lt_start n hij
      have := hchild j' x'
      omega

/-- Transport a literal occurrence matching through a bijection of positions. -/
def contourAlongEquiv {S : Type*} {N : ℕ} (e : S ≃ ZMod N)
    (p : S → S) (hp : Function.Involutive p) (hf : ∀ a, p a ≠ a)
    (hn : ∀ a c, ¬ Crossing (e a) (e (p a)) (e c) (e (p c))) : Contour N where
  partner a := e (p (e.symm a))
  involutive a := by simp only [Equiv.symm_apply_apply, hp _, Equiv.apply_symm_apply]
  no_fixed a := by
    intro h
    apply hf (e.symm a)
    simpa only [Equiv.symm_apply_apply] using congrArg e.symm h
  noncrossing a c := by
    simpa only [Equiv.apply_symm_apply] using hn (e.symm a) (e.symm c)

@[simp] theorem contourAlongEquiv_partner {S : Type*} {N : ℕ}
    (e : S ≃ ZMod N) (p : S → S) (hp : Function.Involutive p)
    (hf : ∀ a, p a ≠ a)
    (hn : ∀ a c, ¬ Crossing (e a) (e (p a)) (e c) (e (p c))) (a : S) :
    (contourAlongEquiv e p hp hf hn).partner (e a) = e (p a) := by
  simp only [contourAlongEquiv, Equiv.symm_apply_apply]

/-- The generic uncolored glue on a finite line, including empty children. -/
noncomputable def glueSpineLinear (n : Fin (K + 1) → ℕ)
    (T : ∀ j, LinearMatching (n j)) : LinearMatching (2 * K + ∑ j, n j) := by
  let e := spineSlotEquiv n
  let p := spineSlotPartner n T
  refine ⟨fun a => e (p (e.symm a)), ?_, ?_, ?_⟩
  · intro a
    change e (p (e.symm (e (p (e.symm a))))) = a
    rw [Equiv.symm_apply_apply]
    exact (congrArg e (spineSlotPartner_involutive n T (e.symm a))).trans (e.apply_symm_apply a)
  · intro a h
    apply spineSlotPartner_no_fixed n T (e.symm a)
    simpa only [Equiv.symm_apply_apply] using congrArg e.symm h
  · intro a c h
    apply spineSlotPartner_noncrossing n T (e.symm a) (e.symm c)
    simpa only [← spineSlotEquiv_val, e, p, Equiv.apply_symm_apply] using h

@[simp] theorem glueSpineLinear_partner_slot (n : Fin (K + 1) → ℕ)
    (T : ∀ j, LinearMatching (n j)) (a : SpineSlot K n) :
    (glueSpineLinear n T).partner (spineSlotEquiv n a) =
      spineSlotEquiv n (spineSlotPartner n T a) := by
  simp only [glueSpineLinear, Equiv.symm_apply_apply]

/-- A finite linear matching is the same actual noncrossing matching when its
positions are read cyclically. -/
def LinearMatching.toContour {N : ℕ} [NeZero N] (T : LinearMatching N) : Contour N :=
  contourAlongEquiv (contourFinEquiv N) T.partner T.involutive T.no_fixed (by
    intro a c h
    rcases (crossing_iff_val_order _ _ _ _).1 h with h | h | h | h
    · exact T.noncrossing a c (by simpa only [contourFinEquiv_val] using h)
    · exact T.noncrossing c (T.partner a) (by
        simpa only [T.involutive a, contourFinEquiv_val] using h)
    · exact T.noncrossing (T.partner a) (T.partner c) (by
        simpa only [T.involutive a, T.involutive c, contourFinEquiv_val] using h)
    · exact T.noncrossing (T.partner c) a (by
        simpa only [T.involutive c, contourFinEquiv_val] using h))

@[simp] theorem LinearMatching.toContour_partner {N : ℕ} [NeZero N]
    (T : LinearMatching N) (a : Fin N) :
    T.toContour.partner (contourFinEquiv N a) = contourFinEquiv N (T.partner a) :=
  contourAlongEquiv_partner _ _ _ _ _ a

@[simp] theorem Contour.toLinear_toContour {N : ℕ} [NeZero N] (T : Contour N) :
    T.toLinear.toContour = T := by
  apply Contour.ext
  funext a
  obtain ⟨b, rfl⟩ := (contourFinEquiv N).surjective a
  rw [LinearMatching.toContour_partner]
  simp only [Contour.toLinear, Equiv.apply_symm_apply]

@[simp] theorem LinearMatching.toContour_toLinear {N : ℕ} [NeZero N]
    (T : LinearMatching N) : T.toContour.toLinear = T := by
  apply LinearMatching.ext
  funext a
  change (contourFinEquiv N).symm (T.toContour.partner (contourFinEquiv N a)) =
    T.partner a
  rw [LinearMatching.toContour_partner, Equiv.symm_apply_apply]

/-- A zero-size child has no side occurrences; every positive child retains
the exact partner of its given cyclic contour. -/
def ginibreChildLinear (K : ℕ) [NeZero K] (phase : ZMod (2 * K))
    (d : ℕ) (T : GinibreContour K phase d) : LinearMatching (2 * K * d) := by
  cases d with
  | zero => simpa only [Nat.mul_zero] using emptyLinearMatching
  | succ d => exact T.1.toLinear

theorem ginibreChildLinear_compatible (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (d : ℕ) (T : GinibreContour K phase d)
    (a : Fin (2 * K * d)) :
    ginibreLetter K (phase + (a.val : ZMod (2 * K))) =
      reverseLetter (ginibreLetter K
        (phase + ((ginibreChildLinear K phase d T).partner a).val)) := by
  cases d with
  | zero => exact Fin.elim0 (Fin.cast (Nat.mul_zero (2 * K)) a)
  | succ d =>
    have h := T.2 (contourFinEquiv (2 * K * (d + 1)) a)
    simpa only [periodMap_apply_val, contourFinEquiv_val, ginibreChildLinear,
      Contour.toLinear, contourFinEquiv_symm_val] using h

end GinibreProducts.Series.TreeContour
