import GinibreProducts.Series.ContourGluing

/-!
# Literal partial Ginibre contours

The endpoints of a partial word are distinct corners.  Its matching is on a
finite line, so compatibility is read at literal positions before reducing
the letters modulo one period.  No reduction modulo the partial length is
used in the color condition.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Series.TreeContour

instance linearMatchingFinite (N : ℕ) : Finite (LinearMatching N) := by
  apply Finite.of_injective (fun T : LinearMatching N => T.partner)
  intro T U h
  exact LinearMatching.ext h

noncomputable instance linearMatchingFintype (N : ℕ) : Fintype (LinearMatching N) :=
  Fintype.ofFinite _

def PartialCompatible (K : ℕ) [NeZero K] {L : ℕ}
    (phase : ZMod (2 * K)) (T : LinearMatching L) : Prop :=
  ∀ a, ginibreLetter K (phase + (a.val : ZMod (2 * K))) =
    reverseLetter (ginibreLetter K (phase + ((T.partner a).val : ZMod (2 * K))))

abbrev PartialGinibreContour (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (L : ℕ) :=
  {T : LinearMatching L // PartialCompatible K phase T}

abbrev LowerPartialContour (K i m : ℕ) [NeZero K] :=
  PartialGinibreContour K ((2 * K - i : ℕ) : ZMod (2 * K)) (2 * i + 2 * K * m)

abbrev UpperPartialContour (K i m : ℕ) [NeZero K] :=
  PartialGinibreContour K (i : ZMod (2 * K)) (2 * (K - i) + 2 * K * m)

theorem ginibreLetter_injective (K : ℕ) [NeZero K] :
    Function.Injective (ginibreLetter K) := by
  intro p q h
  apply ZMod.val_injective (2 * K)
  have hp := p.val_lt
  have hq := q.val_lt
  by_cases hpK : p.val < K <;> by_cases hqK : q.val < K <;>
    simp [ginibreLetter, hpK, hqK, Prod.mk.injEq, Fin.ext_iff] at h <;> omega

/-- A word condition on a forced spine.  It refers only to literal letters;
the matching, the cut intervals, and their invariance are proved below. -/
structure PartialSpineWord (K r : ℕ) [NeZero K]
    (phase beta : ZMod (2 * K)) : Prop where
  spine_le : r ≤ K
  phase_add : phase + (r : ZMod (2 * K)) = beta
  opposite : ∀ a : Fin r,
    ginibreLetter K (phase + (a.val : ZMod (2 * K))) =
      reverseLetter (ginibreLetter K (beta + ((Fin.rev a).val : ZMod (2 * K))))

theorem lowerPartialSpineWord (K i : ℕ) [NeZero K] (hi : i ≤ K) :
    PartialSpineWord K i ((2 * K - i : ℕ) : ZMod (2 * K)) 0 where
  spine_le := hi
  phase_add := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : i ≤ 2 * K)]
    simp
  opposite a := by
    apply (ginibreLetter_eq_reverse_iff K _ _).2
    have ha := a.isLt
    have hr := (Fin.rev a).isLt
    rw [← Nat.cast_add, zero_add,
      ZMod.val_natCast_of_lt (by omega : 2 * K - i + a.val < 2 * K),
      ZMod.val_natCast_of_lt (by omega : (Fin.rev a).val < 2 * K)]
    simp only [Fin.val_rev]
    omega

theorem upperPartialSpineWord (K i : ℕ) [NeZero K] (hi : i ≤ K) :
    PartialSpineWord K (K - i) (i : ZMod (2 * K)) (K : ZMod (2 * K)) where
  spine_le := by omega
  phase_add := by rw [← Nat.cast_add, Nat.add_sub_of_le hi]
  opposite a := by
    apply (ginibreLetter_eq_reverse_iff K _ _).2
    have ha := a.isLt
    have hr := (Fin.rev a).isLt
    rw [← Nat.cast_add, ← Nat.cast_add,
      ZMod.val_natCast_of_lt (by omega : i + a.val < 2 * K),
      ZMod.val_natCast_of_lt (by omega : K + (Fin.rev a).val < 2 * K)]
    simp only [Fin.val_rev]
    omega

def finIntervalEmbedding {L M : ℕ} (start : ℕ) (hb : start + M ≤ L) : Fin M ↪ Fin L where
  toFun a := ⟨start + a.val, by have := a.isLt; omega⟩
  inj' a b h := by
    apply Fin.ext
    have hv := congrArg Fin.val h
    change start + a.val = start + b.val at hv
    omega

@[simp] theorem finIntervalEmbedding_val {L M : ℕ} (start : ℕ)
    (hb : start + M ≤ L) (a : Fin M) :
    (finIntervalEmbedding start hb a).val = start + a.val := rfl

noncomputable def restrictLinearInterval {L M : ℕ} (T : LinearMatching L)
    (start : ℕ) (hb : start + M ≤ L)
    (hc : ∀ a : Fin M,
      start ≤ (T.partner (finIntervalEmbedding start hb a)).val ∧
      (T.partner (finIntervalEmbedding start hb a)).val < start + M) : LinearMatching M := by
  let e := finIntervalEmbedding start hb
  let p : Fin M → Fin M := fun a =>
    ⟨(T.partner (e a)).val - start, by
      have h := hc a
      change start ≤ (T.partner (e a)).val ∧ (T.partner (e a)).val < start + M at h
      omega⟩
  have hp (a : Fin M) : e (p a) = T.partner (e a) := by
    apply Fin.ext
    have h := hc a
    change start ≤ (T.partner (e a)).val ∧ (T.partner (e a)).val < start + M at h
    change start + ((T.partner (e a)).val - start) = (T.partner (e a)).val
    omega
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
    change start + a.val < start + c.val ∧
      start + c.val < start + (p a).val ∧
      start + (p a).val < start + (p c).val
    omega

theorem restrictLinearInterval_partner_image {L M : ℕ} (T : LinearMatching L)
    (start : ℕ) (hb : start + M ≤ L)
    (hc : ∀ a : Fin M,
      start ≤ (T.partner (finIntervalEmbedding start hb a)).val ∧
      (T.partner (finIntervalEmbedding start hb a)).val < start + M)
    (a : Fin M) :
    finIntervalEmbedding start hb ((restrictLinearInterval T start hb hc).partner a) =
      T.partner (finIntervalEmbedding start hb a) := by
  apply Fin.ext
  have h := hc a
  change start + ((T.partner (finIntervalEmbedding start hb a)).val - start) = _
  omega

theorem LinearMatching.partner_mem_openInterval {L : ℕ} (T : LinearMatching L)
    {a x : Fin L} (hax : a.val < x.val) (hxp : x.val < (T.partner a).val) :
    a.val < (T.partner x).val ∧ (T.partner x).val < (T.partner a).val := by
  letI : NeZero L := ⟨by have := a.isLt; omega⟩
  have h := T.toContour.partner_mem_openInterval
    (a := contourFinEquiv L a) (x := contourFinEquiv L x)
    (by simpa only [contourFinEquiv_val] using hax)
    (by simpa only [LinearMatching.toContour_partner, contourFinEquiv_val] using hxp)
  simpa only [LinearMatching.toContour_partner, contourFinEquiv_val] using h

theorem LinearMatching.partner_mem_between_mates {L : ℕ} (T : LinearMatching L)
    {a b x : Fin L} (hab : b.val = a.val + 1)
    (hbp : b.val < (T.partner b).val)
    (hl : (T.partner b).val < x.val) (hr : x.val < (T.partner a).val) :
    (T.partner b).val < (T.partner x).val ∧
      (T.partner x).val < (T.partner a).val := by
  letI : NeZero L := ⟨by have := a.isLt; omega⟩
  have h := T.toContour.partner_mem_between_mates
    (a := contourFinEquiv L a) (b := contourFinEquiv L b) (x := contourFinEquiv L x)
    (by simpa only [contourFinEquiv_val] using hab)
    (by simpa only [LinearMatching.toContour_partner, contourFinEquiv_val] using hbp)
    (by simpa only [LinearMatching.toContour_partner, contourFinEquiv_val] using hl)
    (by simpa only [LinearMatching.toContour_partner, contourFinEquiv_val] using hr)
  simpa only [LinearMatching.toContour_partner, contourFinEquiv_val] using h

theorem LinearMatching.partner_mem_tail {L : ℕ} (T : LinearMatching L)
    {a x : Fin L} (ha : a.val = 0) (hx : (T.partner a).val < x.val) :
    (T.partner a).val < (T.partner x).val := by
  letI : NeZero L := ⟨by have := a.isLt; omega⟩
  have he : contourFinEquiv L a = 0 := by
    apply ZMod.val_injective L
    simpa only [contourFinEquiv_val, ZMod.val_zero] using ha
  have h := T.toContour.partner_mem_tail (x := contourFinEquiv L x)
    (by simpa only [← he, LinearMatching.toContour_partner, contourFinEquiv_val] using hx)
  simpa only [← he, LinearMatching.toContour_partner, contourFinEquiv_val] using h

variable {K r m : ℕ} [NeZero K] {phase beta : ZMod (2 * K)}

def partialOpening (K r m : ℕ) (a : Fin r) : Fin (2 * r + 2 * K * m) :=
  ⟨a.val, by have := a.isLt; omega⟩

@[simp] theorem partialOpening_val (K r m : ℕ) (a : Fin r) :
    (partialOpening K r m a).val = a.val := rfl

def partialSpineMate (T : PartialGinibreContour K phase (2 * r + 2 * K * m))
    (a : Fin r) : ℕ := (T.1.partner (partialOpening K r m a)).val

theorem partialSpineMate_residue (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) (a : Fin r) :
    partialSpineMate T a % (2 * K) = r + (Fin.rev a).val := by
  have ht := T.2 (partialOpening K r m a)
  change ginibreLetter K (phase + (a.val : ZMod (2 * K))) = _ at ht
  have he := congrArg reverseLetter (ht.symm.trans (W.opposite a))
  simp only [reverseLetter_involutive] at he
  have hp := ginibreLetter_injective K he
  have hp' : (partialSpineMate T a : ZMod (2 * K)) =
      ((r + (Fin.rev a).val : ℕ) : ZMod (2 * K)) := by
    apply add_left_cancel (a := phase)
    simpa only [partialSpineMate, Nat.cast_add, ← W.phase_add, add_assoc] using hp
  have hr := (Fin.rev a).isLt
  have hbound : r + (Fin.rev a).val < 2 * K := by have := W.spine_le; omega
  have hval := congrArg ZMod.val hp'
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hbound] using hval

theorem le_partialSpineMate (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) (a : Fin r) :
    r ≤ partialSpineMate T a := by
  have h := partialSpineMate_residue W T a
  have hle := Nat.mod_le (partialSpineMate T a) (2 * K)
  omega

def partialReversedMate (T : PartialGinibreContour K phase (2 * r + 2 * K * m))
    (a : Fin r) : ℕ := partialSpineMate T (Fin.rev a)

theorem partialReversedMate_residue (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) (a : Fin r) :
    partialReversedMate T a % (2 * K) = r + a.val := by
  simpa only [partialReversedMate, Fin.rev_rev] using partialSpineMate_residue W T (Fin.rev a)

theorem partialReversedMate_strictMono (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) :
    StrictMono (partialReversedMate T) := by
  intro a b hab
  have hrev : (Fin.rev b).val < (Fin.rev a).val := by
    have ha := a.isLt
    have hb := b.isLt
    simp only [Fin.val_rev]
    change a.val < b.val at hab
    omega
  have ha := (Fin.rev a).isLt
  have hmate := le_partialSpineMate W T (Fin.rev b)
  exact (T.1.partner_mem_openInterval
    (a := partialOpening K r m (Fin.rev b)) (x := partialOpening K r m (Fin.rev a))
    hrev (by change (Fin.rev a).val < partialSpineMate T (Fin.rev b); omega)).2

def partialGapStart (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) :
    Fin (r + 1) → ℕ := Fin.cons r (fun a => partialReversedMate T a + 1)

def partialGapEnd (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) :
    Fin (r + 1) → ℕ := Fin.snoc (partialReversedMate T) (2 * r + 2 * K * m)

def partialGapLength (T : PartialGinibreContour K phase (2 * r + 2 * K * m))
    (j : Fin (r + 1)) : ℕ := partialGapEnd T j - partialGapStart T j

theorem partialGapStart_le_end (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) (j : Fin (r + 1)) :
    partialGapStart T j ≤ partialGapEnd T j := by
  by_cases hr : r = 0
  · subst r
    have hj : j = 0 := by
      apply Fin.ext
      change j.val = 0
      have h := j.isLt
      omega
    subst j
    simp [partialGapStart, partialGapEnd]
  · letI : NeZero r := ⟨hr⟩
    by_cases hj0 : j.val = 0
    · have hj : j = 0 := Fin.ext hj0
      subst j
      simp only [partialGapStart, partialGapEnd, Fin.cons_zero, Fin.snoc_apply_zero]
      exact le_partialSpineMate W T (Fin.rev 0)
    · let prev : Fin r := ⟨j.val - 1, by have := j.isLt; omega⟩
      have hjprev : j = prev.succ := by apply Fin.ext; dsimp [prev]; omega
      rw [show partialGapStart T j = partialReversedMate T prev + 1 by
        simp only [partialGapStart, hjprev, Fin.cons_succ]]
      by_cases hjr : j.val < r
      · let curr : Fin r := ⟨j.val, hjr⟩
        have hjcurr : j = curr.castSucc := by apply Fin.ext; rfl
        rw [show partialGapEnd T j = partialReversedMate T curr by
          simp only [partialGapEnd, hjcurr, Fin.snoc_castSucc]]
        have hlt : prev < curr := by change j.val - 1 < j.val; omega
        have h := partialReversedMate_strictMono W T hlt
        omega
      · have hjlast : j = Fin.last r := by apply Fin.ext; have := j.isLt; simp; omega
        simp only [partialGapEnd, hjlast, Fin.snoc_last]
        have h := (T.1.partner (partialOpening K r m (Fin.rev prev))).isLt
        change partialReversedMate T prev < 2 * r + 2 * K * m at h
        omega

theorem partialGapEnd_le_length
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) (j : Fin (r + 1)) :
    partialGapEnd T j ≤ 2 * r + 2 * K * m := by
  refine Fin.lastCases ?_ (fun a => ?_) j
  · simp [partialGapEnd]
  · simpa only [partialGapEnd, Fin.snoc_castSucc, partialReversedMate, partialSpineMate]
      using (T.1.partner (partialOpening K r m (Fin.rev a))).isLt.le

theorem partialGapStart_add_length (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) (j : Fin (r + 1)) :
    partialGapStart T j + partialGapLength T j = partialGapEnd T j :=
  Nat.add_sub_of_le (partialGapStart_le_end W T j)

theorem partialGapEnd_mod (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) (j : Fin (r + 1)) :
    partialGapEnd T j % (2 * K) = (r + j.val) % (2 * K) := by
  refine Fin.lastCases ?_ (fun a => ?_) j
  · simp only [partialGapEnd, Fin.snoc_last, Fin.val_last]
    rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod,
      show r + r = 2 * r by omega]
  · simp only [partialGapEnd, Fin.snoc_castSucc, Fin.val_castSucc,
      partialReversedMate_residue W T]
    symm
    exact Nat.mod_eq_of_lt (by have := a.isLt; have := W.spine_le; omega)

theorem partialGapStart_mod (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) (j : Fin (r + 1)) :
    partialGapStart T j % (2 * K) = (r + j.val) % (2 * K) := by
  refine Fin.cases ?_ (fun a => ?_) j
  · simp [partialGapStart]
  · simp only [partialGapStart, Fin.cons_succ, Fin.val_succ]
    rw [Nat.add_mod, partialReversedMate_residue W T,
      Nat.mod_eq_of_lt (by have := NeZero.pos K; omega : 1 < 2 * K), Nat.add_assoc]

theorem partialGapLength_dvd (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) (j : Fin (r + 1)) :
    2 * K ∣ partialGapLength T j := by
  apply (Nat.modEq_iff_dvd' (partialGapStart_le_end W T j)).1
  change partialGapStart T j % (2 * K) = partialGapEnd T j % (2 * K)
  rw [partialGapStart_mod W T, partialGapEnd_mod W T]

def partialGapPeriods (T : PartialGinibreContour K phase (2 * r + 2 * K * m))
    (j : Fin (r + 1)) : ℕ := partialGapLength T j / (2 * K)

theorem period_mul_partialGapPeriods (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) (j : Fin (r + 1)) :
    2 * K * partialGapPeriods T j = partialGapLength T j := by
  unfold partialGapPeriods
  rw [Nat.mul_comm, Nat.div_mul_cancel (partialGapLength_dvd W T j)]

theorem sum_partialGapLength (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) :
    (∑ j, partialGapLength T j) = 2 * K * m := by
  have hs : (∑ j, partialGapLength T j) + (∑ j, partialGapStart T j) =
      ∑ j, partialGapEnd T j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.add_comm]
    exact partialGapStart_add_length W T j
  have hstart : (∑ j, partialGapStart T j) =
      r + ((∑ a : Fin r, partialReversedMate T a) + r) := by
    simp only [partialGapStart, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.mul_one, Nat.cast_id]
  have hend : (∑ j, partialGapEnd T j) =
      (∑ a : Fin r, partialReversedMate T a) + (2 * r + 2 * K * m) := by
    simp only [partialGapEnd, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rw [hstart, hend] at hs
  omega

theorem sum_partialGapPeriods (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) :
    (∑ j, partialGapPeriods T j) = m := by
  apply Nat.eq_of_mul_eq_mul_left (NeZero.pos (2 * K))
  rw [Finset.mul_sum]
  simp_rw [period_mul_partialGapPeriods W T]
  exact sum_partialGapLength W T

theorem partialGap_closed (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) (j : Fin (r + 1))
    {x : Fin (2 * r + 2 * K * m)}
    (hlo : partialGapStart T j ≤ x.val) (hhi : x.val < partialGapEnd T j) :
    partialGapStart T j ≤ (T.1.partner x).val ∧
      (T.1.partner x).val < partialGapEnd T j := by
  by_cases hr : r = 0
  · subst r
    have hj : j = 0 := by
      apply Fin.ext
      change j.val = 0
      have h := j.isLt
      omega
    subst j
    simp only [partialGapStart, partialGapEnd, Fin.cons_zero] at *
    exact ⟨Nat.zero_le _, (T.1.partner x).isLt⟩
  · letI : NeZero r := ⟨hr⟩
    by_cases hj0 : j.val = 0
    · have hj : j = 0 := Fin.ext hj0
      subst j
      simp only [partialGapStart, partialGapEnd, Fin.cons_zero, Fin.snoc_apply_zero] at *
      have ha : (partialOpening K r m (Fin.rev (0 : Fin r))).val = r - 1 := by
        simp only [partialOpening_val, Fin.val_rev, Fin.val_zero]
      have h := T.1.partner_mem_openInterval
        (a := partialOpening K r m (Fin.rev (0 : Fin r)))
        (by rw [ha]; have := NeZero.pos r; omega) hhi
      rw [ha] at h
      change r - 1 < (T.1.partner x).val ∧
        (T.1.partner x).val < partialReversedMate T 0 at h
      constructor <;> omega
    · let prev : Fin r := ⟨j.val - 1, by have := j.isLt; omega⟩
      have hjprev : j = prev.succ := by apply Fin.ext; dsimp [prev]; omega
      have hs : partialGapStart T j = partialReversedMate T prev + 1 := by
        simp only [partialGapStart, hjprev, Fin.cons_succ]
      by_cases hjr : j.val < r
      · let curr : Fin r := ⟨j.val, hjr⟩
        have hjcurr : j = curr.castSucc := by apply Fin.ext; rfl
        have he : partialGapEnd T j = partialReversedMate T curr := by
          simp only [partialGapEnd, hjcurr, Fin.snoc_castSucc]
        have hab : (partialOpening K r m (Fin.rev prev)).val =
            (partialOpening K r m (Fin.rev curr)).val + 1 := by
          simp only [partialOpening_val, Fin.val_rev]
          dsimp [prev, curr]
          have := j.isLt
          omega
        have hbp : (partialOpening K r m (Fin.rev prev)).val <
            (T.1.partner (partialOpening K r m (Fin.rev prev))).val := by
          have h := le_partialSpineMate W T (Fin.rev prev)
          have hi := (Fin.rev prev).isLt
          change (Fin.rev prev).val < partialSpineMate T (Fin.rev prev)
          omega
        rw [hs] at hlo
        rw [he] at hhi
        rw [hs, he]
        have hleft : (T.1.partner (partialOpening K r m (Fin.rev prev))).val < x.val := by
          change partialReversedMate T prev < x.val
          omega
        have hright : x.val < (T.1.partner (partialOpening K r m (Fin.rev curr))).val := hhi
        have h := T.1.partner_mem_between_mates
          (a := partialOpening K r m (Fin.rev curr))
          (b := partialOpening K r m (Fin.rev prev)) (x := x) hab hbp hleft hright
        change partialReversedMate T prev < (T.1.partner x).val ∧
          (T.1.partner x).val < partialReversedMate T curr at h
        omega
      · have hjlast : j = Fin.last r := by apply Fin.ext; have := j.isLt; simp; omega
        have he : partialGapEnd T j = 2 * r + 2 * K * m := by
          simp only [partialGapEnd, hjlast, Fin.snoc_last]
        have hprev : Fin.rev prev = 0 := by
          apply Fin.ext
          simp only [Fin.val_rev, Fin.val_zero]
          dsimp [prev]
          have := j.isLt
          omega
        rw [hs] at hlo
        rw [he] at hhi
        rw [hs, he]
        have h := T.1.partner_mem_tail
          (a := partialOpening K r m (Fin.rev prev))
          (by rw [hprev]; rfl) (by change partialReversedMate T prev < x.val; omega)
        have hp := (T.1.partner x).isLt
        change partialReversedMate T prev < (T.1.partner x).val at h
        omega

theorem partialGap_phase (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) (j : Fin (r + 1)) :
    phase + (partialGapStart T j : ZMod (2 * K)) = beta + (j.val : ZMod (2 * K)) := by
  have hs : (partialGapStart T j : ZMod (2 * K)) =
      ((r + j.val : ℕ) : ZMod (2 * K)) := by
    apply ZMod.val_injective (2 * K)
    simpa only [ZMod.val_natCast] using partialGapStart_mod W T j
  rw [hs, Nat.cast_add, ← add_assoc, W.phase_add]

theorem cutPartialChild_bound (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) (j : Fin (r + 1))
    (q : ℕ) (hq : partialGapPeriods T j = q + 1) :
    partialGapStart T j + 2 * K * (q + 1) ≤ 2 * r + 2 * K * m := by
  have hlen : 2 * K * (q + 1) = partialGapLength T j := by
    simpa only [hq] using period_mul_partialGapPeriods W T j
  rw [hlen, partialGapStart_add_length W T j]
  exact partialGapEnd_le_length T j

theorem cutPartialChild_closed (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) (j : Fin (r + 1))
    (q : ℕ) (hq : partialGapPeriods T j = q + 1)
    (a : Fin (2 * K * (q + 1))) :
    partialGapStart T j ≤
      (T.1.partner (finIntervalEmbedding (partialGapStart T j)
        (cutPartialChild_bound W T j q hq) a)).val ∧
    (T.1.partner (finIntervalEmbedding (partialGapStart T j)
      (cutPartialChild_bound W T j q hq) a)).val <
      partialGapStart T j + 2 * K * (q + 1) := by
  have hlen : 2 * K * (q + 1) = partialGapLength T j := by
    simpa only [hq] using period_mul_partialGapPeriods W T j
  have hend : partialGapStart T j + 2 * K * (q + 1) = partialGapEnd T j := by
    rw [hlen, partialGapStart_add_length W T j]
  have h := partialGap_closed W T j
    (x := finIntervalEmbedding (partialGapStart T j) (cutPartialChild_bound W T j q hq) a)
    (by simp only [finIntervalEmbedding_val]; omega)
    (by change partialGapStart T j + a.val < partialGapEnd T j
        have ha := a.isLt
        omega)
  exact ⟨h.1, by have hhi := h.2; omega⟩

noncomputable def cutPartialChildPositive (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) (j : Fin (r + 1))
    (q : ℕ) (hq : partialGapPeriods T j = q + 1) :
    NonemptyGinibreContour K (q + 1) (beta + (j.val : ZMod (2 * K))) := by
  let hb := cutPartialChild_bound W T j q hq
  let hc := cutPartialChild_closed W T j q hq
  let U := restrictLinearInterval T.1 (partialGapStart T j) hb hc
  refine ⟨U.toContour, ?_⟩
  intro a
  obtain ⟨x, rfl⟩ := (contourFinEquiv (2 * K * (q + 1))).surjective a
  rw [LinearMatching.toContour_partner]
  simp only [periodMap_apply_val, contourFinEquiv_val]
  have h := T.2 (finIntervalEmbedding (partialGapStart T j) hb x)
  have hp := restrictLinearInterval_partner_image T.1 (partialGapStart T j) hb hc x
  rw [← hp] at h
  simpa only [finIntervalEmbedding_val, Nat.cast_add, ← add_assoc, partialGap_phase W T j] using h

theorem cutPartialChildPositive_partner_image (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) (j : Fin (r + 1))
    (q : ℕ) (hq : partialGapPeriods T j = q + 1) (a : Fin (2 * K * (q + 1))) :
    finIntervalEmbedding (partialGapStart T j) (cutPartialChild_bound W T j q hq)
      ((cutPartialChildPositive W T j q hq).1.toLinear.partner a) =
      T.1.partner (finIntervalEmbedding (partialGapStart T j)
        (cutPartialChild_bound W T j q hq) a) := by
  change finIntervalEmbedding (partialGapStart T j) (cutPartialChild_bound W T j q hq)
    (((restrictLinearInterval T.1 (partialGapStart T j) (cutPartialChild_bound W T j q hq)
      (cutPartialChild_closed W T j q hq)).toContour).toLinear.partner a) = _
  rw [LinearMatching.toContour_toLinear]
  exact restrictLinearInterval_partner_image T.1 _ _ _ a

/-- An independent size argument makes the zero/positive split transparent
without eliminating an equation on a computed interval expression. -/
noncomputable def partialChildBySize (K : ℕ) [NeZero K] (phase : ZMod (2 * K))
    (d : ℕ) (child : ∀ q, d = q + 1 → NonemptyGinibreContour K (q + 1) phase) :
    GinibreContour K phase d :=
  match d with
  | 0 => PUnit.unit
  | q + 1 => child q rfl

theorem partialChildBySize_heq_positive (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (d : ℕ)
    (child : ∀ q, d = q + 1 → NonemptyGinibreContour K (q + 1) phase)
    (q : ℕ) (h : d = q + 1) : HEq (partialChildBySize K phase d child) (child q h) := by
  subst d
  rfl

noncomputable def cutPartialChild (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) (j : Fin (r + 1)) :
    GinibreContour K (beta + (j.val : ZMod (2 * K))) (partialGapPeriods T j) :=
  partialChildBySize K _ (partialGapPeriods T j) (cutPartialChildPositive W T j)

abbrev RawPartialContourForest (K r : ℕ) [NeZero K]
    (beta : ZMod (2 * K)) (m : ℕ) :=
  Sigma fun d : {d : Fin (r + 1) → ℕ // (∑ j, d j) = m} =>
    (j : Fin (r + 1)) → GinibreContour K (beta + (j.val : ZMod (2 * K))) (d.val j)

noncomputable def partialSpineCut (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) :
    RawPartialContourForest K r beta m :=
  ⟨⟨partialGapPeriods T, sum_partialGapPeriods W T⟩, cutPartialChild W T⟩

def emptyPartialGinibreContour (K : ℕ) [NeZero K] (phase : ZMod (2 * K)) :
    PartialGinibreContour K phase 0 :=
  ⟨emptyLinearMatching, fun a => Fin.elim0 a⟩

theorem partialContour_zero_unique (K : ℕ) [NeZero K] (phase : ZMod (2 * K))
    (T U : PartialGinibreContour K phase 0) : T = U := by
  apply Subtype.ext
  apply LinearMatching.ext
  funext a
  exact Fin.elim0 a

/-- A full-period substring retains its actual positions when read as the
cyclic contour rooted at the substring's first corner. -/
noncomputable def partialFullContourEquiv (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (m : ℕ) :
    PartialGinibreContour K phase (2 * K * m) ≃ GinibreContour K phase m := by
  cases m with
  | zero =>
    exact {
      toFun := fun _ => PUnit.unit
      invFun := fun _ => emptyPartialGinibreContour K phase
      left_inv := fun T => partialContour_zero_unique K phase _ T
      right_inv := fun T => by cases T; rfl }
  | succ m =>
    refine {
      toFun := fun T => ⟨T.1.toContour, ?_⟩
      invFun := fun T => ⟨T.1.toLinear, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
    · intro a
      obtain ⟨x, rfl⟩ := (contourFinEquiv (2 * K * (m + 1))).surjective a
      rw [LinearMatching.toContour_partner]
      simp only [periodMap_apply_val, contourFinEquiv_val]
      exact T.2 x
    · exact ginibreChildLinear_compatible K phase (m + 1) T
    · intro T
      apply Subtype.ext
      exact LinearMatching.toContour_toLinear T.1
    · intro T
      apply Subtype.ext
      exact Contour.toLinear_toContour T.1

end GinibreProducts.Series.TreeContour
