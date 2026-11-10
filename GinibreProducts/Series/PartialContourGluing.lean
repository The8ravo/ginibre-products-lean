import GinibreProducts.Series.PartialContour

/-!
# Partial forced-spine gluing and its actual inverse

The spine length and the number of matrix colors are independent.  The
children are full-period contours at their literal phases.  Their side
occurrences are inserted into the ordered slot carrier of `ContourGluing`.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Series.TreeContour

/-- Read a child of known positive size in the positive contour type. -/
private def ginibreContourPositive {K d : ℕ} [NeZero K] {phase : ZMod (2 * K)}
    (T : GinibreContour K phase d) (q : ℕ) (h : d = q + 1) :
    NonemptyGinibreContour K (q + 1) phase := by
  subst d
  exact T

private theorem ginibreContourPositive_heq {K d : ℕ} [NeZero K]
    {phase : ZMod (2 * K)} (T : GinibreContour K phase d)
    (q : ℕ) (h : d = q + 1) : HEq (ginibreContourPositive T q h) T := by
  cases h
  rfl

private theorem ginibreContour_heq_zero {K d e : ℕ} [NeZero K]
    {phase : ZMod (2 * K)} (T : GinibreContour K phase d)
    (U : GinibreContour K phase e) (hd : d = 0) (he : e = 0) : HEq T U := by
  subst d
  subst e
  change PUnit at T U
  cases T
  cases U
  rfl

private theorem ginibreChildLinear_partner_positive_val (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (d : ℕ) (T : GinibreContour K phase d)
    (q : ℕ) (h : d = q + 1) (a : Fin (2 * K * d)) :
    ((ginibreChildLinear K phase d T).partner a).val =
      ((ginibreContourPositive T q h).1.partner
        (a.val : ZMod (2 * K * (q + 1)))).val := by
  cases d with
  | zero => omega
  | succ d =>
    have hq : q = d := by omega
    subst q
    cases h
    rfl

def castLinearMatching {L M : ℕ} (h : L = M) (T : LinearMatching L) : LinearMatching M := h ▸ T

@[simp] theorem castLinearMatching_partner {L M : ℕ} (h : L = M)
    (T : LinearMatching L) (a : Fin L) :
    (castLinearMatching h T).partner (Fin.cast h a) = Fin.cast h (T.partner a) := by
  cases h
  rfl

def castPartialContour {K L M : ℕ} [NeZero K] {phase : ZMod (2 * K)}
    (h : L = M) (T : PartialGinibreContour K phase L) : PartialGinibreContour K phase M := h ▸ T

@[simp] theorem castPartialContour_partner {K L M : ℕ} [NeZero K]
    {phase : ZMod (2 * K)} (h : L = M) (T : PartialGinibreContour K phase L)
    (a : Fin L) :
    (castPartialContour h T).1.partner (Fin.cast h a) = Fin.cast h (T.1.partner a) := by
  cases h
  rfl

def partialChildLengths (K r : ℕ) (d : Fin (r + 1) → ℕ) : Fin (r + 1) → ℕ :=
  fun j => 2 * K * d j

theorem partialChildLengths_total (K r : ℕ) (d : Fin (r + 1) → ℕ) :
    2 * r + ∑ j, partialChildLengths K r d j = 2 * r + 2 * K * ∑ j, d j := by
  simp only [partialChildLengths, ← Finset.mul_sum]

@[simp] theorem partialSpinePrefix_cast (K r : ℕ) (d : Fin (r + 1) → ℕ)
    (j : Fin (r + 1)) : (spinePrefix (partialChildLengths K r d) j : ZMod (2 * K)) = 0 := by
  simp [spinePrefix, partialChildLengths, Nat.cast_sum, Nat.cast_mul]

@[simp] theorem partialSpineStart_cast (K r : ℕ) (d : Fin (r + 1) → ℕ)
    (j : Fin (r + 1)) :
    (spineChildStart (partialChildLengths K r d) j : ZMod (2 * K)) =
      ((r + j.val : ℕ) : ZMod (2 * K)) := by
  simp only [spineChildStart, Nat.cast_add, partialSpinePrefix_cast, add_zero]

@[simp] theorem partialSpineEnd_cast (K r : ℕ) (d : Fin (r + 1) → ℕ)
    (j : Fin (r + 1)) :
    (spineChildEnd (partialChildLengths K r d) j : ZMod (2 * K)) =
      ((r + j.val : ℕ) : ZMod (2 * K)) := by
  simp [spineChildEnd, Nat.cast_add, partialChildLengths, Nat.cast_mul]

noncomputable def partialSpineSlotEquiv (K r : ℕ) (d : Fin (r + 1) → ℕ) :
    SpineSlot r (partialChildLengths K r d) ≃ Fin (2 * r + 2 * K * ∑ j, d j) :=
  (spineSlotEquiv (partialChildLengths K r d)).trans (finCongr (partialChildLengths_total K r d))

@[simp] theorem partialSpineSlotEquiv_val (K r : ℕ) (d : Fin (r + 1) → ℕ)
    (s : SpineSlot r (partialChildLengths K r d)) :
    (partialSpineSlotEquiv K r d s).val = spineSlotPosition (partialChildLengths K r d) s := by
  simp only [partialSpineSlotEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast, spineSlotEquiv_val]

def partialSpineChildren (K r : ℕ) [NeZero K] (beta : ZMod (2 * K))
    (d : Fin (r + 1) → ℕ)
    (T : ∀ j, GinibreContour K (beta + (j.val : ZMod (2 * K))) (d j)) :
    ∀ j, LinearMatching (partialChildLengths K r d j) :=
  fun j => ginibreChildLinear K (beta + (j.val : ZMod (2 * K))) (d j) (T j)

noncomputable def gluePartialLinear (K r : ℕ) [NeZero K] (beta : ZMod (2 * K))
    (d : Fin (r + 1) → ℕ)
    (T : ∀ j, GinibreContour K (beta + (j.val : ZMod (2 * K))) (d j)) :
    LinearMatching (2 * r + 2 * K * ∑ j, d j) :=
  castLinearMatching (partialChildLengths_total K r d)
    (glueSpineLinear (partialChildLengths K r d) (partialSpineChildren K r beta d T))

@[simp] theorem gluePartialLinear_partner_slot (K r : ℕ) [NeZero K]
    (beta : ZMod (2 * K)) (d : Fin (r + 1) → ℕ)
    (T : ∀ j, GinibreContour K (beta + (j.val : ZMod (2 * K))) (d j))
    (s : SpineSlot r (partialChildLengths K r d)) :
    (gluePartialLinear K r beta d T).partner (partialSpineSlotEquiv K r d s) =
      partialSpineSlotEquiv K r d
        (spineSlotPartner _ (partialSpineChildren K r beta d T) s) := by
  unfold gluePartialLinear partialSpineSlotEquiv
  rw [Equiv.trans_apply, finCongr_apply, castLinearMatching_partner, glueSpineLinear_partner_slot]
  rfl

theorem gluePartialLinear_compatible {K r : ℕ} [NeZero K]
    {phase beta : ZMod (2 * K)} (W : PartialSpineWord K r phase beta)
    (d : Fin (r + 1) → ℕ)
    (T : ∀ j, GinibreContour K (beta + (j.val : ZMod (2 * K))) (d j)) :
    PartialCompatible K phase (gluePartialLinear K r beta d T) := by
  intro a
  obtain ⟨s, rfl⟩ := (partialSpineSlotEquiv K r d).surjective a
  rw [gluePartialLinear_partner_slot]
  simp only [partialSpineSlotEquiv_val]
  rcases s with a | (a | ⟨j, x⟩)
  · simpa only [spineSlotPosition, spineSlotPartner, partialSpineEnd_cast,
      Fin.val_castSucc, Nat.cast_add, ← add_assoc, W.phase_add] using W.opposite a
  · have h := congrArg reverseLetter (W.opposite a)
    simpa only [reverseLetter_involutive, spineSlotPosition, spineSlotPartner,
      partialSpineEnd_cast, Fin.val_castSucc, Nat.cast_add, ← add_assoc, W.phase_add] using h.symm
  · simpa only [spineSlotPosition, spineSlotPartner, Nat.cast_add,
      partialSpineStart_cast, ← add_assoc, W.phase_add, partialSpineChildren] using
      ginibreChildLinear_compatible K (beta + (j.val : ZMod (2 * K))) (d j) (T j) x

noncomputable def gluePartialContour {K r : ℕ} [NeZero K]
    {phase beta : ZMod (2 * K)} (W : PartialSpineWord K r phase beta)
    (d : Fin (r + 1) → ℕ)
    (T : ∀ j, GinibreContour K (beta + (j.val : ZMod (2 * K))) (d j)) :
    PartialGinibreContour K phase (2 * r + 2 * K * ∑ j, d j) :=
  ⟨gluePartialLinear K r beta d T, gluePartialLinear_compatible W d T⟩

noncomputable def partialSpineGlue {K r m : ℕ} [NeZero K]
    {phase beta : ZMod (2 * K)} (W : PartialSpineWord K r phase beta)
    (F : RawPartialContourForest K r beta m) :
    PartialGinibreContour K phase (2 * r + 2 * K * m) :=
  castPartialContour (congrArg (fun q => 2 * r + 2 * K * q) F.1.property)
    (gluePartialContour W F.1.val F.2)

variable {K r m : ℕ} [NeZero K] {phase beta : ZMod (2 * K)}

omit [NeZero K] in
@[simp] theorem partialSpineSlotEquiv_opening (d : Fin (r + 1) → ℕ) (a : Fin r) :
    partialSpineSlotEquiv K r d (.inl a) = partialOpening K r (∑ j, d j) a := by
  apply Fin.ext
  exact partialSpineSlotEquiv_val K r d (.inl a)

theorem gluePartialContour_reversedMate (W : PartialSpineWord K r phase beta)
    (d : Fin (r + 1) → ℕ)
    (T : ∀ j, GinibreContour K (beta + (j.val : ZMod (2 * K))) (d j)) (a : Fin r) :
    partialReversedMate (gluePartialContour W d T) a =
      spineChildEnd (partialChildLengths K r d) a.castSucc := by
  unfold partialReversedMate partialSpineMate
  change ((gluePartialLinear K r beta d T).partner
    (partialOpening K r (∑ j, d j) (Fin.rev a))).val = _
  rw [← partialSpineSlotEquiv_opening, gluePartialLinear_partner_slot,
    partialSpineSlotEquiv_val]
  simp only [spineSlotPartner, spineSlotPosition, Fin.rev_rev]

@[simp] theorem gluePartialContour_gapStart (W : PartialSpineWord K r phase beta)
    (d : Fin (r + 1) → ℕ)
    (T : ∀ j, GinibreContour K (beta + (j.val : ZMod (2 * K))) (d j)) (j : Fin (r + 1)) :
    partialGapStart (gluePartialContour W d T) j =
      spineChildStart (partialChildLengths K r d) j := by
  refine Fin.cases ?_ (fun a => ?_) j
  · simp only [partialGapStart, Fin.cons_zero, spineChildStart_zero]
  · simp only [partialGapStart, Fin.cons_succ, gluePartialContour_reversedMate, spineChildStart_succ]

@[simp] theorem gluePartialContour_gapEnd (W : PartialSpineWord K r phase beta)
    (d : Fin (r + 1) → ℕ)
    (T : ∀ j, GinibreContour K (beta + (j.val : ZMod (2 * K))) (d j)) (j : Fin (r + 1)) :
    partialGapEnd (gluePartialContour W d T) j =
      spineChildEnd (partialChildLengths K r d) j := by
  refine Fin.lastCases ?_ (fun a => ?_) j
  · simp only [partialGapEnd, Fin.snoc_last, spineChildEnd_last]
    exact (partialChildLengths_total K r d).symm
  · simp only [partialGapEnd, Fin.snoc_castSucc, gluePartialContour_reversedMate]

@[simp] theorem gluePartialContour_gapLength (W : PartialSpineWord K r phase beta)
    (d : Fin (r + 1) → ℕ)
    (T : ∀ j, GinibreContour K (beta + (j.val : ZMod (2 * K))) (d j)) (j : Fin (r + 1)) :
    partialGapLength (gluePartialContour W d T) j = partialChildLengths K r d j := by
  simp only [partialGapLength, gluePartialContour_gapStart, gluePartialContour_gapEnd,
    spineChildEnd, Nat.add_sub_cancel_left]

@[simp] theorem gluePartialContour_gapPeriods (W : PartialSpineWord K r phase beta)
    (d : Fin (r + 1) → ℕ)
    (T : ∀ j, GinibreContour K (beta + (j.val : ZMod (2 * K))) (d j)) (j : Fin (r + 1)) :
    partialGapPeriods (gluePartialContour W d T) j = d j := by
  rw [partialGapPeriods, gluePartialContour_gapLength]
  exact Nat.mul_div_cancel_left (d j) (NeZero.pos (2 * K))

theorem cutPartialChild_heq_positive (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) (j : Fin (r + 1))
    (q : ℕ) (hq : partialGapPeriods T j = q + 1) :
    HEq (cutPartialChild W T j) (cutPartialChildPositive W T j q hq) :=
  partialChildBySize_heq_positive K _ _ _ q hq

theorem positive_cutPartialChild (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) (j : Fin (r + 1))
    (q : ℕ) (hq : partialGapPeriods T j = q + 1) :
    ginibreContourPositive (cutPartialChild W T j) q hq = cutPartialChildPositive W T j q hq := by
  exact eq_of_heq ((ginibreContourPositive_heq _ q hq).trans
    (cutPartialChild_heq_positive W T j q hq))

theorem partialCutLinear_partner_parent (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) (j : Fin (r + 1))
    (x : Fin (2 * K * partialGapPeriods T j)) :
    (T.1.partner (finIntervalEmbedding (partialGapStart T j)
      (by rw [period_mul_partialGapPeriods W T, partialGapStart_add_length W T];
          exact partialGapEnd_le_length T j) x)).val =
      partialGapStart T j +
        ((ginibreChildLinear K (beta + (j.val : ZMod (2 * K)))
          (partialGapPeriods T j) (cutPartialChild W T j)).partner x).val := by
  by_cases hz : partialGapPeriods T j = 0
  · have hx := x.isLt
    have hzero : 2 * K * partialGapPeriods T j = 0 := by
      rw [hz, Nat.mul_zero]
    omega
  · obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hz
    let a : Fin (2 * K * (q + 1)) := ⟨x.val, by simpa only [hq] using x.isLt⟩
    have hi := congrArg Fin.val (cutPartialChildPositive_partner_image W T j q hq a)
    have hl := ginibreChildLinear_partner_positive_val K (beta + (j.val : ZMod (2 * K)))
      (partialGapPeriods T j) (cutPartialChild W T j) q hq x
    rw [positive_cutPartialChild W T j q hq] at hl
    rw [hl]
    change _ = partialGapStart T j +
      ((cutPartialChildPositive W T j q hq).1.partner
        (x.val : ZMod (2 * K * (q + 1)))).val
    have he : finIntervalEmbedding (partialGapStart T j)
        (cutPartialChild_bound W T j q hq) a =
      finIntervalEmbedding (partialGapStart T j)
        (by rw [period_mul_partialGapPeriods W T, partialGapStart_add_length W T]
            exact partialGapEnd_le_length T j) x := by
      apply Fin.ext
      rfl
    rw [he] at hi
    change partialGapStart T j +
      ((cutPartialChildPositive W T j q hq).1.partner
        (x.val : ZMod (2 * K * (q + 1)))).val = _ at hi
    exact hi.symm

theorem partialGapStart_eq_spineChildStart (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) (j : Fin (r + 1)) :
    partialGapStart T j = spineChildStart (partialGapLength T) j := by
  refine Fin.induction ?_ (fun a ih => ?_) j
  · simp only [partialGapStart, Fin.cons_zero, spineChildStart_zero]
  · have hs : partialGapStart T a.succ = partialGapEnd T a.castSucc + 1 := by
      simp only [partialGapStart, partialGapEnd, Fin.cons_succ, Fin.snoc_castSucc]
    rw [hs, spineChildStart_succ, ← partialGapStart_add_length W T a.castSucc, ih]
    rfl

theorem partialGapEnd_eq_spineChildEnd (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) (j : Fin (r + 1)) :
    partialGapEnd T j = spineChildEnd (partialGapLength T) j := by
  rw [← partialGapStart_add_length W T j, partialGapStart_eq_spineChildStart W T]
  rfl

theorem partialGapLength_eq_childLengths (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) :
    partialGapLength T = partialChildLengths K r (partialGapPeriods T) := by
  funext j
  exact (period_mul_partialGapPeriods W T j).symm

theorem partialCut_partner_slot (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m))
    (s : SpineSlot r (partialChildLengths K r (partialGapPeriods T))) :
    (T.1.partner (Fin.cast (congrArg (fun q => 2 * r + 2 * K * q)
      (sum_partialGapPeriods W T)) (partialSpineSlotEquiv K r (partialGapPeriods T) s))).val =
      spineSlotPosition (partialChildLengths K r (partialGapPeriods T))
        (spineSlotPartner _ (partialSpineChildren K r beta (partialGapPeriods T)
          (cutPartialChild W T)) s) := by
  let hsize := congrArg (fun q => 2 * r + 2 * K * q) (sum_partialGapPeriods W T)
  have hend (a : Fin r) :
      spineChildEnd (partialChildLengths K r (partialGapPeriods T)) (Fin.rev a).castSucc =
        partialSpineMate T a := by
    rw [← partialGapLength_eq_childLengths W T, ← partialGapEnd_eq_spineChildEnd W T]
    simp only [partialGapEnd, Fin.snoc_castSucc, partialReversedMate, Fin.rev_rev]
  rcases s with a | (a | ⟨j, x⟩)
  · have he : Fin.cast hsize (partialSpineSlotEquiv K r (partialGapPeriods T) (.inl a)) =
        partialOpening K r m a := by apply Fin.ext; simp only [Fin.val_cast,
          partialSpineSlotEquiv_val, spineSlotPosition, partialOpening_val]
    rw [he]
    exact (hend a).symm
  · have he : Fin.cast hsize (partialSpineSlotEquiv K r (partialGapPeriods T) (.inr (.inl a))) =
        T.1.partner (partialOpening K r m a) := by
      apply Fin.ext
      simp only [Fin.val_cast, partialSpineSlotEquiv_val, spineSlotPosition]
      exact hend a
    rw [he, T.1.involutive (partialOpening K r m a)]
    rfl
  · have hs : spineChildStart (partialChildLengths K r (partialGapPeriods T)) j =
        partialGapStart T j := by
      rw [← partialGapLength_eq_childLengths W T]
      exact (partialGapStart_eq_spineChildStart W T j).symm
    have he : Fin.cast hsize (partialSpineSlotEquiv K r (partialGapPeriods T) (.inr (.inr ⟨j, x⟩))) =
        finIntervalEmbedding (L := 2 * r + 2 * K * m)
          (M := partialChildLengths K r (partialGapPeriods T) j) (partialGapStart T j)
          (by change partialGapStart T j + 2 * K * partialGapPeriods T j ≤ 2 * r + 2 * K * m
              rw [period_mul_partialGapPeriods W T, partialGapStart_add_length W T]
              exact partialGapEnd_le_length T j) x := by
      apply Fin.ext
      simp only [Fin.val_cast, partialSpineSlotEquiv_val, spineSlotPosition,
        finIntervalEmbedding_val, hs]
    rw [he]
    change _ = spineChildStart _ j + _
    rw [hs]
    exact partialCutLinear_partner_parent W T j x

theorem partialSpineGlue_partialSpineCut (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) :
    partialSpineGlue W (partialSpineCut W T) = T := by
  apply Subtype.ext
  apply LinearMatching.ext
  funext a
  apply Fin.ext
  let d := partialGapPeriods T
  let U := cutPartialChild W T
  let h := congrArg (fun q => 2 * r + 2 * K * q) (sum_partialGapPeriods W T)
  obtain ⟨x, rfl⟩ := (finCongr h).surjective a
  obtain ⟨s, rfl⟩ := (partialSpineSlotEquiv K r d).surjective x
  simp only [finCongr_apply]
  change ((castPartialContour h (gluePartialContour W d U)).1.partner
    (Fin.cast h (partialSpineSlotEquiv K r d s))).val = _
  rw [castPartialContour_partner, Fin.val_cast]
  change ((gluePartialLinear K r beta d U).partner (partialSpineSlotEquiv K r d s)).val = _
  rw [gluePartialLinear_partner_slot,
    partialSpineSlotEquiv_val]
  exact (partialCut_partner_slot W T s).symm

theorem gluePartialContour_cutChildPositive (W : PartialSpineWord K r phase beta)
    (d : Fin (r + 1) → ℕ)
    (T : ∀ j, GinibreContour K (beta + (j.val : ZMod (2 * K))) (d j))
    (j : Fin (r + 1)) (q : ℕ) (hd : d j = q + 1) :
    cutPartialChildPositive W (gluePartialContour W d T) j q
      ((gluePartialContour_gapPeriods W d T j).trans hd) =
      ginibreContourPositive (T j) q hd := by
  apply Subtype.ext
  apply Contour.ext
  funext a
  obtain ⟨x, rfl⟩ := (contourFinEquiv (2 * K * (q + 1))).surjective a
  apply ZMod.val_injective _
  let hp := (gluePartialContour_gapPeriods W d T j).trans hd
  change ((cutPartialChildPositive W (gluePartialContour W d T) j q hp).1.partner
      (contourFinEquiv (2 * K * (q + 1)) x)).val =
    ((ginibreContourPositive (T j) q hd).1.partner
      (contourFinEquiv (2 * K * (q + 1)) x)).val
  have hi := congrArg Fin.val (cutPartialChildPositive_partner_image W
    (gluePartialContour W d T) j q hp x)
  let y : Fin (partialChildLengths K r d j) := ⟨x.val, by
    dsimp [partialChildLengths]
    rw [hd]
    exact x.isLt⟩
  have he : finIntervalEmbedding (partialGapStart (gluePartialContour W d T) j)
      (cutPartialChild_bound W (gluePartialContour W d T) j q hp) x =
        partialSpineSlotEquiv K r d (.inr (.inr ⟨j, y⟩)) := by
    apply Fin.ext
    simp only [finIntervalEmbedding_val, partialSpineSlotEquiv_val, spineSlotPosition,
      gluePartialContour_gapStart, y]
  rw [he] at hi
  change partialGapStart (gluePartialContour W d T) j +
      ((cutPartialChildPositive W (gluePartialContour W d T) j q hp).1.toLinear.partner x).val =
    ((gluePartialLinear K r beta d T).partner
      (partialSpineSlotEquiv K r d (.inr (.inr ⟨j, y⟩)))).val at hi
  rw [gluePartialLinear_partner_slot, partialSpineSlotEquiv_val,
    gluePartialContour_gapStart] at hi
  have hl : ((partialSpineChildren K r beta d T j).partner y).val =
      ((ginibreContourPositive (T j) q hd).1.partner
        (contourFinEquiv (2 * K * (q + 1)) x)).val := by
    change ((partialSpineChildren K r beta d T j).partner y).val =
      ((ginibreContourPositive (T j) q hd).1.partner
        (x.val : ZMod (2 * K * (q + 1)))).val
    simpa only [partialSpineChildren, y] using
      ginibreChildLinear_partner_positive_val K (beta + (j.val : ZMod (2 * K)))
        (d j) (T j) q hd y
  change spineChildStart (partialChildLengths K r d) j +
      ((cutPartialChildPositive W (gluePartialContour W d T) j q hp).1.partner
        (contourFinEquiv (2 * K * (q + 1)) x)).val =
    spineChildStart (partialChildLengths K r d) j +
      ((partialSpineChildren K r beta d T j).partner y).val at hi
  omega

theorem gluePartialContour_cutChild_heq (W : PartialSpineWord K r phase beta)
    (d : Fin (r + 1) → ℕ)
    (T : ∀ j, GinibreContour K (beta + (j.val : ZMod (2 * K))) (d j)) (j : Fin (r + 1)) :
    HEq (cutPartialChild W (gluePartialContour W d T) j) (T j) := by
  by_cases hz : d j = 0
  · exact ginibreContour_heq_zero _ _ ((gluePartialContour_gapPeriods W d T j).trans hz) hz
  · obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hz
    exact (cutPartialChild_heq_positive W (gluePartialContour W d T) j q
      ((gluePartialContour_gapPeriods W d T j).trans hq)).trans
      ((heq_of_eq (gluePartialContour_cutChildPositive W d T j q hq)).trans
        (ginibreContourPositive_heq (T j) q hq))

theorem partialSpineCut_partialSpineGlue (W : PartialSpineWord K r phase beta)
    (F : RawPartialContourForest K r beta m) : partialSpineCut W (partialSpineGlue W F) = F := by
  rcases F with ⟨⟨d, hd⟩, T⟩
  subst m
  change partialSpineCut W (gluePartialContour W d T) = ⟨⟨d, rfl⟩, T⟩
  apply Sigma.ext
  · apply Subtype.ext
    funext j
    exact gluePartialContour_gapPeriods W d T j
  · apply Function.hfunext rfl
    intro j j' hj
    have h : j = j' := eq_of_heq hj
    subst j'
    exact gluePartialContour_cutChild_heq W d T j

noncomputable def partialSpineEquiv (W : PartialSpineWord K r phase beta) :
    PartialGinibreContour K phase (2 * r + 2 * K * m) ≃ RawPartialContourForest K r beta m where
  toFun := partialSpineCut W
  invFun := partialSpineGlue W
  left_inv := partialSpineGlue_partialSpineCut W
  right_inv := partialSpineCut_partialSpineGlue W

noncomputable def lowerPartialContourEquiv (K i m : ℕ) [NeZero K] (hi : i < K) :
    LowerPartialContour K i m ≃ RawPartialContourForest K i 0 m :=
  partialSpineEquiv (lowerPartialSpineWord K i hi.le)

noncomputable def upperPartialContourEquiv (K i m : ℕ) [NeZero K]
    (_hi0 : 0 < i) (hiK : i ≤ K) :
    UpperPartialContour K i m ≃ RawPartialContourForest K (K - i) (K : ZMod (2 * K)) m :=
  partialSpineEquiv (upperPartialSpineWord K i hiK)

end GinibreProducts.Series.TreeContour
