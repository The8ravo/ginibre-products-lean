import GinibreProducts.Series.PartialContourGluing
import GinibreProducts.Series.ContourMarks

/-!
# Literal marked occurrences in partial contours

Every nonterminal mark is a side-start occurrence.  An upper depth-zero
piece has one additional retained terminal core corner.  The first upper
closing occurrence, when present, follows the entire first child interval.
-/

set_option autoImplicit false
open scoped BigOperators

noncomputable section

namespace GinibreProducts.Series.TreeContour

abbrev PartialColorKMark (K : ℕ) [NeZero K] (phase : ZMod (2 * K)) (L : ℕ) :=
  {a : Fin L // phase + (a.val : ZMod (2 * K)) = (K : ZMod (2 * K))}

abbrev FullColorKMark (K : ℕ) [NeZero K] (phase : ZMod (2 * K)) (d : ℕ) :=
  PartialColorKMark K phase (2 * K * d)

def fullColorKMarkEquivPeakCorner (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (d : ℕ) : FullColorKMark K phase d ≃ PeakCorner K phase d := by
  cases d with
  | zero =>
    exact {
      toFun := fun a => Fin.elim0 a.val
      invFun := PEmpty.elim
      left_inv := fun a => Fin.elim0 a.val
      right_inv := fun a => PEmpty.elim a }
  | succ d =>
    refine Equiv.subtypeEquiv (contourFinEquiv (2 * K * (d + 1))) (fun a => ?_)
    simp only [periodMap_apply_val, contourFinEquiv_val]

theorem card_fullColorKMark (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (d : ℕ) : Fintype.card (FullColorKMark K phase d) = d := by
  rw [Fintype.card_congr (fullColorKMarkEquivPeakCorner K phase d), card_peakCorner]

@[simp] theorem fullColorKMarkEquivPeakCorner_position (K q : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (a : FullColorKMark K phase (q + 1)) :
    ((fullColorKMarkEquivPeakCorner K phase (q + 1) a).val).val = a.val.val := by
  change (contourFinEquiv (2 * K * (q + 1)) a.val).val = a.val.val
  exact contourFinEquiv_val _ _

/-- The separately retained seam exists exactly at upper depth zero. -/
abbrev UpperTerminalCorner (K i : ℕ) : Type := {_u : PUnit.{1} // i = K}

abbrev UpperPartialCorner (K i m : ℕ) [NeZero K] :=
  PartialColorKMark K (i : ZMod (2 * K)) (2 * (K - i) + 2 * K * m) ⊕ UpperTerminalCorner K i

abbrev LowerMarkedPartialContour (K i m : ℕ) [NeZero K] :=
  LowerPartialContour K i m ×
    PartialColorKMark K ((2 * K - i : ℕ) : ZMod (2 * K)) (2 * i + 2 * K * m)

abbrev UpperMarkedPartialContour (K i m : ℕ) [NeZero K] :=
  UpperPartialContour K i m × UpperPartialCorner K i m

/-- Include the retained seam as the separate position `L`, after all `L`
side-start positions.  This is an occurrence coordinate, not a vertex name. -/
def upperPartialCornerPosition (K i m : ℕ) [NeZero K] :
    UpperPartialCorner K i m → Fin (2 * (K - i) + 2 * K * m + 1)
  | .inl a => a.val.castSucc
  | .inr _ => Fin.last (2 * (K - i) + 2 * K * m)

theorem upperPartialCornerPosition_injective (K i m : ℕ) [NeZero K] :
    Function.Injective (upperPartialCornerPosition K i m) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b
  · apply congrArg Sum.inl
    apply Subtype.ext
    exact Fin.castSucc_injective _ h
  · have ha := a.val.isLt
    have hv := congrArg Fin.val h
    change a.val.val = 2 * (K - i) + 2 * K * m at hv
    omega
  · have hb := b.val.isLt
    have hv := congrArg Fin.val h
    change 2 * (K - i) + 2 * K * m = b.val.val at hv
    omega
  · exact congrArg Sum.inr (Subsingleton.elim a b)

abbrev PartialForestChildMarks {K r m : ℕ} [NeZero K]
    {beta : ZMod (2 * K)} (F : RawPartialContourForest K r beta m) :=
  Sigma fun j : Fin (r + 1) => FullColorKMark K (beta + (j.val : ZMod (2 * K))) (F.1.val j)

abbrev PointedRawPartialContourForest (K r : ℕ) [NeZero K]
    (beta : ZMod (2 * K)) (m : ℕ) :=
  Sigma fun F : RawPartialContourForest K r beta m => PartialForestChildMarks F

abbrev UpperPointedRawPartialContourForest (K r : ℕ) [NeZero K]
    (beta : ZMod (2 * K)) (m : ℕ) :=
  Sigma fun F : RawPartialContourForest K r beta m => PUnit.{1} ⊕ PartialForestChildMarks F

abbrev SpineOpeningMarks (K r : ℕ) [NeZero K] (phase : ZMod (2 * K)) :=
  {a : Fin r // phase + (a.val : ZMod (2 * K)) = (K : ZMod (2 * K))}

abbrev SpineClosingMarks (K r : ℕ) [NeZero K] (beta : ZMod (2 * K)) :=
  {a : Fin r // beta + ((Fin.rev a).val : ZMod (2 * K)) = (K : ZMod (2 * K))}

abbrev ColoredPartialSpineSlots (K r : ℕ) [NeZero K]
    (phase beta : ZMod (2 * K)) (d : Fin (r + 1) → ℕ) :=
  SpineOpeningMarks K r phase ⊕
    (SpineClosingMarks K r beta ⊕
      Sigma fun j : Fin (r + 1) => FullColorKMark K (beta + (j.val : ZMod (2 * K))) (d j))

def coloredPartialSpineSlot {K r : ℕ} [NeZero K]
    {phase beta : ZMod (2 * K)} {d : Fin (r + 1) → ℕ} :
    ColoredPartialSpineSlots K r phase beta d → SpineSlot r (partialChildLengths K r d)
  | .inl a => .inl a.val
  | .inr (.inl a) => .inr (.inl a.val)
  | .inr (.inr ⟨j, x⟩) => .inr (.inr ⟨j, x.val⟩)

def coloredPartialSpineSlotEquiv {K r : ℕ} [NeZero K]
    {phase beta : ZMod (2 * K)} (W : PartialSpineWord K r phase beta)
    (d : Fin (r + 1) → ℕ) :
    {s : SpineSlot r (partialChildLengths K r d) //
      phase + (spineSlotPosition (partialChildLengths K r d) s : ZMod (2 * K)) =
        (K : ZMod (2 * K))} ≃ ColoredPartialSpineSlots K r phase beta d where
  toFun s := match s with
    | ⟨.inl a, h⟩ => .inl ⟨a, h⟩
    | ⟨.inr (.inl a), h⟩ => .inr (.inl ⟨a, by
        simpa only [spineSlotPosition, partialSpineEnd_cast, Fin.val_castSucc,
          Nat.cast_add, ← add_assoc, W.phase_add] using h⟩)
    | ⟨.inr (.inr ⟨j, x⟩), h⟩ => .inr (.inr ⟨j, ⟨x, by
        simpa only [spineSlotPosition, Nat.cast_add, partialSpineStart_cast,
          ← add_assoc, W.phase_add] using h⟩⟩)
  invFun s := match s with
    | .inl ⟨a, h⟩ => ⟨.inl a, h⟩
    | .inr (.inl ⟨a, h⟩) => ⟨.inr (.inl a), by
        simpa only [spineSlotPosition, partialSpineEnd_cast, Fin.val_castSucc,
          Nat.cast_add, ← add_assoc, W.phase_add] using h⟩
    | .inr (.inr ⟨j, x, h⟩) => ⟨.inr (.inr ⟨j, x⟩), by
        simpa only [spineSlotPosition, Nat.cast_add, partialSpineStart_cast,
          ← add_assoc, W.phase_add] using h⟩
  left_inv s := by rcases s with ⟨a | (a | ⟨j, x⟩), h⟩ <;> rfl
  right_inv s := by rcases s with a | (a | ⟨j, x⟩) <;> rfl

@[simp] theorem coloredPartialSpineSlotEquiv_symm_slot {K r : ℕ} [NeZero K]
    {phase beta : ZMod (2 * K)} (W : PartialSpineWord K r phase beta)
    (d : Fin (r + 1) → ℕ) (s : ColoredPartialSpineSlots K r phase beta d) :
    ((coloredPartialSpineSlotEquiv W d).symm s).val = coloredPartialSpineSlot s := by
  rcases s with a | (a | ⟨j, x⟩) <;> rfl

def cutPartialColorMarkEquiv {K r m : ℕ} [NeZero K]
    {phase beta : ZMod (2 * K)} (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) :
    PartialColorKMark K phase (2 * r + 2 * K * m) ≃
      ColoredPartialSpineSlots K r phase beta (partialGapPeriods T) := by
  let e := (partialSpineSlotEquiv K r (partialGapPeriods T)).trans
    (finCongr (congrArg (fun q => 2 * r + 2 * K * q) (sum_partialGapPeriods W T)))
  have he (s : SpineSlot r (partialChildLengths K r (partialGapPeriods T))) :
      (e s).val = spineSlotPosition (partialChildLengths K r (partialGapPeriods T)) s := by
    simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, partialSpineSlotEquiv_val]
  exact (Equiv.subtypeEquiv e (fun s => by rw [he])).symm.trans
    (coloredPartialSpineSlotEquiv W (partialGapPeriods T))

theorem cutPartialColorMarkEquiv_symm_position {K r m : ℕ} [NeZero K]
    {phase beta : ZMod (2 * K)} (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m))
    (s : ColoredPartialSpineSlots K r phase beta (partialGapPeriods T)) :
    ((cutPartialColorMarkEquiv W T).symm s).val.val =
      spineSlotPosition (partialChildLengths K r (partialGapPeriods T))
        (coloredPartialSpineSlot s) := by
  change (Fin.cast (congrArg (fun q => 2 * r + 2 * K * q) (sum_partialGapPeriods W T))
    (partialSpineSlotEquiv K r (partialGapPeriods T)
      ((coloredPartialSpineSlotEquiv W (partialGapPeriods T)).symm s).val)).val = _
  rw [Fin.val_cast, partialSpineSlotEquiv_val, coloredPartialSpineSlotEquiv_symm_slot]

theorem cutPartialColorMarkEquiv_symm_child_position {K r m : ℕ} [NeZero K]
    {phase beta : ZMod (2 * K)} (W : PartialSpineWord K r phase beta)
    (T : PartialGinibreContour K phase (2 * r + 2 * K * m)) (j : Fin (r + 1))
    (a : FullColorKMark K (beta + (j.val : ZMod (2 * K))) (partialGapPeriods T j)) :
    ((cutPartialColorMarkEquiv W T).symm (.inr (.inr ⟨j, a⟩))).val.val =
      partialGapStart T j + a.val.val := by
  rw [cutPartialColorMarkEquiv_symm_position]
  change spineChildStart (partialChildLengths K r (partialGapPeriods T)) j + a.val.val = _
  rw [← partialGapLength_eq_childLengths W T, ← partialGapStart_eq_spineChildStart W T]

theorem lowerOpeningMarks_empty (K i : ℕ) [NeZero K] (hi : i < K)
    (a : SpineOpeningMarks K i ((2 * K - i : ℕ) : ZMod (2 * K))) : False := by
  have ha := a.val.isLt
  have hp := congrArg ZMod.val a.property
  rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega : 2 * K - i + a.val.val < 2 * K),
    ZMod.val_natCast_of_lt (by have := NeZero.pos K; omega : K < 2 * K)] at hp
  omega

theorem lowerClosingMarks_empty (K i : ℕ) [NeZero K] (hi : i < K)
    (a : SpineClosingMarks K i 0) : False := by
  have ha := (Fin.rev a.val).isLt
  have hp := congrArg ZMod.val a.property
  rw [zero_add, ZMod.val_natCast_of_lt (by omega : (Fin.rev a.val).val < 2 * K),
    ZMod.val_natCast_of_lt (by have := NeZero.pos K; omega : K < 2 * K)] at hp
  omega

def lowerColoredSlotsEquiv (K i : ℕ) [NeZero K] (hi : i < K)
    (d : Fin (i + 1) → ℕ) :
    ColoredPartialSpineSlots K i ((2 * K - i : ℕ) : ZMod (2 * K)) 0 d ≃
      Sigma fun j : Fin (i + 1) => FullColorKMark K (0 + (j.val : ZMod (2 * K))) (d j) where
  toFun s := match s with
    | .inl a => False.elim (lowerOpeningMarks_empty K i hi a)
    | .inr (.inl a) => False.elim (lowerClosingMarks_empty K i hi a)
    | .inr (.inr a) => a
  invFun a := .inr (.inr a)
  left_inv s := by
    rcases s with a | (a | a)
    · exact False.elim (lowerOpeningMarks_empty K i hi a)
    · exact False.elim (lowerClosingMarks_empty K i hi a)
    · rfl
  right_inv a := rfl

theorem upperOpeningMarks_empty (K i : ℕ) [NeZero K] (hiK : i ≤ K)
    (a : SpineOpeningMarks K (K - i) (i : ZMod (2 * K))) : False := by
  have ha := a.val.isLt
  have hp := congrArg ZMod.val a.property
  rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega : i + a.val.val < 2 * K),
    ZMod.val_natCast_of_lt (by have := NeZero.pos K; omega : K < 2 * K)] at hp
  omega

theorem upperClosingMark_rev_zero (K i : ℕ) [NeZero K] (hi0 : 0 < i) (hiK : i ≤ K)
    (a : SpineClosingMarks K (K - i) (K : ZMod (2 * K))) : (Fin.rev a.val).val = 0 := by
  have ha := (Fin.rev a.val).isLt
  have hp := congrArg ZMod.val a.property
  rw [← Nat.cast_add,
    ZMod.val_natCast_of_lt (by omega : K + (Fin.rev a.val).val < 2 * K),
    ZMod.val_natCast_of_lt (by have := NeZero.pos K; omega : K < 2 * K)] at hp
  omega

/-- The fixed upper mark is the first closing side for positive depth and
the retained terminal seam at depth zero. -/
def upperFixedColoredSlot (K i : ℕ) [NeZero K] (hiK : i ≤ K)
    (d : Fin (K - i + 1) → ℕ) :
    ColoredPartialSpineSlots K (K - i) (i : ZMod (2 * K)) (K : ZMod (2 * K)) d ⊕
      UpperTerminalCorner K i := by
  by_cases hr : K - i = 0
  · exact .inr ⟨PUnit.unit.{1}, by omega⟩
  · letI : NeZero (K - i) := ⟨hr⟩
    exact .inl (.inr (.inl ⟨Fin.rev 0, by simp only [Fin.rev_rev, Fin.val_zero,
      Nat.cast_zero, add_zero]⟩))

def upperColoredSlotsEquiv (K i : ℕ) [NeZero K] (hi0 : 0 < i) (hiK : i ≤ K)
    (d : Fin (K - i + 1) → ℕ) :
    (ColoredPartialSpineSlots K (K - i) (i : ZMod (2 * K)) (K : ZMod (2 * K)) d ⊕
      UpperTerminalCorner K i) ≃
      (PUnit.{1} ⊕ Sigma fun j : Fin (K - i + 1) =>
        FullColorKMark K ((K : ZMod (2 * K)) + (j.val : ZMod (2 * K))) (d j)) where
  toFun s := match s with
    | .inl (.inl a) => False.elim (upperOpeningMarks_empty K i hiK a)
    | .inl (.inr (.inl _)) => .inl PUnit.unit.{1}
    | .inl (.inr (.inr a)) => .inr a
    | .inr _ => .inl PUnit.unit.{1}
  invFun s := match s with
    | .inl _ => upperFixedColoredSlot K i hiK d
    | .inr a => .inl (.inr (.inr a))
  left_inv s := by
    rcases s with (a | (a | a)) | a
    · exact False.elim (upperOpeningMarks_empty K i hiK a)
    · have hr : K - i ≠ 0 := by have := a.val.isLt; omega
      letI : NeZero (K - i) := ⟨hr⟩
      have ha : a.val = Fin.rev 0 := by
        apply Fin.rev_injective
        rw [Fin.rev_rev]
        exact Fin.ext (upperClosingMark_rev_zero K i hi0 hiK a)
      simp only [upperFixedColoredSlot, dif_neg hr]
      apply congrArg Sum.inl
      apply congrArg Sum.inr
      apply congrArg Sum.inl
      exact Subtype.ext ha.symm
    · rfl
    · have hr : K - i = 0 := by rw [a.property]; omega
      simp only [upperFixedColoredSlot, dif_pos hr]
  right_inv s := by
    rcases s with a | a
    · cases a
      unfold upperFixedColoredSlot
      split_ifs <;> rfl
    · rfl

def lowerPartialMarkCutEquiv (K i m : ℕ) [NeZero K] (hi : i < K)
    (T : LowerPartialContour K i m) :
    PartialColorKMark K ((2 * K - i : ℕ) : ZMod (2 * K)) (2 * i + 2 * K * m) ≃
      PartialForestChildMarks (lowerPartialContourEquiv K i m hi T) :=
  (cutPartialColorMarkEquiv (lowerPartialSpineWord K i hi.le) T).trans
    (lowerColoredSlotsEquiv K i hi (partialGapPeriods T))

def upperPartialMarkCutEquiv (K i m : ℕ) [NeZero K] (hi0 : 0 < i) (hiK : i ≤ K)
    (T : UpperPartialContour K i m) : UpperPartialCorner K i m ≃
      (PUnit.{1} ⊕ PartialForestChildMarks (upperPartialContourEquiv K i m hi0 hiK T)) :=
  (Equiv.sumCongr (cutPartialColorMarkEquiv (upperPartialSpineWord K i hiK) T)
    (Equiv.refl (UpperTerminalCorner K i))).trans
      (upperColoredSlotsEquiv K i hi0 hiK (partialGapPeriods T))

def upperFixedPeak (K i m : ℕ) [NeZero K] (hi0 : 0 < i) (hiK : i ≤ K)
    (T : UpperPartialContour K i m) : UpperPartialCorner K i m :=
  (upperPartialMarkCutEquiv K i m hi0 hiK T).symm (.inl PUnit.unit.{1})

theorem upperFixedPeak_nonempty (K i m : ℕ) [NeZero K] (hi0 : 0 < i) (hi : i < K)
    (T : UpperPartialContour K i m) :
    upperFixedPeak K i m hi0 hi.le T =
      .inl ((cutPartialColorMarkEquiv (upperPartialSpineWord K i hi.le) T).symm
        (.inr (.inl ⟨Fin.rev (⟨0, by omega⟩ : Fin (K - i)), by
          simp only [Fin.rev_rev, Nat.cast_zero, add_zero]⟩))) := by
  have hr : K - i ≠ 0 := by omega
  change (Equiv.sumCongr (cutPartialColorMarkEquiv (upperPartialSpineWord K i hi.le) T)
    (Equiv.refl (UpperTerminalCorner K i))).symm
      (upperFixedColoredSlot K i hi.le (partialGapPeriods T)) = _
  simp only [upperFixedColoredSlot, dif_neg hr]
  rfl

/-- The fixed upper peak occurs after the complete first child interval. -/
theorem upperFixedPeak_position (K i m : ℕ) [NeZero K] (hi0 : 0 < i) (hi : i < K)
    (T : UpperPartialContour K i m) :
    (upperPartialCornerPosition K i m (upperFixedPeak K i m hi0 hi.le T)).val =
      partialGapEnd T 0 := by
  rw [upperFixedPeak_nonempty K i m hi0 hi T]
  simp only [upperPartialCornerPosition, Fin.val_castSucc]
  rw [cutPartialColorMarkEquiv_symm_position]
  change spineChildEnd (partialChildLengths K (K - i) (partialGapPeriods T))
    (Fin.rev (Fin.rev (⟨0, by omega⟩ : Fin (K - i)))).castSucc = _
  rw [Fin.rev_rev, ← partialGapLength_eq_childLengths (upperPartialSpineWord K i hi.le) T,
    ← partialGapEnd_eq_spineChildEnd (upperPartialSpineWord K i hi.le) T]
  rfl

/-- At depth zero the fixed peak is the retained terminal occurrence, even
when there are no side occurrences at all. -/
theorem upperFixedPeak_terminal (K m : ℕ) [NeZero K]
    (T : UpperPartialContour K K m) :
    upperFixedPeak K K m (NeZero.pos K) (le_refl K) T = .inr ⟨PUnit.unit.{1}, rfl⟩ := by
  change (Equiv.sumCongr (cutPartialColorMarkEquiv (upperPartialSpineWord K K (le_refl K)) T)
    (Equiv.refl (UpperTerminalCorner K K))).symm
      (upperFixedColoredSlot K K (le_refl K) (partialGapPeriods T)) = _
  simp only [upperFixedColoredSlot, dif_pos (Nat.sub_self K)]
  rfl

@[simp] theorem upperFixedPeak_terminal_position (K m : ℕ) [NeZero K]
    (T : UpperPartialContour K K m) :
    (upperPartialCornerPosition K K m
      (upperFixedPeak K K m (NeZero.pos K) (le_refl K) T)).val = 2 * K * m := by
  rw [upperFixedPeak_terminal]
  simp only [upperPartialCornerPosition, Fin.val_last, Nat.sub_self,
    Nat.mul_zero, Nat.zero_add]

def lowerMarkedPartialContourEquiv (K i m : ℕ) [NeZero K] (hi : i < K) :
    LowerMarkedPartialContour K i m ≃ PointedRawPartialContourForest K i 0 m :=
  (Equiv.sigmaEquivProd _ _).symm.trans
    (Equiv.sigmaCongr (lowerPartialContourEquiv K i m hi) (lowerPartialMarkCutEquiv K i m hi))

def upperMarkedPartialContourEquiv (K i m : ℕ) [NeZero K] (hi0 : 0 < i) (hiK : i ≤ K) :
    UpperMarkedPartialContour K i m ≃
      UpperPointedRawPartialContourForest K (K - i) (K : ZMod (2 * K)) m :=
  (Equiv.sigmaEquivProd _ _).symm.trans
    (Equiv.sigmaCongr (upperPartialContourEquiv K i m hi0 hiK)
      (upperPartialMarkCutEquiv K i m hi0 hiK))

end GinibreProducts.Series.TreeContour
