import GinibreProducts.Ribbon.CycleBlockLowerOrder
import GinibreProducts.Ribbon.CycleBlockPartition

/-!
# Cut and closure for literal rooted cyclic colour blocks

The ordered lower occurrences and their canonical colours are constructed
in `CycleBlockLowerOrder`.  Positive-gap partitions supply the literal
positions used when gluing the canonical blocks.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.CycleBlockWords

noncomputable section

open scoped BigOperators
open CycleColorBlocks ColorChain

variable {K r L : ℕ} [NeZero L] [NeZero r]

namespace RootedWord

def partition (W : RootedWord K r L) : CycleBlockPartition.RootedPartition r L where
  endpoint := W.endpoint
  strictMono := W.endpoint_strictMono
  zero := W.endpoint_zero
  last := W.endpoint_last

@[simp] theorem partition_start (W : RootedWord K r L) (t : Fin r) :
    W.partition.start t = (W.lowerPosition t).val := W.endpoint_castSucc t

@[simp] theorem partition_gap (W : RootedWord K r L) (t : Fin r) :
    W.partition.gap t = W.gap t := by
  unfold CycleBlockPartition.RootedPartition.gap
  rw [partition_start]
  rfl

/-- Extract the actual lower colours and the unique peak of each first return. -/
def toBlockList (W : RootedWord K r L) : BlockList K r L where
  lower := W.lowerColor
  upper := W.peakColor
  upper_gt := W.peakColor_gt
  length_sum := by
    have h := W.partition.sum_gap
    simpa only [partition_gap, W.gap_eq_canonicalLength] using h

end RootedWord

namespace BlockList

variable (B : BlockList K r L)

def length (t : Fin r) : ℕ :=
  canonicalLength (B.lower t).val (B.lower (finRotate r t)).val (B.upper t).val

omit [NeZero L] [NeZero r] in
theorem length_two_le (t : Fin r) : 2 ≤ B.length t := by
  have h := max_lt_iff.mp (B.upper_gt t)
  unfold length canonicalLength
  omega

omit [NeZero L] [NeZero r] in
theorem length_pos (t : Fin r) : 0 < B.length t := by
  have h := B.length_two_le t
  omega

def partition : CycleBlockPartition.RootedPartition r L :=
  CycleBlockPartition.RootedPartition.fromGaps B.length B.length_pos B.length_sum

omit [NeZero L] [NeZero r] in
@[simp] theorem gap_eq_length (t : Fin r) : B.partition.gap t = B.length t :=
  CycleBlockPartition.RootedPartition.gap_fromGaps B.length B.length_pos B.length_sum t

def pointEquiv : (Σ t : Fin r, Fin (B.partition.gap t)) ≃ ZMod L :=
  B.partition.positionEquiv.trans (positionEquiv L)

omit [NeZero r] in
@[simp] theorem pointEquiv_apply (t : Fin r) (q : Fin (B.partition.gap t)) :
    B.pointEquiv ⟨t, q⟩ = ((B.partition.start t + q.val : ℕ) : ZMod L) := rfl

def blockColor (t : Fin r) (q : ℕ) : Fin (K + 1) :=
  ⟨canonicalColor (B.lower t).val (B.upper t).val q,
    lt_of_le_of_lt
      (canonicalColor_le_peak (Nat.le_of_lt (lt_of_le_of_lt (le_max_left _ _) (B.upper_gt t))) q)
      (B.upper t).isLt⟩

/-- The colour at each original occurrence is obtained from its unique
prefix interval and its literal offset inside that interval. -/
def colors (z : ZMod L) : Fin (K + 1) :=
  let x := B.pointEquiv.symm z
  B.blockColor x.1 x.2.val

omit [NeZero r] in
@[simp] theorem colors_point (t : Fin r) (q : Fin (B.partition.gap t)) :
    B.colors (B.pointEquiv ⟨t, q⟩) = B.blockColor t q.val := by
  exact congrArg (fun x : Σ t : Fin r, Fin (B.partition.gap t) =>
    B.blockColor x.1 x.2.val) (B.pointEquiv.symm_apply_apply ⟨t, q⟩)

omit [NeZero r] in
theorem colors_point_val (t : Fin r) (q : Fin (B.partition.gap t)) :
    (B.colors (B.pointEquiv ⟨t, q⟩)).val =
      canonicalColor (B.lower t).val (B.upper t).val q.val := by
  rw [B.colors_point]
  rfl

omit [NeZero r] in
theorem colors_point_zero (t : Fin r) :
    (B.colors (B.pointEquiv ⟨t, ⟨0, B.partition.gap_pos t⟩⟩)).val = (B.lower t).val := by
  rw [B.colors_point_val, canonicalColor_zero]

end BlockList

theorem positionEquiv_rotate (q : Fin L) :
    positionEquiv L (finRotate L q) = positionEquiv L q + 1 := by
  by_cases h : q.val + 1 < L
  · rw [rotate_nonwrap q h]
    simp only [positionEquiv_apply, Nat.cast_add, Nat.cast_one]
  · rw [rotate_wrap q h, positionEquiv_zero, positionEquiv_apply]
    have he : q.val + 1 = L := by have hq := q.isLt; omega
    rw [← Nat.cast_one, ← Nat.cast_add, he, ZMod.natCast_self]

theorem canonicalColor_first {a j : ℕ} (h : a < j) :
    canonicalColor a j 1 = a + 1 := by
  unfold canonicalColor
  rw [if_pos (by omega)]

theorem canonicalColor_penultimate {a b j : ℕ} (ha : a < j) (hb : b < j) :
    canonicalColor a j (canonicalLength a b j - 1) = b + 1 := by
  unfold canonicalColor canonicalLength
  split_ifs <;> omega

namespace BlockList

variable (B : BlockList K r L)

theorem point_next_within (t : Fin r) (q : Fin (B.partition.gap t))
    (h : q.val + 1 < B.partition.gap t) :
    B.pointEquiv ⟨t, q⟩ + 1 = B.pointEquiv ⟨t, ⟨q.val + 1, h⟩⟩ := by
  have hp := B.partition.positionEquiv_rotate t q
  rw [dif_pos h] at hp
  exact (positionEquiv_rotate (B.partition.positionEquiv ⟨t, q⟩)).symm.trans
    (congrArg (positionEquiv L) hp)

theorem point_next_boundary (t : Fin r) (q : Fin (B.partition.gap t))
    (h : ¬ q.val + 1 < B.partition.gap t) :
    B.pointEquiv ⟨t, q⟩ + 1 =
      B.pointEquiv ⟨finRotate r t, ⟨0, B.partition.gap_pos _⟩⟩ := by
  have hp := B.partition.positionEquiv_rotate t q
  rw [dif_neg h] at hp
  exact (positionEquiv_rotate (B.partition.positionEquiv ⟨t, q⟩)).symm.trans
    (congrArg (positionEquiv L) hp)

theorem colors_point_next_val (t : Fin r) (q : Fin (B.partition.gap t)) :
    (B.colors (B.pointEquiv ⟨t, q⟩ + 1)).val =
      canonicalColor (B.lower t).val (B.upper t).val (q.val + 1) := by
  by_cases h : q.val + 1 < B.partition.gap t
  · rw [B.point_next_within t q h, B.colors_point_val]
  · rw [B.point_next_boundary t q h, B.colors_point_zero]
    have he : q.val + 1 = B.length t := by
      have hq := q.isLt
      have hg := B.gap_eq_length t
      omega
    rw [he]
    exact (canonicalColor_last
      (Nat.le_of_lt (max_lt_iff.mp (B.upper_gt t)).1)
      (Nat.le_of_lt (max_lt_iff.mp (B.upper_gt t)).2)).symm

theorem colors_unitSteps : CyclicUnitSteps B.colors := by
  intro z
  obtain ⟨⟨t, q⟩, rfl⟩ := B.pointEquiv.surjective z
  rw [B.colors_point_next_val, B.colors_point_val]
  apply canonicalColor_unitSteps
    (Nat.le_of_lt (max_lt_iff.mp (B.upper_gt t)).1)
    (Nat.le_of_lt (max_lt_iff.mp (B.upper_gt t)).2)
  have hq := q.isLt
  simpa only [B.gap_eq_length, length] using hq

theorem point_prev_within (t : Fin r) (q : Fin (B.partition.gap t)) (hq : 0 < q.val) :
    B.pointEquiv ⟨t, q⟩ - 1 =
      B.pointEquiv ⟨t, ⟨q.val - 1, by omega⟩⟩ := by
  let p : Fin (B.partition.gap t) := ⟨q.val - 1, by have hqg := q.isLt; omega⟩
  have hpq : p.val + 1 < B.partition.gap t := by have hqg := q.isLt; dsimp [p]; omega
  have he : (⟨p.val + 1, hpq⟩ : Fin (B.partition.gap t)) = q := by
    apply Fin.ext
    dsimp [p]
    omega
  have hp := B.point_next_within t p hpq
  rw [he] at hp
  rw [← hp]
  simp [p]

theorem point_prev_boundary (t : Fin r) :
    B.pointEquiv ⟨t, ⟨0, B.partition.gap_pos t⟩⟩ - 1 =
      B.pointEquiv ⟨(finRotate r).symm t,
        ⟨B.partition.gap ((finRotate r).symm t) - 1, by
          have h := B.partition.gap_pos ((finRotate r).symm t); omega⟩⟩ := by
  let u := (finRotate r).symm t
  let q : Fin (B.partition.gap u) := ⟨B.partition.gap u - 1, by
    have h := B.partition.gap_pos u; omega⟩
  have hlast : ¬ q.val + 1 < B.partition.gap u := by
    have h := B.partition.gap_pos u
    dsimp [q]
    omega
  have hnext := B.point_next_boundary u q hlast
  have hrot : finRotate r u = t := (finRotate r).apply_symm_apply t
  rw [hrot] at hnext
  rw [← hnext]
  simp [u, q]

theorem isLower_point_zero (t : Fin r) :
    IsLower B.colors (B.pointEquiv ⟨t, ⟨0, B.partition.gap_pos t⟩⟩) := by
  constructor
  · rw [B.point_prev_boundary, B.colors_point_val, B.colors_point_zero]
    change canonicalColor (B.lower ((finRotate r).symm t)).val
      (B.upper ((finRotate r).symm t)).val
      (B.partition.gap ((finRotate r).symm t) - 1) = (B.lower t).val + 1
    rw [B.gap_eq_length]
    have h := canonicalColor_penultimate
      (max_lt_iff.mp (B.upper_gt ((finRotate r).symm t))).1
      (max_lt_iff.mp (B.upper_gt ((finRotate r).symm t))).2
    simpa only [length, Equiv.apply_symm_apply] using h
  · rw [B.colors_point_next_val, B.colors_point_zero]
    exact canonicalColor_first (max_lt_iff.mp (B.upper_gt t)).1

theorem isLower_point_iff (t : Fin r) (q : Fin (B.partition.gap t)) :
    IsLower B.colors (B.pointEquiv ⟨t, q⟩) ↔ q.val = 0 := by
  constructor
  · intro hlow
    by_contra hnot
    have hq : 0 < q.val := Nat.pos_of_ne_zero hnot
    have hprev := hlow.1
    have hnext := hlow.2
    rw [B.point_prev_within t q hq, B.colors_point_val, B.colors_point_val] at hprev
    rw [B.colors_point_next_val, B.colors_point_val] at hnext
    have hlen : q.val < B.length t := by simpa only [B.gap_eq_length] using q.isLt
    apply canonicalColor_valleyFree (B.lower t).val (B.upper t).val (B.length t)
      (q.val - 1) (by omega)
    change
      canonicalColor (B.lower t).val (B.upper t).val (q.val - 1) =
          canonicalColor (B.lower t).val (B.upper t).val (q.val - 1 + 1) + 1 ∧
      canonicalColor (B.lower t).val (B.upper t).val (q.val - 1 + 2) =
          canonicalColor (B.lower t).val (B.upper t).val (q.val - 1 + 1) + 1
    have h1 : q.val - 1 + 1 = q.val := by omega
    have h2 : q.val - 1 + 2 = q.val + 1 := by omega
    rw [h1, h2]
    exact ⟨hprev, hnext⟩
  · intro hq
    have he : q = ⟨0, B.partition.gap_pos t⟩ := Fin.ext hq
    rw [he]
    exact B.isLower_point_zero t

def lowerEmbedding : Fin r ↪ Fin L where
  toFun t := B.partition.positionEquiv ⟨t, ⟨0, B.partition.gap_pos t⟩⟩
  inj' _t _u h := congrArg Sigma.fst (B.partition.positionEquiv.injective h)

omit [NeZero L] [NeZero r] in
@[simp] theorem lowerEmbedding_val (t : Fin r) :
    (B.lowerEmbedding t).val = B.partition.start t := by
  change (B.partition.positionEquiv ⟨t, ⟨0, B.partition.gap_pos t⟩⟩).val =
    B.partition.start t
  simp only [CycleBlockPartition.RootedPartition.positionEquiv_apply_val, Nat.add_zero]

omit [NeZero L] [NeZero r] in
theorem lowerEmbedding_strictMono : StrictMono B.lowerEmbedding := by
  intro t u htu
  change (B.lowerEmbedding t).val < (B.lowerEmbedding u).val
  rw [B.lowerEmbedding_val, B.lowerEmbedding_val]
  exact B.partition.strictMono (show t.castSucc < u.castSucc from htu)

theorem lowerEmbedding_zero : B.lowerEmbedding 0 = 0 := by
  apply Fin.ext
  rw [B.lowerEmbedding_val]
  exact B.partition.zero

theorem lowerPositions_eq :
    lowerPositions B.colors = Finset.univ.map B.lowerEmbedding := by
  classical
  ext q
  simp only [mem_lowerPositions, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · intro hlow
    obtain ⟨⟨t, u⟩, he⟩ := B.partition.positionEquiv.surjective q
    have hp : B.pointEquiv ⟨t, u⟩ = (q.val : ZMod L) :=
      congrArg (positionEquiv L) he
    have hu : u.val = 0 := (B.isLower_point_iff t u).mp (by rw [hp]; exact hlow)
    have hueq : u = ⟨0, B.partition.gap_pos t⟩ := Fin.ext hu
    refine ⟨t, ?_⟩
    change B.partition.positionEquiv ⟨t, ⟨0, B.partition.gap_pos t⟩⟩ = q
    rw [← hueq]
    exact he
  · rintro ⟨t, rfl⟩
    have h := B.isLower_point_zero t
    simpa only [pointEquiv_apply, lowerEmbedding_val, Nat.add_zero] using h

theorem colors_lower_zero : IsLower B.colors 0 := by
  have hp : B.pointEquiv ⟨0, ⟨0, B.partition.gap_pos 0⟩⟩ = 0 := by
    change positionEquiv L (B.lowerEmbedding 0) = 0
    rw [B.lowerEmbedding_zero, positionEquiv_zero]
  have h := B.isLower_point_zero 0
  rwa [hp] at h

theorem colors_lower_card : (lowerPositions B.colors).card = r := by
  rw [B.lowerPositions_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Glue the complete canonical blocks at their literal prefix positions. -/
def toRootedWord : RootedWord K r L where
  colors := B.colors
  unitSteps := B.colors_unitSteps
  lower_zero := B.colors_lower_zero
  lower_card := B.colors_lower_card

theorem toRootedWord_lowerPosition (t : Fin r) :
    B.toRootedWord.lowerPosition t = B.lowerEmbedding t := by
  classical
  have hmem : ∀ t : Fin r, B.lowerEmbedding t ∈ lowerPositions B.colors := by
    intro t
    rw [B.lowerPositions_eq]
    exact Finset.mem_map.mpr ⟨t, Finset.mem_univ t, rfl⟩
  have h := Finset.orderEmbOfFin_unique B.toRootedWord.lower_card hmem
    B.lowerEmbedding_strictMono
  exact (congrFun h t).symm

theorem toRootedWord_lowerEnumeration (t : Fin r) :
    (B.toRootedWord.lowerEnumeration t).val =
      B.pointEquiv ⟨t, ⟨0, B.partition.gap_pos t⟩⟩ := by
  rw [B.toRootedWord.lowerEnumeration_apply, B.toRootedWord_lowerPosition]
  simp only [lowerEmbedding_val, pointEquiv_apply, Nat.add_zero]

theorem toRootedWord_lowerColor (t : Fin r) :
    B.toRootedWord.lowerColor t = B.lower t := by
  apply Fin.ext
  change (B.colors (B.toRootedWord.lowerEnumeration t).val).val = (B.lower t).val
  rw [B.toRootedWord_lowerEnumeration, B.colors_point_zero]

theorem toRootedWord_partition : B.toRootedWord.partition = B.partition := by
  apply CycleBlockPartition.RootedPartition.ext
  intro q
  change B.toRootedWord.endpoint q = B.partition.endpoint q
  by_cases hq : q.val < r
  · let t : Fin r := ⟨q.val, hq⟩
    have he : t.castSucc = q := Fin.ext rfl
    rw [← he, B.toRootedWord.endpoint_castSucc, B.toRootedWord_lowerPosition,
      B.lowerEmbedding_val]
    rfl
  · have he : q = Fin.last r := by
      apply Fin.ext
      have h := q.isLt
      simp only [Fin.val_last]
      omega
    rw [he, B.toRootedWord.endpoint_last, B.partition.last]

theorem toRootedWord_gap (t : Fin r) : B.toRootedWord.gap t = B.length t := by
  rw [← B.toRootedWord.partition_gap, B.toRootedWord_partition, B.gap_eq_length]

theorem toRootedWord_peakColor (t : Fin r) : B.toRootedWord.peakColor t = B.upper t := by
  have hlen := B.toRootedWord.gap_eq_canonicalLength t
  rw [B.toRootedWord_gap, B.toRootedWord_lowerColor, B.toRootedWord_lowerColor] at hlen
  have hpeak := B.toRootedWord.peakColor_gt t
  rw [B.toRootedWord_lowerColor, B.toRootedWord_lowerColor] at hpeak
  have hB := max_lt_iff.mp (B.upper_gt t)
  have hW := max_lt_iff.mp hpeak
  apply Fin.ext
  unfold length canonicalLength at hlen
  omega

omit [NeZero L] [NeZero r] in
@[ext] theorem ext {B C : BlockList K r L}
    (hlower : B.lower = C.lower) (hupper : B.upper = C.upper) : B = C := by
  cases B
  cases C
  cases hlower
  cases hupper
  rfl

theorem toRootedWord_toBlockList : B.toRootedWord.toBlockList = B := by
  apply BlockList.ext
  · funext t
    exact B.toRootedWord_lowerColor t
  · funext t
    exact B.toRootedWord_peakColor t

end BlockList

namespace RootedWord

variable (W : RootedWord K r L)

theorem toBlockList_partition : W.toBlockList.partition = W.partition := by
  apply CycleBlockPartition.RootedPartition.ext_of_gap
  intro t
  rw [W.toBlockList.gap_eq_length, W.partition_gap]
  exact (W.gap_eq_canonicalLength t).symm

theorem toBlockList_colors : W.toBlockList.colors = W.colors := by
  funext z
  obtain ⟨⟨t, q⟩, rfl⟩ := W.toBlockList.pointEquiv.surjective z
  apply Fin.ext
  rw [W.toBlockList.colors_point_val]
  have hq : q.val ≤ W.gap t := by
    have h := q.isLt
    have hg : W.toBlockList.partition.gap t = W.gap t := by
      rw [W.toBlockList_partition, W.partition_gap]
    omega
  have hp : W.toBlockList.pointEquiv ⟨t, q⟩ =
      (((W.lowerPosition t).val + q.val : ℕ) : ZMod L) := by
    have hs : W.toBlockList.partition.start t = (W.lowerPosition t).val := by
      rw [W.toBlockList_partition, W.partition_start]
    rw [W.toBlockList.pointEquiv_apply]
    exact congrArg (fun a : ℕ => ((a + q.val : ℕ) : ZMod L)) hs
  rw [hp]
  exact (W.colors_eq_canonical t q.val hq).symm

omit [NeZero L] [NeZero r] in
@[ext] theorem ext {W V : RootedWord K r L} (hc : W.colors = V.colors) : W = V := by
  cases W
  cases V
  cases hc
  rfl

theorem toBlockList_toRootedWord : W.toBlockList.toRootedWord = W := by
  apply RootedWord.ext
  exact W.toBlockList_colors

omit [NeZero r] in
/-- Different ranks retain different original occurrences even when their
colours or entire neighbouring colour patterns are equal. -/
theorem lowerEnumeration_distinct {t u : Fin r} (h : t ≠ u) :
    (W.lowerEnumeration t).val ≠ (W.lowerEnumeration u).val := by
  intro he
  exact h (W.lowerEnumeration.injective (Subtype.ext he))

end RootedWord

/-- Exact cut and closure of the complete literal rooted cyclic word.
The inverse glues canonical increasing/decreasing blocks by prefix lengths. -/
def rootedWordEquivBlockList (K r L : ℕ) [NeZero L] [NeZero r] :
    RootedWord K r L ≃ BlockList K r L where
  toFun := RootedWord.toBlockList
  invFun := BlockList.toRootedWord
  left_inv := RootedWord.toBlockList_toRootedWord
  right_inv := BlockList.toRootedWord_toBlockList

/-- A one-block circuit traverses the full original length before closing. -/
theorem RootedWord.gap_one (W : RootedWord K 1 L) : W.gap 0 = L := by
  have h := W.partition.sum_gap
  simpa only [Fin.sum_univ_one, W.partition_gap] using h

/-- The source stated directly with the cardinality of the actual cyclic
lower-turn subtype, before choosing bounded representatives. -/
def ActualRootedWords (K r L : ℕ) :=
  {c : ZMod L → Fin (K + 1) // CyclicUnitSteps c ∧ IsLower c 0 ∧
    Nat.card (lowerSet c) = r}

def RootedWord.ofActualCard (c : ZMod L → Fin (K + 1))
    (hc : CyclicUnitSteps c) (hzero : IsLower c 0)
    (hcard : Nat.card (lowerSet c) = r) : RootedWord K r L := by
  let W : RootedWord K (lowerPositions c).card L :=
    { colors := c
      unitSteps := hc
      lower_zero := hzero
      lower_card := rfl }
  exact {
    colors := c
    unitSteps := hc
    lower_zero := hzero
    lower_card := W.lower_card_actual.symm.trans hcard }

def actualWordEquivRootedWord (K r L : ℕ) [NeZero L] [NeZero r] :
    ActualRootedWords K r L ≃ RootedWord K r L where
  toFun x := RootedWord.ofActualCard x.val x.property.1 x.property.2.1 x.property.2.2
  invFun W := ⟨W.colors, W.unitSteps, W.lower_zero, W.lower_card_actual⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := RootedWord.ext rfl

/-- The requested actual-word carrier and the complete literal block-list
carrier are equivalent, with no supplied decomposition or inverse. -/
def actualRootedWordsEquivBlockList (K r L : ℕ) [NeZero L] [NeZero r] :
    ActualRootedWords K r L ≃ BlockList K r L :=
  (actualWordEquivRootedWord K r L).trans (rootedWordEquivBlockList K r L)

end

end GinibreProducts.Ribbon.CycleBlockWords
