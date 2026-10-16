import GinibreProducts.Ribbon.CycleRootedBlockWords
import GinibreProducts.Ribbon.OpenChainCanonicalCorners

/-! Every literal cyclic position is one retained block-corner occurrence. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.CycleRootedBlockWords
noncomputable section
attribute [local instance] Classical.propDecidable

open CycleBlockWords CycleColorBlocks CycleBlockContourCounting ColorChain
open CornerFactors OpenChainCornerLists

variable {K r : ℕ}

namespace RootedBlockData

theorem localCorners_eq_range (B : RootedBlockData K r) (t : Fin r) :
    localCorners B t = ⟨(B.lower t).val, .lower⟩ ::
      cornerRange (canonicalColor (B.lower t).val (B.upper t).val.val) 0
        (blockLength B t) := by
  unfold blockLength
  rw [canonical_strict_cornerRange (B.upper t).property.1 (B.upper t).property.2]
  rfl

theorem localCorners_length (B : RootedBlockData K r) (t : Fin r) :
    (localCorners B t).length = blockLength B t := by
  have h := blockLength_two_le B t
  rw [localCorners_eq_range]
  simp only [List.length_cons, cornerRange, List.length_map, List.length_range',
    Nat.sub_zero]
  omega

theorem corner_zero (B : RootedBlockData K r) (t : Fin r) :
    corner B ⟨t, ⟨0, by
      rw [localCorners_length]
      have h := blockLength_two_le B t
      omega⟩⟩ = ⟨(B.lower t).val, .lower⟩ := rfl

theorem corner_pos (B : RootedBlockData K r) (t : Fin r)
    (q : Fin (localCorners B t).length) (hq : 0 < q.val) :
    corner B ⟨t, q⟩ =
      cornerAt (canonicalColor (B.lower t).val (B.upper t).val.val) q.val := by
  rcases q with ⟨q, hqL⟩
  cases q with
  | zero => exact False.elim (Nat.not_lt_zero _ hq)
  | succ p =>
      change (localCorners B t)[p + 1]'hqL = _
      simp only [localCorners_eq_range, cornerRange, Nat.zero_add, Nat.sub_zero,
        List.getElem_cons_succ, List.getElem_map, List.getElem_range'_1]
      congr 1
      omega

variable (B : RootedBlockData K r) (hr : 0 < r)

def heightWord : CycleColoredContours.HeightWord K (totalLength B) := by
  letI : NeZero (totalLength B) := ⟨Nat.ne_of_gt (totalLength_pos B hr)⟩
  letI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  exact ⟨totalLength_pos B hr, (toBlockList B).colors, (toBlockList B).colors_unitSteps⟩

def occurrenceEquiv : CornerOccurrence B ≃ Fin (totalLength B) := by
  letI : NeZero (totalLength B) := ⟨Nat.ne_of_gt (totalLength_pos B hr)⟩
  letI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  let C := toBlockList B
  exact (Equiv.sigmaCongrRight fun t => finCongr ((localCorners_length B t).trans
    (C.gap_eq_length t).symm)).trans
      (C.pointEquiv.trans (positionEquiv (totalLength B)).symm)

theorem heightWord_position_occurrence [NeZero (totalLength B)] [NeZero r]
    (q : CornerOccurrence B) :
    (heightWord B hr).position (occurrenceEquiv B hr q) =
      (toBlockList B).pointEquiv
        ⟨q.1, finCongr ((localCorners_length B q.1).trans
          ((toBlockList B).gap_eq_length q.1).symm) q.2⟩ := by
  letI : NeZero (totalLength B) := ⟨Nat.ne_of_gt (totalLength_pos B hr)⟩
  letI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  exact (positionEquiv (totalLength B)).apply_symm_apply _

end RootedBlockData

namespace HeightWord

variable {K N : ℕ} (W : CycleColoredContours.HeightWord K N)

theorem corner_eq_neighbors (i : Fin N) :
    W.corner i = ⟨(W.level i).val,
      if (W.level (W.prev i)).val = (W.level i).val + 1 ∧
        (W.level (W.next i)).val = (W.level i).val + 1 then .lower else
      if (W.level i).val = (W.level (W.prev i)).val + 1 ∧
        (W.level i).val = (W.level (W.next i)).val + 1 then .upper else .monotone⟩ := by
  have hpt := W.down_eq_true_iff (W.prev i)
  have hpf := W.down_eq_false_iff (W.prev i)
  rw [W.next_prev] at hpt hpf
  have hl := W.passage_lower_iff i
  rw [hpt, W.down_eq_false_iff] at hl
  have hu := W.passage_upper_iff i
  rw [hpf, W.down_eq_true_iff] at hu
  change (⟨(W.level i).val, W.passage i⟩ : Corner) = _
  simp only [← hl, ← hu]
  cases hpass : W.passage i <;> simp only [hpass, reduceCtorEq, ↓reduceIte]

theorem corner_of_lower (i : Fin N) (h : IsLower W.colors (W.position i)) :
    W.corner i = ⟨(W.level i).val, .lower⟩ := by
  rw [corner_eq_neighbors]
  have hp : (W.level (W.prev i)).val = (W.level i).val + 1 := by
    simpa only [CycleColoredContours.HeightWord.level, W.position_prev] using h.1
  have hn : (W.level (W.next i)).val = (W.level i).val + 1 := by
    simpa only [CycleColoredContours.HeightWord.level, W.position_next] using h.2
  rw [if_pos ⟨hp, hn⟩]

end HeightWord

namespace RootedBlockData

theorem heightWord_corner_occurrence (B : RootedBlockData K r) (hr : 0 < r)
    (q : CornerOccurrence B) :
    (heightWord B hr).corner (occurrenceEquiv B hr q) = corner B q := by
  letI : NeZero (totalLength B) := ⟨Nat.ne_of_gt (totalLength_pos B hr)⟩
  letI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  rcases q with ⟨t, q⟩
  let C := toBlockList B
  let W := heightWord B hr
  let p : Fin (C.partition.gap t) :=
    finCongr ((localCorners_length B t).trans (C.gap_eq_length t).symm) q
  let i := occurrenceEquiv B hr ⟨t, q⟩
  have hpos : W.position i = C.pointEquiv ⟨t, p⟩ :=
    heightWord_position_occurrence B hr ⟨t, q⟩
  have hcur : (W.level i).val =
      canonicalColor (B.lower t).val (B.upper t).val.val q.val := by
    change (C.colors (W.position i)).val = _
    rw [hpos, C.colors_point_val]
    rfl
  by_cases hq : q.val = 0
  · have hp : p = ⟨0, C.partition.gap_pos t⟩ := Fin.ext hq
    have hlow : IsLower W.colors (W.position i) := by
      change IsLower C.colors (W.position i)
      rw [hpos, hp]
      exact C.isLower_point_zero t
    have hget : corner B ⟨t, q⟩ = ⟨(B.lower t).val, .lower⟩ := by
      have hzero : q = ⟨0, by simp [localCorners]⟩ := Fin.ext hq
      rw [hzero]
      rfl
    rw [HeightWord.corner_of_lower W i hlow, hcur, hq, canonicalColor_zero, hget]
  · have hqpos : 0 < q.val := Nat.pos_of_ne_zero hq
    have hprev : (W.level (W.prev i)).val =
        canonicalColor (B.lower t).val (B.upper t).val.val (q.val - 1) := by
      change (C.colors (W.position (W.prev i))).val = _
      rw [W.position_prev, hpos, C.point_prev_within t p hqpos, C.colors_point_val]
      rfl
    have hnext : (W.level (W.next i)).val =
        canonicalColor (B.lower t).val (B.upper t).val.val (q.val + 1) := by
      change (C.colors (W.position (W.next i))).val = _
      rw [W.position_next, hpos, C.colors_point_next_val]
      rfl
    rw [HeightWord.corner_eq_neighbors, hprev, hcur, hnext, corner_pos B t q hqpos]
    rfl

end RootedBlockData

end
end GinibreProducts.Ribbon.CycleRootedBlockWords
