import GinibreProducts.Ribbon.OpenChainCanonicalCorners

/-!
# Actual ordered corner lists after open-chain cutting

Both retained endpoints are omitted.  The first end includes the first
lower turn; the reversed last end includes the last lower turn.  Middle
block interiors omit both endpoints, and singleton lower corners occur
only between successive middle blocks.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.OpenChainCornerLists

noncomputable section

open ColorChain CornerFactors OpenChainBlocks

variable {K r L : ℕ} [NeZero L]

omit [NeZero L] in
@[simp] theorem actualCorners_length (w : Word K L) :
    (actualCorners w).length = L - 1 := by
  simp only [actualCorners, cornerRange, List.length_map, List.length_range', Nat.sub_zero]

def segmentCorners (B : BlockList K r L) (t : Fin (r + 1)) : List Corner :=
  canonicalInterior (B.endpointColor t.castSucc).val (B.endpointColor t.succ).val
    (B.peakColor t).val

def cutCorner (B : BlockList K r L) (t : Fin r) : Corner :=
  ⟨(B.lowerColor t).val, .lower⟩

def blockListCorners (B : BlockList K r L) : List Corner :=
  assemble r (segmentCorners B) (cutCorner B)

omit [NeZero L] in
theorem actual_segmentCorners (B : BlockList K r L) (t : Fin (r + 1)) :
    cornerRange B.colors.extend (B.partition.start t) (B.partition.stop t) =
      segmentCorners B t := by
  rw [cornerRange_translate]
  change cornerRange (fun q => B.colors.extend (B.partition.start t + q))
    0 (B.partition.gap t) = _
  calc
    _ = cornerRange (canonicalColor (B.endpointColor t.castSucc).val (B.peakColor t).val)
        0 (B.partition.gap t) :=
      cornerRange_zero_congr (B.colors_segment t)
    _ = segmentCorners B t := by
      rw [B.gap_eq_length]
      exact canonical_cornerRange (B.peak_left t) (B.peak_right t) (B.length_pos t)

omit [NeZero L] in
theorem actual_cutCorner (B : BlockList K r L) (t : Fin r) :
    cornerAt B.colors.extend (B.partition.start t.succ) = cutCorner B t := by
  have hlow := B.isLower_at_start t.succ (by simp)
  rw [cornerAt_lower hlow.2.2.1 hlow.2.2.2]
  have hc := B.colors_cut t.succ.castSucc
  exact congrArg (fun x : ℕ => (⟨x, .lower⟩ : Corner)) hc

omit [NeZero L] in
/-- Cutting the actual reconstructed word gives exactly the ordered code
list.  No corner-list identity is a hypothesis. -/
theorem actualCorners_blockList (B : BlockList K r L) :
    actualCorners B.colors = blockListCorners B := by
  have h := cornerRange_partition B.colors.extend B.partition.endpoint B.partition.strictMono
  rw [B.partition.zero, B.partition.last] at h
  change actualCorners B.colors = assemble r
    (fun t => cornerRange B.colors.extend (B.partition.start t) (B.partition.stop t))
    (fun t => cornerAt B.colors.extend (B.partition.start t.succ)) at h
  simpa only [actual_segmentCorners, actual_cutCorner, blockListCorners] using h

theorem actualCorners_ranked (W : RankedWord K r L) :
    actualCorners W.colors = blockListCorners W.toBlockList := by
  rw [← W.toBlockList_colors]
  exact actualCorners_blockList W.toBlockList

def firstEndCorners {n : ℕ} (B : BlockList K (n + 2) L) : List Corner :=
  endCorners (B.endpointColor 0).val (B.peakColor 0).val (B.lowerColor 0).val

def lastEndCorners {n : ℕ} (B : BlockList K (n + 2) L) : List Corner :=
  endCorners (B.endpointColor (Fin.last (n + 3))).val
    (B.peakColor (Fin.last (n + 2))).val (B.lowerColor (Fin.last (n + 1))).val

/-- The middle list includes each intermediate lower turn exactly once,
and excludes the first and last lower turns assigned to the two end lists. -/
def middleCorners {n : ℕ} (B : BlockList K (n + 2) L) : List Corner :=
  assemble n
    (fun t => blockCorners (B.lowerColor t.castSucc).val
      (B.peakColor t.succ.castSucc).val (B.lowerColor t.succ).val)
    (fun t => ⟨(B.lowerColor t.succ.castSucc).val, .lower⟩)

omit [NeZero L] in
theorem firstEndCorners_eq {n : ℕ} (B : BlockList K (n + 2) L) :
    segmentCorners B 0 ++ [cutCorner B 0] = firstEndCorners B := by
  exact canonicalInterior_add_lower_eq_end (B.peak_left 0)
    (B.peak_right_strict 0 (by simp))

omit [NeZero L] in
theorem lastEndCorners_reverse_eq {n : ℕ} (B : BlockList K (n + 2) L) :
    [cutCorner B (Fin.last (n + 1))] ++ segmentCorners B (Fin.last (n + 2)) =
      (lastEndCorners B).reverse := by
  exact lower_add_canonicalInterior_eq_end_reverse (B.peak_right (Fin.last (n + 2)))
    (B.peak_left_strict (Fin.last (n + 2)) (by simp))

omit [NeZero L] in
theorem middle_segmentCorners {n : ℕ} (B : BlockList K (n + 2) L) (t : Fin (n + 1)) :
    segmentCorners B t.succ.castSucc = blockCorners (B.lowerColor t.castSucc).val
      (B.peakColor t.succ.castSucc).val (B.lowerColor t.succ).val := by
  have h := max_lt_iff.mp (B.middle_peak_gt t)
  change canonicalInterior (B.lowerColor t.castSucc).val (B.lowerColor t.succ).val
    (B.peakColor t.succ.castSucc).val = _
  simp only [canonicalInterior, if_neg (Nat.ne_of_lt h.1), if_neg (Nat.ne_of_lt h.2)]

omit [NeZero L] in
/-- Full ordered exterior decomposition, including each lower occurrence
once and omitting precisely the two retained endpoints. -/
theorem actualCorners_exterior {n : ℕ} (B : BlockList K (n + 2) L) :
    actualCorners B.colors =
      firstEndCorners B ++ middleCorners B ++ (lastEndCorners B).reverse := by
  rw [actualCorners_blockList]
  unfold blockListCorners
  rw [assemble_exterior, firstEndCorners_eq, lastEndCorners_reverse_eq]
  simp only [middle_segmentCorners, middleCorners, cutCorner]

def directWord (D : DirectCode K L) : DirectWords K :=
  ⟨⟨L, D.2.colors⟩, D.2.colors_unitSteps,
    D.2.colors_atMostOneLowerTurn_iff.mpr (by have h := D.1.isLt; omega)⟩

omit [NeZero L] in
/-- The direct branch is the existing actual direct-word corner list. -/
theorem actualCorners_direct (D : DirectCode K L) :
    actualCorners D.2.colors = Decorations.directWordCorners (directWord D) :=
  actualCorners_eq_directCorners D.2.colors

def decodedCorners : DirectCode K L ⊕ ExteriorCode K L → List Corner
  | Sum.inl D => Decorations.directWordCorners (directWord D)
  | Sum.inr ⟨_, B⟩ => firstEndCorners B ++ middleCorners B ++ (lastEndCorners B).reverse

/-- The proved actual cut/glue equivalence preserves the full ordered corner
sequence, with no assumed graph, weight, or corner decomposition identity. -/
theorem actualCorners_equiv (w : UnitWords K L) :
    actualCorners w.val = decodedCorners (unitWordsEquivDirectOrExterior K L w) := by
  cases hcode : unitWordsEquivDirectOrExterior K L w with
  | inl D =>
    have hw := (unitWordsEquivDirectOrExterior K L).symm_apply_apply w
    rw [hcode] at hw
    have hc := congrArg Subtype.val hw
    change D.2.colors = w.val at hc
    rw [← hc]
    exact actualCorners_direct D
  | inr E =>
    rcases E with ⟨n, B⟩
    have hw := (unitWordsEquivDirectOrExterior K L).symm_apply_apply w
    rw [hcode] at hw
    have hc := congrArg Subtype.val hw
    change B.colors = w.val at hc
    rw [← hc]
    exact actualCorners_exterior B

end

end GinibreProducts.Ribbon.OpenChainCornerLists
