import GinibreProducts.Ribbon.OpenChainLowerOrder

/-!
# Cut and closure of actual open unit colour words

Positive canonical segments are glued at their literal prefix positions.
Strict peak inequalities at internal joins give exactly the ranked lower
turns.  The constructions retain both exterior vertices and every repeated
internal occurrence.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.OpenChainBlocks

noncomputable section

open scoped BigOperators
open ColorChain

variable {K r L : ℕ} [NeZero L]

theorem canonicalColor_first_of_lt {a m : ℕ} (ha : a < m) :
    canonicalColor a m 1 = a + 1 := by
  unfold canonicalColor
  rw [if_pos (by omega)]

theorem canonicalColor_penultimate_of_right_lt {a b m : ℕ}
    (ha : a ≤ m) (hb : b < m) :
    canonicalColor a m (canonicalLength a b m - 1) = b + 1 := by
  unfold canonicalColor canonicalLength
  split_ifs <;> omega

theorem canonicalColor_initial_down_iff {a b m : ℕ}
    (ha : a ≤ m) (hb : b ≤ m) (hpos : 0 < canonicalLength a b m) :
    a = canonicalColor a m 1 + 1 ↔ m = a := by
  unfold canonicalColor canonicalLength at *
  split_ifs <;> omega

theorem canonicalColor_final_up_iff {a b m : ℕ}
    (ha : a ≤ m) (hb : b ≤ m) (hpos : 0 < canonicalLength a b m) :
    b = canonicalColor a m (canonicalLength a b m - 1) + 1 ↔ m = b := by
  unfold canonicalColor canonicalLength at *
  split_ifs <;> omega

omit [NeZero L] in
theorem isLower_iff_lowerTurn (w : Word K L) (p : ℕ) (hp : 0 < p) (hL : p < L) :
    IsLower w p ↔ LowerTurn w.extend (p - 1) := by
  have he1 : p - 1 + 1 = p := by omega
  have he2 : p - 1 + 2 = p + 1 := by omega
  simp only [IsLower, LowerTurn, he1, he2, hp, hL, true_and]

omit [NeZero L] in
theorem isLower_succ_iff (w : Word K L) (i : ℕ) (hi : i + 2 ≤ L) :
    IsLower w (i + 1) ↔ LowerTurn w.extend i := by
  simpa only [Nat.add_sub_cancel] using
    isLower_iff_lowerTurn w (i + 1) (by omega) (by omega)

omit [NeZero L] in
/-- The numerical direct branch is exactly the original local turn condition. -/
theorem atMostOneLowerTurn_iff_card (w : Word K L) :
    AtMostOneLowerTurn w.extend L ↔ (lowerPositions w).card ≤ 1 := by
  classical
  constructor
  · intro hone
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have hla := (mem_lowerPositions w a).mp ha
    have hlb := (mem_lowerPositions w b).mp hb
    have hta := (isLower_iff_lowerTurn w a.val hla.1 hla.2.1).mp hla
    have htb := (isLower_iff_lowerTurn w b.val hlb.1 hlb.2.1).mp hlb
    have ha0 := hla.1
    have haL := hla.2.1
    have hb0 := hlb.1
    have hbL := hlb.2.1
    have he := hone (a.val - 1) (b.val - 1) (by omega) (by omega) hta htb
    apply Fin.ext
    omega
  · intro hcard i j hi hj hti htj
    let a : Fin L := ⟨i + 1, by omega⟩
    let b : Fin L := ⟨j + 1, by omega⟩
    have ha : a ∈ lowerPositions w :=
      (mem_lowerPositions w a).mpr ((isLower_succ_iff w i hi).mpr hti)
    have hb : b ∈ lowerPositions w :=
      (mem_lowerPositions w b).mpr ((isLower_succ_iff w j hj).mpr htj)
    have he := congrArg Fin.val (Finset.card_le_one.mp hcard a ha b hb)
    change i + 1 = j + 1 at he
    omega

namespace BlockList

variable (B : BlockList K r L)

def lowerColor (t : Fin r) : Fin K :=
  ⟨(B.endpointColor t.succ.castSucc).val, by
    have h := B.peak_left_strict t.succ (by simp)
    have hb := (B.peakColor t.succ).isLt
    omega⟩

omit [NeZero L] in
@[simp] theorem lowerColor_val (t : Fin r) :
    (B.lowerColor t).val = (B.endpointColor t.succ.castSucc).val := rfl

def length (t : Fin (r + 1)) : ℕ :=
  canonicalLength (B.endpointColor t.castSucc).val (B.endpointColor t.succ).val
    (B.peakColor t).val

def partition : CycleBlockPartition.RootedPartition (r + 1) L :=
  CycleBlockPartition.RootedPartition.fromGaps B.length B.length_pos B.length_sum

omit [NeZero L] in
@[simp] theorem gap_eq_length (t : Fin (r + 1)) : B.partition.gap t = B.length t :=
  CycleBlockPartition.RootedPartition.gap_fromGaps B.length B.length_pos B.length_sum t

def blockColor (t : Fin (r + 1)) (q : ℕ) : Fin (K + 1) :=
  ⟨canonicalColor (B.endpointColor t.castSucc).val (B.peakColor t).val q,
    lt_of_le_of_lt (canonicalColor_le_peak (B.peak_left t) q) (B.peakColor t).isLt⟩

/-- Locate an original occurrence in its unique half-open prefix interval;
the final retained endpoint is included separately. -/
def color (i : ℕ) : Fin (K + 1) :=
  if hi : i < L then
    let x := B.partition.positionEquiv.symm ⟨i, hi⟩
    B.blockColor x.1 x.2.val
  else B.endpointColor (Fin.last (r + 1))

def colors : Word K L := fun p => B.color p.val

omit [NeZero L] in
theorem colors_extend (i : ℕ) (hi : i ≤ L) : B.colors.extend i = (B.color i).val := by
  simp only [Word.extend, colors, Nat.min_eq_left hi]

omit [NeZero L] in
theorem color_point (t : Fin (r + 1)) (q : Fin (B.partition.gap t)) :
    B.color (B.partition.positionEquiv ⟨t, q⟩).val = B.blockColor t q.val := by
  unfold color
  rw [dif_pos (B.partition.positionEquiv ⟨t, q⟩).isLt]
  exact congrArg (fun x : Σ t : Fin (r + 1), Fin (B.partition.gap t) =>
    B.blockColor x.1 x.2.val) (B.partition.positionEquiv.symm_apply_apply ⟨t, q⟩)

omit [NeZero L] in
theorem colors_point (t : Fin (r + 1)) (q : Fin (B.partition.gap t)) :
    B.colors.extend (B.partition.start t + q.val) =
      canonicalColor (B.endpointColor t.castSucc).val (B.peakColor t).val q.val := by
  have hp : (B.partition.positionEquiv ⟨t, q⟩).val = B.partition.start t + q.val := rfl
  rw [← hp, B.colors_extend _ (Nat.le_of_lt (B.partition.positionEquiv ⟨t, q⟩).isLt)]
  exact congrArg Fin.val (B.color_point t q)

omit [NeZero L] in
theorem colors_cut (q : Fin (r + 2)) :
    B.colors.extend (B.partition.endpoint q) = (B.endpointColor q).val := by
  by_cases hq : q.val < r + 1
  · let t : Fin (r + 1) := ⟨q.val, hq⟩
    have he : t.castSucc = q := Fin.ext rfl
    rw [← he]
    have h := B.colors_point t ⟨0, B.partition.gap_pos t⟩
    simpa only [Nat.add_zero, canonicalColor_zero,
      CycleBlockPartition.RootedPartition.start] using h
  · have he : q = Fin.last (r + 1) := by
      apply Fin.ext
      have hi := q.isLt
      simp only [Fin.val_last]
      omega
    rw [he, B.partition.last, B.colors_extend L le_rfl]
    simp only [color, dif_neg (lt_irrefl L)]

omit [NeZero L] in
/-- The complete sequence of each glued segment, including both endpoints. -/
theorem colors_segment (t : Fin (r + 1)) (q : ℕ) (hq : q ≤ B.partition.gap t) :
    B.colors.extend (B.partition.start t + q) =
      canonicalColor (B.endpointColor t.castSucc).val (B.peakColor t).val q := by
  by_cases hlt : q < B.partition.gap t
  · exact B.colors_point t ⟨q, hlt⟩
  · have he : q = B.partition.gap t := by omega
    subst q
    rw [B.partition.start_add_gap]
    change B.colors.extend (B.partition.endpoint t.succ) = _
    rw [B.colors_cut, B.gap_eq_length]
    exact (canonicalColor_last (B.peak_left t) (B.peak_right t)).symm

omit [NeZero L] in
theorem colors_unitSteps : UnitSteps B.colors.extend L := by
  intro i hi
  obtain ⟨t, hlo, hhi⟩ := B.partition.exists_interval ⟨i, hi⟩
  change B.partition.start t ≤ i at hlo
  change i < B.partition.stop t at hhi
  let q := i - B.partition.start t
  have he : B.partition.start t + q = i := by dsimp [q]; omega
  have hg := B.partition.start_add_gap t
  have hq : q < B.partition.gap t := by omega
  have hc := B.colors_segment t q (Nat.le_of_lt hq)
  have hn := B.colors_segment t (q + 1) (by omega)
  rw [he] at hc
  have hen : B.partition.start t + (q + 1) = i + 1 := by omega
  rw [hen] at hn
  rw [hc, hn]
  apply canonicalColor_unitSteps (B.peak_left t) (B.peak_right t)
  have hlen := B.gap_eq_length t
  change q < B.length t
  omega

omit [NeZero L] in
/-- A downward initial step removes the independent first-peak choice. -/
theorem colors_initial_down_iff :
    B.colors.extend 0 = B.colors.extend 1 + 1 ↔
      B.peakColor 0 = B.endpointColor 0 := by
  have hs : B.partition.start (0 : Fin (r + 1)) = 0 := B.partition.zero
  have hc := B.colors_cut (0 : Fin (r + 2))
  rw [B.partition.zero] at hc
  have hn := B.colors_segment 0 1 (B.partition.gap_pos 0)
  simp only [hs, Nat.zero_add] at hn
  rw [hc, hn]
  exact (canonicalColor_initial_down_iff (B.peak_left 0) (B.peak_right 0)
    (B.length_pos 0)).trans
    ⟨fun he => Fin.ext he, fun he => congrArg Fin.val he⟩

omit [NeZero L] in
/-- The upward final step similarly fixes the last peak at the endpoint. -/
theorem colors_final_up_iff :
    B.colors.extend L = B.colors.extend (L - 1) + 1 ↔
      B.peakColor (Fin.last r) = B.endpointColor (Fin.last (r + 1)) := by
  let t : Fin (r + 1) := Fin.last r
  have hs : B.partition.stop t = L := B.partition.last
  have hprevpos : B.partition.start t + (B.partition.gap t - 1) = L - 1 := by
    have hg := B.partition.start_add_gap t
    have hp := B.partition.gap_pos t
    omega
  have hc := B.colors_cut (Fin.last (r + 1))
  rw [B.partition.last] at hc
  have hp := B.colors_segment t (B.partition.gap t - 1) (Nat.sub_le _ _)
  rw [hprevpos, B.gap_eq_length] at hp
  rw [hc, hp]
  exact (canonicalColor_final_up_iff (B.peak_left t) (B.peak_right t)
    (B.length_pos t)).trans
    ⟨fun he => Fin.ext he, fun he => congrArg Fin.val he⟩

omit [NeZero L] in
theorem isLower_at_start (t : Fin (r + 1)) (ht : 0 < t.val) :
    IsLower B.colors (B.partition.start t) := by
  have hp : 0 < B.partition.start t := by
    have h := B.partition.strictMono
      (show (0 : Fin (r + 2)) < t.castSucc from ht)
    simpa only [B.partition.zero, CycleBlockPartition.RootedPartition.start] using h
  have hL := B.partition.start_lt_L t
  let u : Fin (r + 1) := ⟨t.val - 1, by have hi := t.isLt; omega⟩
  have hu : u.succ = t.castSucc := by
    apply Fin.ext
    dsimp [u]
    omega
  have hstop : B.partition.stop u = B.partition.start t :=
    congrArg B.partition.endpoint hu
  have hprevpos : B.partition.start u + (B.partition.gap u - 1) =
      B.partition.start t - 1 := by
    have hg := B.partition.start_add_gap u
    have hgpos := B.partition.gap_pos u
    omega
  have hprev := B.colors_segment u (B.partition.gap u - 1) (Nat.sub_le _ _)
  rw [hprevpos, B.gap_eq_length] at hprev
  have hult : u.val < r := by dsimp [u]; have hi := t.isLt; omega
  have hcan := canonicalColor_penultimate_of_right_lt (B.peak_left u)
    (B.peak_right_strict u hult)
  have hprevcolor : B.colors.extend (B.partition.start t - 1) =
      (B.endpointColor t.castSucc).val + 1 := by
    rw [hprev]
    simpa only [length, hu] using hcan
  have hcur := B.colors_segment t 0 (Nat.zero_le _)
  simp only [Nat.add_zero, canonicalColor_zero] at hcur
  have hnext := B.colors_segment t 1 (B.partition.gap_pos t)
  rw [canonicalColor_first_of_lt (B.peak_left_strict t ht)] at hnext
  exact ⟨hp, hL, by rw [hcur]; exact hprevcolor, by rw [hcur]; exact hnext⟩

omit [NeZero L] in
theorem isLower_point_iff (t : Fin (r + 1)) (q : Fin (B.partition.gap t)) :
    IsLower B.colors (B.partition.start t + q.val) ↔ 0 < t.val ∧ q.val = 0 := by
  constructor
  · intro hlow
    have hqzero : q.val = 0 := by
      by_contra hnot
      have hqpos : 0 < q.val := Nat.pos_of_ne_zero hnot
      have hq := q.isLt
      have hp := hlow.2.2.1
      have hn := hlow.2.2.2
      have heprev : B.partition.start t + q.val - 1 =
          B.partition.start t + (q.val - 1) := by omega
      have henext : B.partition.start t + q.val + 1 =
          B.partition.start t + (q.val + 1) := by omega
      rw [heprev, B.colors_segment t (q.val - 1) (by omega),
        B.colors_segment t q.val (by omega)] at hp
      rw [henext, B.colors_segment t (q.val + 1) (by omega),
        B.colors_segment t q.val (by omega)] at hn
      apply canonicalColor_valleyFree (B.endpointColor t.castSucc).val (B.peakColor t).val
        (B.partition.gap t) (q.val - 1) (by omega)
      have he1 : q.val - 1 + 1 = q.val := by omega
      have he2 : q.val - 1 + 2 = q.val + 1 := by omega
      change canonicalColor _ _ (q.val - 1) = canonicalColor _ _ (q.val - 1 + 1) + 1 ∧
        canonicalColor _ _ (q.val - 1 + 2) = canonicalColor _ _ (q.val - 1 + 1) + 1
      rw [he1, he2]
      exact ⟨hp, hn⟩
    refine ⟨?_, hqzero⟩
    by_contra hnot
    have he : t = 0 := by
      apply Fin.ext
      change t.val = 0
      omega
    have hs : B.partition.start t = 0 := by
      rw [he]
      exact B.partition.zero
    have hpos := hlow.1
    rw [hs, hqzero] at hpos
    omega
  · rintro ⟨ht, hq⟩
    simpa only [hq, Nat.add_zero] using B.isLower_at_start t ht

def internalEmbedding : Fin r ↪ Fin L where
  toFun t := B.partition.positionEquiv ⟨t.succ, ⟨0, B.partition.gap_pos t.succ⟩⟩
  inj' t u he := by
    have h := congrArg (fun x : Σ t : Fin (r + 1), Fin (B.partition.gap t) => x.1.val)
      (B.partition.positionEquiv.injective he)
    apply Fin.ext
    change t.val + 1 = u.val + 1 at h
    omega

omit [NeZero L] in
@[simp] theorem internalEmbedding_val (t : Fin r) :
    (B.internalEmbedding t).val = B.partition.start t.succ := by
  change (B.partition.positionEquiv ⟨t.succ, ⟨0, B.partition.gap_pos t.succ⟩⟩).val = _
  simp only [CycleBlockPartition.RootedPartition.positionEquiv_apply_val, Nat.add_zero]

omit [NeZero L] in
theorem internalEmbedding_strictMono : StrictMono B.internalEmbedding := by
  intro t u htu
  change (B.internalEmbedding t).val < (B.internalEmbedding u).val
  rw [B.internalEmbedding_val, B.internalEmbedding_val]
  apply B.partition.strictMono
  change t.val + 1 < u.val + 1
  exact Nat.add_lt_add_right htu 1

omit [NeZero L] in
theorem lowerPositions_eq :
    lowerPositions B.colors = Finset.univ.map B.internalEmbedding := by
  classical
  ext p
  simp only [mem_lowerPositions, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · intro hlow
    obtain ⟨⟨t, q⟩, he⟩ := B.partition.positionEquiv.surjective p
    have hpos : B.partition.start t + q.val = p.val := congrArg Fin.val he
    have hlow' : IsLower B.colors (B.partition.start t + q.val) := by rw [hpos]; exact hlow
    obtain ⟨ht, hq⟩ := (B.isLower_point_iff t q).mp hlow'
    let u : Fin r := ⟨t.val - 1, by have hi := t.isLt; omega⟩
    have hu : u.succ = t := by apply Fin.ext; dsimp [u]; omega
    refine ⟨u, Fin.ext ?_⟩
    rw [B.internalEmbedding_val, hu]
    omega
  · rintro ⟨t, rfl⟩
    rw [B.internalEmbedding_val]
    exact B.isLower_at_start t.succ (by simp)

omit [NeZero L] in
theorem colors_lower_card : (lowerPositions B.colors).card = r := by
  rw [B.lowerPositions_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

def toRankedWord : RankedWord K r L where
  colors := B.colors
  unitSteps := B.colors_unitSteps
  lower_card := B.colors_lower_card

omit [NeZero L] in
theorem toRankedWord_lowerPosition (t : Fin r) :
    B.toRankedWord.lowerPosition t = B.internalEmbedding t := by
  classical
  have hmem : ∀ t : Fin r, B.internalEmbedding t ∈ lowerPositions B.colors := by
    intro t
    rw [B.lowerPositions_eq]
    exact Finset.mem_map.mpr ⟨t, Finset.mem_univ t, rfl⟩
  have h := Finset.orderEmbOfFin_unique B.toRankedWord.lower_card hmem
    B.internalEmbedding_strictMono
  exact (congrFun h t).symm

theorem toRankedWord_partition : B.toRankedWord.partition = B.partition := by
  apply CycleBlockPartition.RootedPartition.ext
  intro q
  by_cases hzero : q.val = 0
  · have he : q = 0 := Fin.ext hzero
    rw [he, B.toRankedWord.partition.zero, B.partition.zero]
  · by_cases hmid : q.val < r + 1
    · let t : Fin r := ⟨q.val - 1, by omega⟩
      have he : t.succ.castSucc = q := by apply Fin.ext; dsimp [t]; omega
      rw [← he]
      change B.toRankedWord.endpoint t.succ.castSucc = _
      rw [B.toRankedWord.endpoint_internal, B.toRankedWord_lowerPosition,
        B.internalEmbedding_val]
      rfl
    · have he : q = Fin.last (r + 1) := by
        apply Fin.ext
        have hi := q.isLt
        simp only [Fin.val_last]
        omega
      rw [he, B.toRankedWord.partition.last, B.partition.last]

theorem toRankedWord_endpointColor (q : Fin (r + 2)) :
    B.toRankedWord.endpointColor q = B.endpointColor q := by
  apply Fin.ext
  change B.colors.extend (B.toRankedWord.partition.endpoint q) = _
  rw [B.toRankedWord_partition, B.colors_cut]

theorem toRankedWord_peakColor (t : Fin (r + 1)) :
    B.toRankedWord.peakColor t = B.peakColor t := by
  have hlen := B.toRankedWord.gap_eq_canonicalLength t
  rw [B.toRankedWord_partition, B.gap_eq_length,
    B.toRankedWord_endpointColor, B.toRankedWord_endpointColor] at hlen
  have hleft := B.toRankedWord.peak_left t
  have hright := B.toRankedWord.peak_right t
  rw [B.toRankedWord_endpointColor] at hleft hright
  have hBleft := B.peak_left t
  have hBright := B.peak_right t
  apply Fin.ext
  unfold length canonicalLength at hlen
  omega

omit [NeZero L] in
@[ext] theorem ext {B C : BlockList K r L}
    (hend : B.endpointColor = C.endpointColor) (hpeak : B.peakColor = C.peakColor) : B = C := by
  cases B
  cases C
  cases hend
  cases hpeak
  rfl

theorem toRankedWord_toBlockList : B.toRankedWord.toBlockList = B := by
  apply BlockList.ext
  · funext q
    exact B.toRankedWord_endpointColor q
  · funext t
    exact B.toRankedWord_peakColor t

omit [NeZero L] in
theorem colors_atMostOneLowerTurn_iff :
    AtMostOneLowerTurn B.colors.extend L ↔ r ≤ 1 := by
  rw [atMostOneLowerTurn_iff_card, B.colors_lower_card]

end BlockList

omit [NeZero L] in
/-- Every middle segment of the exterior branch is a strict lower-to-lower
block, with its two actual neighbouring lower occurrences. -/
theorem BlockList.middle_peak_gt (B : BlockList K (r + 2) L) (t : Fin (r + 1)) :
    max (B.lowerColor t.castSucc).val (B.lowerColor t.succ).val <
      (B.peakColor t.succ.castSucc).val := by
  apply max_lt
  · exact B.peak_left_strict t.succ.castSucc (by simp)
  · exact B.peak_right_strict t.succ.castSucc (by
      have hi := t.isLt
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega)

namespace RankedWord

variable (W : RankedWord K r L)

theorem toBlockList_partition : W.toBlockList.partition = W.partition := by
  apply CycleBlockPartition.RootedPartition.ext_of_gap
  intro t
  rw [W.toBlockList.gap_eq_length]
  exact (W.gap_eq_canonicalLength t).symm

theorem toBlockList_colors : W.toBlockList.colors = W.colors := by
  funext p
  apply Fin.ext
  rw [← W.toBlockList.colors.extend_fin p, ← W.colors.extend_fin p]
  by_cases hp : p.val < L
  · obtain ⟨⟨t, q⟩, he⟩ := W.toBlockList.partition.positionEquiv.surjective ⟨p.val, hp⟩
    have hpos : W.toBlockList.partition.start t + q.val = p.val := congrArg Fin.val he
    have hg : W.toBlockList.partition.gap t = W.partition.gap t := by
      rw [W.toBlockList_partition]
    have hs : W.toBlockList.partition.start t = W.partition.start t := by
      rw [W.toBlockList_partition]
    have hq : q.val ≤ W.partition.gap t := by have h := q.isLt; omega
    rw [← hpos, W.toBlockList.colors_segment t q.val (Nat.le_of_lt q.isLt)]
    rw [hs]
    exact (W.colors_eq_canonical t q.val hq).symm
  · have he : p.val = L := by have hi := p.isLt; omega
    rw [he, W.toBlockList.colors_extend L le_rfl]
    simp only [BlockList.color, dif_neg (lt_irrefl L)]
    change W.colors.extend (W.partition.endpoint (Fin.last (r + 1))) = W.colors.extend L
    rw [W.partition.last]

omit [NeZero L] in
@[ext] theorem ext {W V : RankedWord K r L} (hc : W.colors = V.colors) : W = V := by
  cases W
  cases V
  cases hc
  rfl

theorem toBlockList_toRankedWord : W.toBlockList.toRankedWord = W := by
  apply RankedWord.ext
  exact W.toBlockList_colors

omit [NeZero L] in
/-- Equal-coloured lower turns at distinct original positions remain distinct. -/
theorem lowerPosition_distinct {t u : Fin r} (h : t ≠ u) :
    W.lowerPosition t ≠ W.lowerPosition u := fun he => h (W.lowerPosition.injective he)

end RankedWord

def rankedWordEquivBlockList (K r L : ℕ) [NeZero L] :
    RankedWord K r L ≃ BlockList K r L where
  toFun := RankedWord.toBlockList
  invFun := BlockList.toRankedWord
  left_inv := RankedWord.toBlockList_toRankedWord
  right_inv := BlockList.toRankedWord_toBlockList

/-- The source places no bound or chosen decomposition on the actual word. -/
def UnitWords (K L : ℕ) := {w : Word K L // UnitSteps w.extend L}

def unitWordsEquivRanked (K L : ℕ) : UnitWords K L ≃ Σ r, RankedWord K r L where
  toFun w := ⟨(lowerPositions w.val).card, w.val, w.property, rfl⟩
  invFun q := ⟨q.2.colors, q.2.unitSteps⟩
  left_inv _ := Subtype.ext rfl
  right_inv q := by
    rcases q with ⟨r, w, hw, hcard⟩
    cases hcard
    rfl

def unitWordsEquivBlocks (K L : ℕ) [NeZero L] : UnitWords K L ≃ Σ r, BlockList K r L :=
  (unitWordsEquivRanked K L).trans
    (Equiv.sigmaCongrRight fun r => rankedWordEquivBlockList K r L)

@[simp] theorem unitWordsEquivBlocks_lower_count (w : UnitWords K L) :
    (unitWordsEquivBlocks K L w).1 = (lowerPositions w.val).card := rfl

/-- Zero or one actual lower turn: the two direct-chain alternatives. -/
def DirectCode (K L : ℕ) := Σ r : Fin 2, BlockList K r.val L

/-- At least two actual lower turns: first and last end chains and the
ordered lower-to-lower blocks between them. -/
def ExteriorCode (K L : ℕ) := Σ n : ℕ, BlockList K (n + 2) L

def blocksEquivDirectOrExterior (K L : ℕ) :
    (Σ r, BlockList K r L) ≃ DirectCode K L ⊕ ExteriorCode K L where
  toFun q := match q with
    | ⟨0, b⟩ => Sum.inl ⟨0, b⟩
    | ⟨1, b⟩ => Sum.inl ⟨1, b⟩
    | ⟨Nat.succ (Nat.succ n), b⟩ => Sum.inr ⟨n, b⟩
  invFun q := match q with
    | Sum.inl ⟨r, b⟩ => ⟨r.val, b⟩
    | Sum.inr ⟨n, b⟩ => ⟨n + 2, b⟩
  left_inv q := by
    rcases q with ⟨r, b⟩
    cases r with
    | zero => rfl
    | succ r => cases r <;> rfl
  right_inv q := by
    rcases q with (⟨⟨r, hr⟩, b⟩ | ⟨n, b⟩)
    · cases r with
      | zero => rfl
      | succ r =>
        cases r with
        | zero => rfl
        | succ r => omega
    · rfl

/-- Actual arbitrary positive-length unit words, with both cut/glue inverse
laws, split into the direct branch and the exterior-end-chain branch. -/
def unitWordsEquivDirectOrExterior (K L : ℕ) [NeZero L] :
    UnitWords K L ≃ DirectCode K L ⊕ ExteriorCode K L :=
  (unitWordsEquivBlocks K L).trans (blocksEquivDirectOrExterior K L)

/-- The length coordinate is retained when positive lengths vary. -/
def positiveUnitWordsEquivDirectOrExterior (K : ℕ) :
    (Σ L : {L : ℕ // 0 < L}, UnitWords K L.val) ≃
      (Σ L : {L : ℕ // 0 < L}, DirectCode K L.val ⊕ ExteriorCode K L.val) :=
  Equiv.sigmaCongrRight fun L => by
    letI : NeZero L.val := ⟨Nat.ne_of_gt L.property⟩
    exact unitWordsEquivDirectOrExterior K L.val

end

end GinibreProducts.Ribbon.OpenChainBlocks
