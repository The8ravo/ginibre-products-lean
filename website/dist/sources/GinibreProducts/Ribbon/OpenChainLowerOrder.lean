import GinibreProducts.Ribbon.CycleBlockPartition
import GinibreProducts.Ribbon.DirectEnumeration
import Mathlib.Data.Finset.Sort

/-!
# Actual internal lower turns of an open colour chain

The cut positions are the increasing original internal positions.  Every
interval between consecutive cuts is proved to be valley free, and its
endpoint and attained peak colours determine its complete literal colour
sequence and its length.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.OpenChainBlocks

noncomputable section

open scoped BigOperators
open ColorChain

variable {K r L : ℕ}

/-- A lower turn at an actual internal vertex, rather than at a colour class. -/
def IsLower (w : Word K L) (p : ℕ) : Prop :=
  0 < p ∧ p < L ∧ w.extend (p - 1) = w.extend p + 1 ∧
    w.extend (p + 1) = w.extend p + 1

def lowerPositions (w : Word K L) : Finset (Fin L) := by
  classical
  exact Finset.univ.filter (fun p => IsLower w p.val)

@[simp] theorem mem_lowerPositions (w : Word K L) (p : Fin L) :
    p ∈ lowerPositions w ↔ IsLower w p.val := by
  classical
  simp only [lowerPositions, Finset.mem_filter, Finset.mem_univ, true_and]

/-- An actual bounded unit word with its number of internal lower occurrences. -/
structure RankedWord (K r L : ℕ) where
  colors : Word K L
  unitSteps : UnitSteps colors.extend L
  lower_card : (lowerPositions colors).card = r

/-- Consecutive open blocks.  Only the two exterior endpoints may fail to be
strictly below their adjacent peak.  All intervals retain positive length. -/
structure BlockList (K r L : ℕ) where
  endpointColor : Fin (r + 2) → Fin (K + 1)
  peakColor : Fin (r + 1) → Fin (K + 1)
  peak_left : ∀ t, (endpointColor t.castSucc).val ≤ (peakColor t).val
  peak_right : ∀ t, (endpointColor t.succ).val ≤ (peakColor t).val
  peak_left_strict : ∀ t, 0 < t.val →
    (endpointColor t.castSucc).val < (peakColor t).val
  peak_right_strict : ∀ t, t.val < r →
    (endpointColor t.succ).val < (peakColor t).val
  length_pos : ∀ t, 0 < canonicalLength (endpointColor t.castSucc).val
    (endpointColor t.succ).val (peakColor t).val
  length_sum : (∑ t : Fin (r + 1), canonicalLength (endpointColor t.castSucc).val
    (endpointColor t.succ).val (peakColor t).val) = L

namespace RankedWord

variable [NeZero L] (W : RankedWord K r L)

def lowerPosition : Fin r ↪o Fin L :=
  (lowerPositions W.colors).orderEmbOfFin W.lower_card

omit [NeZero L] in
theorem lowerPosition_mem (t : Fin r) :
    W.lowerPosition t ∈ lowerPositions W.colors :=
  Finset.orderEmbOfFin_mem _ _ t

omit [NeZero L] in
theorem lowerPosition_isLower (t : Fin r) :
    IsLower W.colors (W.lowerPosition t).val :=
  (mem_lowerPositions _ _).mp (W.lowerPosition_mem t)

/-- Include both retained endpoints around the ranked internal turns. -/
def endpoint (q : Fin (r + 2)) : ℕ :=
  if hzero : q.val = 0 then 0 else
    if hmid : q.val < r + 1 then
      (W.lowerPosition ⟨q.val - 1, by omega⟩).val
    else L

omit [NeZero L] in
@[simp] theorem endpoint_zero : W.endpoint 0 = 0 := by
  simp [endpoint]

omit [NeZero L] in
@[simp] theorem endpoint_internal (t : Fin r) :
    W.endpoint t.succ.castSucc = (W.lowerPosition t).val := by
  have hz : t.succ.castSucc.val ≠ 0 := by simp
  have hm : t.succ.castSucc.val < r + 1 := by
    have ht := t.isLt
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  unfold endpoint
  rw [dif_neg hz, dif_pos hm]
  have he : (⟨(t.val + 1) - 1, by have ht := t.isLt; omega⟩ : Fin r) = t := by
    apply Fin.ext
    change (t.val + 1) - 1 = t.val
    omega
  exact congrArg (fun u : Fin r => (W.lowerPosition u).val) he

omit [NeZero L] in
@[simp] theorem endpoint_last : W.endpoint (Fin.last (r + 1)) = L := by
  unfold endpoint
  rw [dif_neg (by simp), dif_neg (by simp)]

theorem endpoint_strictMono : StrictMono W.endpoint := by
  intro a b hab
  have hav : a.val < b.val := hab
  have hbr := b.isLt
  have hbzero : b.val ≠ 0 := by omega
  have ha : a.val < r + 1 := by omega
  by_cases hazero : a.val = 0
  · simp only [endpoint, dif_pos hazero, dif_neg hbzero]
    by_cases hb : b.val < r + 1
    · rw [dif_pos hb]
      exact (W.lowerPosition_isLower ⟨b.val - 1, by omega⟩).1
    · rw [dif_neg hb]
      exact Nat.pos_of_ne_zero (NeZero.ne L)
  · simp only [endpoint, dif_neg hazero, dif_pos ha, dif_neg hbzero]
    by_cases hb : b.val < r + 1
    · rw [dif_pos hb]
      exact W.lowerPosition.strictMono
        (show (⟨a.val - 1, by omega⟩ : Fin r) < ⟨b.val - 1, by omega⟩ by
          change a.val - 1 < b.val - 1
          omega)
    · rw [dif_neg hb]
      exact (W.lowerPosition ⟨a.val - 1, by omega⟩).isLt

def partition : CycleBlockPartition.RootedPartition (r + 1) L where
  endpoint := W.endpoint
  strictMono := W.endpoint_strictMono
  zero := W.endpoint_zero
  last := W.endpoint_last

theorem endpoint_le (q : Fin (r + 2)) : W.partition.endpoint q ≤ L := by
  have h := W.partition.strictMono.monotone (Fin.le_last q)
  exact h.trans_eq W.partition.last

theorem isLower_internal (t : Fin r) :
    IsLower W.colors (W.partition.endpoint t.succ.castSucc) := by
  change IsLower W.colors (W.endpoint t.succ.castSucc)
  rw [W.endpoint_internal]
  exact W.lowerPosition_isLower t

theorem isLower_cut (q : Fin (r + 2)) (hzero : 0 < q.val)
    (hlast : q.val < r + 1) : IsLower W.colors (W.partition.endpoint q) := by
  let t : Fin r := ⟨q.val - 1, by omega⟩
  have he : t.succ.castSucc = q := by
    apply Fin.ext
    dsimp [t]
    omega
  rw [← he]
  exact W.isLower_internal t

theorem noLower_between (t : Fin (r + 1)) (q : ℕ)
    (hstart : W.partition.start t < q) (hend : q < W.partition.stop t) :
    ¬ IsLower W.colors q := by
  classical
  intro hlow
  have hq : q < L := hlow.2.1
  let z : lowerPositions W.colors :=
    ⟨⟨q, hq⟩, (mem_lowerPositions W.colors ⟨q, hq⟩).mpr hlow⟩
  obtain ⟨u, hu⟩ := ((lowerPositions W.colors).orderIsoOfFin W.lower_card).surjective z
  have hpos : (W.lowerPosition u).val = q :=
    congrArg (fun a : lowerPositions W.colors => a.val.val) hu
  have hcut : W.partition.endpoint u.succ.castSucc = q :=
    (W.endpoint_internal u).trans hpos
  have hlo : t.castSucc < u.succ.castSucc :=
    W.partition.strictMono.lt_iff_lt.mp (by rw [hcut]; exact hstart)
  have hhi : u.succ.castSucc < t.succ :=
    W.partition.strictMono.lt_iff_lt.mp (by rw [hcut]; exact hend)
  change t.val < u.val + 1 at hlo
  change u.val + 1 < t.val + 1 at hhi
  omega

def segmentColor (t : Fin (r + 1)) (q : ℕ) : ℕ :=
  W.colors.extend (W.partition.start t + q)

theorem segment_unitSteps (t : Fin (r + 1)) :
    UnitSteps (W.segmentColor t) (W.partition.gap t) := by
  apply W.unitSteps.segment
  exact (W.partition.start_add_gap t).le.trans (W.partition.stop_le_L t)

theorem segment_valleyFree (t : Fin (r + 1)) :
    ValleyFree (W.segmentColor t) (W.partition.gap t) := by
  intro q hq hturn
  have hgap := W.partition.start_add_gap t
  have hstop := W.partition.stop_le_L t
  apply W.noLower_between t (W.partition.start t + q + 1) (by omega) (by omega)
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have he : W.partition.start t + q + 1 - 1 = W.partition.start t + q := by omega
    rw [he]
    simpa only [segmentColor, Nat.add_assoc] using hturn.1
  · simpa only [segmentColor, Nat.add_assoc] using hturn.2

def peakNat (t : Fin (r + 1)) : ℕ :=
  Classical.choose (exists_peak_color (W.segment_unitSteps t) (W.segment_valleyFree t))

theorem hasPeakColor (t : Fin (r + 1)) :
    HasPeakColor (W.segmentColor t) (W.partition.gap t) (W.peakNat t) :=
  Classical.choose_spec (exists_peak_color (W.segment_unitSteps t) (W.segment_valleyFree t))

def endpointColor (q : Fin (r + 2)) : Fin (K + 1) :=
  ⟨W.colors.extend (W.partition.endpoint q),
    Nat.lt_succ_of_le (W.colors.extend_bounded _ (W.endpoint_le q))⟩

def peakColor (t : Fin (r + 1)) : Fin (K + 1) :=
  ⟨W.peakNat t, by
    obtain ⟨⟨q, hq, he⟩, _⟩ := W.hasPeakColor t
    have hb := W.colors.extend_bounded (W.partition.start t + q) (by
      have hg := W.partition.start_add_gap t
      have hs := W.partition.stop_le_L t
      omega)
    dsimp [segmentColor] at he
    omega⟩

theorem peak_left (t : Fin (r + 1)) :
    (W.endpointColor t.castSucc).val ≤ (W.peakColor t).val := by
  have h := (W.hasPeakColor t).2 0 (Nat.zero_le _)
  simpa only [segmentColor, endpointColor, peakColor, Nat.add_zero,
    CycleBlockPartition.RootedPartition.start] using h

theorem peak_right (t : Fin (r + 1)) :
    (W.endpointColor t.succ).val ≤ (W.peakColor t).val := by
  have h := (W.hasPeakColor t).2 (W.partition.gap t) le_rfl
  simpa only [segmentColor, endpointColor, peakColor, W.partition.start_add_gap,
    CycleBlockPartition.RootedPartition.stop] using h

theorem peak_left_strict (t : Fin (r + 1)) (ht : 0 < t.val) :
    (W.endpointColor t.castSucc).val < (W.peakColor t).val := by
  have hlow := W.isLower_cut t.castSucc ht t.isLt
  have hnext := hlow.2.2.2
  have hbound := (W.hasPeakColor t).2 1 (W.partition.gap_pos t)
  change W.colors.extend (W.partition.start t) < W.peakNat t
  change W.colors.extend (W.partition.start t + 1) =
    W.colors.extend (W.partition.start t) + 1 at hnext
  dsimp [segmentColor] at hbound
  omega

theorem peak_right_strict (t : Fin (r + 1)) (ht : t.val < r) :
    (W.endpointColor t.succ).val < (W.peakColor t).val := by
  have hlow := W.isLower_cut t.succ (by simp) (by simp only [Fin.val_succ]; omega)
  have hprev := hlow.2.2.1
  have hbound := (W.hasPeakColor t).2 (W.partition.gap t - 1) (Nat.sub_le _ _)
  have he : W.partition.start t + (W.partition.gap t - 1) =
      W.partition.stop t - 1 := by
    have hg := W.partition.start_add_gap t
    have hp := W.partition.gap_pos t
    omega
  dsimp [segmentColor] at hbound
  rw [he] at hbound
  change W.colors.extend (W.partition.stop t) < W.peakNat t
  change W.colors.extend (W.partition.stop t - 1) =
    W.colors.extend (W.partition.stop t) + 1 at hprev
  omega

theorem gap_eq_canonicalLength (t : Fin (r + 1)) :
    W.partition.gap t = canonicalLength (W.endpointColor t.castSucc).val
      (W.endpointColor t.succ).val (W.peakColor t).val := by
  have h := length_identity_of_peak_color (W.segment_unitSteps t)
    (W.segment_valleyFree t) (W.hasPeakColor t)
  dsimp [segmentColor] at h
  simp only [W.partition.start_add_gap t] at h
  change W.partition.gap t = 2 * W.peakNat t -
    W.colors.extend (W.partition.start t) - W.colors.extend (W.partition.stop t)
  omega

theorem colors_eq_canonical (t : Fin (r + 1)) (q : ℕ)
    (hq : q ≤ W.partition.gap t) :
    W.colors.extend (W.partition.start t + q) =
      canonicalColor (W.endpointColor t.castSucc).val (W.peakColor t).val q := by
  simpa only [segmentColor, endpointColor, peakColor, canonicalColor, Nat.add_zero,
    CycleBlockPartition.RootedPartition.start] using
    color_eq_canonical (W.segment_unitSteps t) (W.segment_valleyFree t)
      (W.hasPeakColor t) hq

def toBlockList : BlockList K r L where
  endpointColor := W.endpointColor
  peakColor := W.peakColor
  peak_left := W.peak_left
  peak_right := W.peak_right
  peak_left_strict := W.peak_left_strict
  peak_right_strict := W.peak_right_strict
  length_pos t := by rw [← W.gap_eq_canonicalLength]; exact W.partition.gap_pos t
  length_sum := by
    have h := W.partition.sum_gap
    simpa only [W.gap_eq_canonicalLength] using h

end RankedWord

end

end GinibreProducts.Ribbon.OpenChainBlocks
