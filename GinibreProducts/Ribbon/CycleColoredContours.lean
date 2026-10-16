import GinibreProducts.Ribbon.CycleClosure
import GinibreProducts.Ribbon.CycleColorBlocks
import GinibreProducts.Ribbon.CornerFactors
import GinibreProducts.Ribbon.StartPresentation
import GinibreProducts.Ribbon.BoundaryExpansionLetters
import GinibreProducts.Ribbon.BoundaryCornerSeries

/-!
# Independent colored contours on a literal cycle

The height word lives on all original cycle positions. Both strip sides
use that same word, with an independent contour and size at every side
occurrence. The boundary phase and its seams follow from unit height
steps and the actual residual lengths of those contours.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.CycleColoredContours
noncomputable section

open Series.TreeContour

/-- Exactly the literal bounded cyclic word and its unit-step condition. -/
structure HeightWord (K N : ℕ) where
  length_pos : 0 < N
  colors : ZMod N → Fin (K + 1)
  unitSteps : CycleColorBlocks.CyclicUnitSteps colors

abbrev Coordinate (N : ℕ) := Fin N × Bool

namespace HeightWord

variable {K N : ℕ} (W : HeightWord K N)

def next (i : Fin N) : Fin N := CycleFlagCoordinates.next W.length_pos i

def prev (i : Fin N) : Fin N := CycleFlagCoordinates.prev W.length_pos i

@[simp] theorem next_prev (i : Fin N) : W.next (W.prev i) = i :=
  CycleClosure.next_prev W.length_pos i

@[simp] theorem prev_next (i : Fin N) : W.prev (W.next i) = i :=
  CycleClosure.prev_next W.length_pos i

def position (_W : HeightWord K N) (i : Fin N) : ZMod N := (i.val : ZMod N)

theorem position_next (i : Fin N) : W.position (W.next i) = W.position i + 1 := by
  by_cases hi : i.val + 1 < N
  · change ((CycleFlagCoordinates.next W.length_pos i).val : ZMod N) = _
    simp only [CycleFlagCoordinates.next, dif_pos hi]
    simp only [position, Nat.cast_add, Nat.cast_one]
  · have he : i.val + 1 = N := by omega
    change ((CycleFlagCoordinates.next W.length_pos i).val : ZMod N) = _
    simp only [CycleFlagCoordinates.next, dif_neg hi, Nat.cast_zero]
    change (0 : ZMod N) = (i.val : ZMod N) + 1
    rw [← Nat.cast_one, ← Nat.cast_add, he, ZMod.natCast_self]

theorem position_prev (i : Fin N) : W.position (W.prev i) = W.position i - 1 := by
  have h := W.position_next (W.prev i)
  rw [W.next_prev] at h
  exact (eq_sub_iff_add_eq.mpr h.symm)

def level (i : Fin N) : Fin (K + 1) := W.colors (W.position i)

theorem unitSteps_fin (i : Fin N) :
    (W.level (W.next i)).val = (W.level i).val + 1 ∨
      (W.level i).val = (W.level (W.next i)).val + 1 := by
  have h := W.unitSteps (W.position i)
  simpa only [level, W.position_next] using h

def down (i : Fin N) : Bool := decide ((W.level (W.next i)).val < (W.level i).val)

theorem down_eq_false_iff (i : Fin N) : W.down i = false ↔
    (W.level (W.next i)).val = (W.level i).val + 1 := by
  have h := W.unitSteps_fin i
  simp only [down, decide_eq_false_iff_not]
  omega

theorem down_eq_true_iff (i : Fin N) : W.down i = true ↔
    (W.level i).val = (W.level (W.next i)).val + 1 := by
  have h := W.unitSteps_fin i
  simp only [down, decide_eq_true_eq]
  omega

def edgeColor (i : Fin N) : Fin K :=
  ⟨min (W.level i).val (W.level (W.next i)).val, by
    have h := W.unitSteps_fin i
    have hleft := Nat.min_le_left (W.level i).val (W.level (W.next i)).val
    have hright := Nat.min_le_right (W.level i).val (W.level (W.next i)).val
    have hi := (W.level i).isLt
    have hn := (W.level (W.next i)).isLt
    omega⟩

@[simp] theorem edgeColor_val (i : Fin N) :
    (W.edgeColor i).val = min (W.level i).val (W.level (W.next i)).val := rfl

theorem edgeColor_up (i : Fin N) (h : W.down i = false) :
    (W.edgeColor i).val = (W.level i).val := by
  have hu := (W.down_eq_false_iff i).mp h
  exact Nat.min_eq_left (by omega)

theorem edgeColor_down (i : Fin N) (h : W.down i = true) :
    (W.edgeColor i).val = (W.level i).val - 1 := by
  have hd := (W.down_eq_true_iff i).mp h
  change min (W.level i).val (W.level (W.next i)).val = _
  rw [Nat.min_eq_right (by omega)]
  omega

/-- The neighboring original edge directions classify the actual passage. -/
def passage (i : Fin N) : CornerFactors.Passage :=
  if W.down (W.prev i) then
    if W.down i then .monotone else .lower
  else if W.down i then .upper else .monotone

def corner (i : Fin N) : CornerFactors.Corner := ⟨(W.level i).val, W.passage i⟩

theorem passage_lower_iff (i : Fin N) : W.passage i = .lower ↔
    W.down (W.prev i) = true ∧ W.down i = false := by
  cases hin : W.down (W.prev i) <;> cases hout : W.down i <;>
    simp [passage, hin, hout]

theorem passage_upper_iff (i : Fin N) : W.passage i = .upper ↔
    W.down (W.prev i) = false ∧ W.down i = true := by
  cases hin : W.down (W.prev i) <;> cases hout : W.down i <;>
    simp [passage, hin, hout]

theorem corner_admissible (i : Fin N) : CornerFactors.Admissible K (W.corner i) := by
  have hp := W.unitSteps_fin (W.prev i)
  rw [W.next_prev] at hp
  have hn := W.unitSteps_fin i
  have hb := (W.level i).isLt
  have hbp := (W.level (W.prev i)).isLt
  have hbn := (W.level (W.next i)).isLt
  cases hin : W.down (W.prev i) <;> cases hout : W.down i
  all_goals
    simp only [corner, passage, hin, hout, Bool.false_eq_true, ↓reduceIte,
      CornerFactors.Admissible]
    first
    | have hp' := (W.down_eq_false_iff (W.prev i)).mp hin
      rw [W.next_prev] at hp'
      have hn' := (W.down_eq_false_iff i).mp hout
      omega
    | have hp' := (W.down_eq_false_iff (W.prev i)).mp hin
      rw [W.next_prev] at hp'
      have hn' := (W.down_eq_true_iff i).mp hout
      omega
    | have hp' := (W.down_eq_true_iff (W.prev i)).mp hin
      rw [W.next_prev] at hp'
      have hn' := (W.down_eq_false_iff i).mp hout
      omega
    | have hp' := (W.down_eq_true_iff (W.prev i)).mp hin
      rw [W.next_prev] at hp'
      have hn' := (W.down_eq_true_iff i).mp hout
      omega

variable [NeZero K]

def incomingPhase (i : Fin N) : ZMod (2 * K) :=
  if W.down (W.prev i) then -((W.level i).val : ZMod (2 * K))
  else ((W.level i).val : ZMod (2 * K))

def terminalPhase (i : Fin N) : ZMod (2 * K) :=
  if W.down i then -((W.level i).val : ZMod (2 * K))
  else ((W.level i).val : ZMod (2 * K))

theorem incomingPhase_lower (i : Fin N) (h : W.passage i = .lower) :
    W.incomingPhase i = ((2 * K - (W.level i).val : ℕ) : ZMod (2 * K)) := by
  have hd := ((W.passage_lower_iff i).mp h).1
  have hi : (W.level i).val ≤ 2 * K := by
    have hi := (W.level i).isLt
    have hK := NeZero.pos K
    omega
  simp only [incomingPhase, hd, ↓reduceIte]
  rw [Nat.cast_sub hi, ZMod.natCast_self, zero_sub]

omit [NeZero K] in
theorem incomingPhase_upper (i : Fin N) (h : W.passage i = .upper) :
    W.incomingPhase i = ((W.level i).val : ZMod (2 * K)) := by
  have hd := ((W.passage_upper_iff i).mp h).1
  simp only [incomingPhase, hd, Bool.false_eq_true, ↓reduceIte]

/-- Here `m` counts the freely inserted whole periods. An upper passage
has one additional fixed peak, including an upper terminal corner. -/
def residualLength (i : Fin N) (m : ℕ) : ℕ :=
  match W.passage i with
  | .monotone => 2 * K * m
  | .lower => 2 * (W.level i).val + 2 * K * m
  | .upper => 2 * (K - (W.level i).val) + 2 * K * m

def peaks (i : Fin N) (m : ℕ) : ℕ :=
  match W.passage i with
  | .upper => m + 1
  | _ => m

omit [NeZero K] in
@[simp] theorem residualLength_lower (i : Fin N) (m : ℕ)
    (h : W.passage i = .lower) :
    W.residualLength i m = 2 * (W.level i).val + 2 * K * m := by
  rw [residualLength, h]

omit [NeZero K] in
@[simp] theorem residualLength_upper (i : Fin N) (m : ℕ)
    (h : W.passage i = .upper) :
    W.residualLength i m = 2 * (K - (W.level i).val) + 2 * K * m := by
  rw [residualLength, h]

omit [NeZero K] in
@[simp] theorem residualLength_monotone (i : Fin N) (m : ℕ)
    (h : W.passage i = .monotone) : W.residualLength i m = 2 * K * m := by
  rw [residualLength, h]

omit [NeZero K] in
@[simp] theorem peaks_upper (i : Fin N) (m : ℕ) (h : W.passage i = .upper) :
    W.peaks i m = m + 1 := by rw [peaks, h]

omit [NeZero K] in
private theorem cast_period (m : ℕ) : ((2 * K * m : ℕ) : ZMod (2 * K)) = 0 := by
  rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]

omit [NeZero K] in
private theorem cast_upper_residual (i : Fin N) (m : ℕ) :
    ((2 * (K - (W.level i).val) + 2 * K * m : ℕ) : ZMod (2 * K)) =
      -((2 * (W.level i).val : ℕ) : ZMod (2 * K)) := by
  have hi : (W.level i).val ≤ K := Nat.le_of_lt_succ (W.level i).isLt
  have hle : 2 * (W.level i).val ≤ 2 * K := Nat.mul_le_mul_left 2 hi
  rw [Nat.cast_add, cast_period, add_zero, Nat.mul_sub_left_distrib,
    Nat.cast_sub hle, ZMod.natCast_self, zero_sub]

omit [NeZero K] in
theorem incomingPhase_add_residualLength (i : Fin N) (m : ℕ) :
    W.incomingPhase i + (W.residualLength i m : ZMod (2 * K)) =
      W.terminalPhase i := by
  cases hin : W.down (W.prev i) <;> cases hout : W.down i
  all_goals
    simp only [incomingPhase, terminalPhase, residualLength, passage,
      hin, hout, Bool.false_eq_true, ↓reduceIte]
  · rw [cast_period, add_zero]
  · rw [W.cast_upper_residual]
    push_cast
    ring
  · rw [Nat.cast_add, cast_period, add_zero]
    push_cast
    ring
  · rw [cast_period, add_zero]

omit [NeZero K] in
theorem incomingPhase_next (i : Fin N) :
    W.incomingPhase (W.next i) = W.terminalPhase i + 1 := by
  simp only [incomingPhase, W.prev_next]
  cases h : W.down i
  · have hu := (W.down_eq_false_iff i).mp h
    simp only [terminalPhase, h, Bool.false_eq_true, ↓reduceIte]
    rw [hu, Nat.cast_add, Nat.cast_one]
  · have hd := (W.down_eq_true_iff i).mp h
    simp only [terminalPhase, h, ↓reduceIte]
    rw [hd, Nat.cast_add, Nat.cast_one]
    abel

private theorem ginibreLetter_up (i : ℕ) (hi : i < K) :
    ginibreLetter K (i : ZMod (2 * K)) = (⟨i, hi⟩, false) := by
  have hi' : i < 2 * K := by omega
  simp only [ginibreLetter, ZMod.val_natCast_of_lt hi', dif_pos hi]

private theorem ginibreLetter_down (i : ℕ) (hi0 : 0 < i) (hiK : i ≤ K) :
    ginibreLetter K (-(i : ZMod (2 * K))) =
      (⟨i - 1, by omega⟩, true) := by
  have hle : i ≤ 2 * K := by omega
  have hc : -(i : ZMod (2 * K)) = ((2 * K - i : ℕ) : ZMod (2 * K)) := by
    rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub]
  have hlt : 2 * K - i < 2 * K := by omega
  have hn : ¬ 2 * K - i < K := by omega
  rw [hc]
  simp only [ginibreLetter, ZMod.val_natCast_of_lt hlt, dif_neg hn]
  apply Prod.ext
  · apply Fin.ext
    change 2 * K - 1 - (2 * K - i) = i - 1
    omega
  · rfl

theorem terminalPhase_letter (i : Fin N) :
    ginibreLetter K (W.terminalPhase i) = (W.edgeColor i, W.down i) := by
  cases h : W.down i
  · have hu := (W.down_eq_false_iff i).mp h
    have hn := (W.level (W.next i)).isLt
    have hi : (W.level i).val < K := by omega
    simp only [terminalPhase, h, Bool.false_eq_true, ↓reduceIte]
    rw [ginibreLetter_up (W.level i).val hi]
    apply Prod.ext
    · apply Fin.ext
      exact (W.edgeColor_up i h).symm
    · rfl
  · have hd := (W.down_eq_true_iff i).mp h
    have hi0 : 0 < (W.level i).val := by omega
    have hiK : (W.level i).val ≤ K := Nat.le_of_lt_succ (W.level i).isLt
    simp only [terminalPhase, h, ↓reduceIte]
    rw [ginibreLetter_down (W.level i).val hi0 hiK]
    apply Prod.ext
    · apply Fin.ext
      exact (W.edgeColor_down i h).symm
    · rfl

/-- Every original side occurrence has its own contour and its own size. -/
def IndependentContours (m : Coordinate N → ℕ) : Type :=
  ∀ a : Coordinate N,
    PartialGinibreContour K (W.incomingPhase a.1) (W.residualLength a.1 (m a))

def lowerContour (i : Fin N) (m : ℕ)
    (T : PartialGinibreContour K (W.incomingPhase i) (W.residualLength i m))
    (h : W.passage i = .lower) : LowerPartialContour K (W.level i).val m := by
  have hp := W.incomingPhase_lower i h
  have hL := W.residualLength_lower i m h
  change PartialGinibreContour K _ _
  rw [← hp, ← hL]
  exact T

def upperContour (i : Fin N) (m : ℕ)
    (T : PartialGinibreContour K (W.incomingPhase i) (W.residualLength i m))
    (h : W.passage i = .upper) : UpperPartialContour K (W.level i).val m := by
  have hp := W.incomingPhase_upper i h
  have hL := W.residualLength_upper i m h
  change PartialGinibreContour K _ _
  rw [← hp, ← hL]
  exact T

/-- An upper carrier is graded by its real fixed peak in addition to `m`. -/
def upperAtPeaks (i : Fin N) (m : ℕ)
    (T : PartialGinibreContour K (W.incomingPhase i) (W.residualLength i m))
    (h : W.passage i = .upper) : UpperPartialAtPeaks K (W.level i).val (W.peaks i m) := by
  rw [W.peaks_upper i m h]
  exact W.upperContour i m T h

/-- The literal independent contour is exactly the corresponding row of
the corner table, with the upper row graded by all its peak occurrences. -/
def cornerContourEquiv (i : Fin N) (m : ℕ) :
    PartialGinibreContour K (W.incomingPhase i) (W.residualLength i m) ≃
      CornerContourAtPeaks K (W.incomingPhase i) (W.corner i) (W.peaks i m) := by
  cases h : W.passage i with
  | monotone =>
      simp only [CornerContourAtPeaks, corner, residualLength, peaks, h]
      exact Equiv.refl _
  | lower =>
      simp only [CornerContourAtPeaks, corner, residualLength, peaks, h]
      rw [W.incomingPhase_lower i h]
  | upper =>
      simp only [CornerContourAtPeaks, corner, residualLength, peaks, h,
        UpperPartialAtPeaks]
      rw [W.incomingPhase_upper i h]

def independentCornerContoursEquiv (m : Coordinate N → ℕ) :
    W.IndependentContours m ≃
      (∀ a : Coordinate N, CornerContourAtPeaks K (W.incomingPhase a.1)
        (W.corner a.1) (W.peaks a.1 (m a))) :=
  Equiv.piCongrRight (fun a => W.cornerContourEquiv a.1 (m a))

/-- These are literal peak occurrences. At upper level `K`, the separate
terminal summand has position `length`, including when the contour is empty. -/
def PeakMarks (i : Fin N) (m : ℕ) : Type :=
  match W.passage i with
  | .monotone => FullColorKMark K (W.incomingPhase i) m
  | .lower => PartialColorKMark K ((2 * K - (W.level i).val : ℕ) : ZMod (2 * K))
      (2 * (W.level i).val + 2 * K * m)
  | .upper => UpperPartialCorner K (W.level i).val m

instance peakMarksFintype (i : Fin N) (m : ℕ) : Fintype (W.PeakMarks i m) := by
  cases h : W.passage i <;> simp only [PeakMarks, h] <;> infer_instance

/-- The upper `+1` counts an actual occurrence, rather than a formal label. -/
theorem card_peakMarks (i : Fin N) (m : ℕ)
    (T : PartialGinibreContour K (W.incomingPhase i) (W.residualLength i m)) :
    Fintype.card (W.PeakMarks i m) = W.peaks i m := by
  cases h : W.passage i with
  | monotone =>
      simp only [PeakMarks, peaks, h]
      exact card_fullColorKMark K (W.incomingPhase i) m
  | lower =>
      have hi := W.corner_admissible i
      simp only [corner, h, CornerFactors.Admissible] at hi
      simp only [PeakMarks, peaks, h]
      exact card_lowerPartialContour_marks K (W.level i).val m hi
        (W.lowerContour i m T h)
  | upper =>
      have hi := W.corner_admissible i
      simp only [corner, h, CornerFactors.Admissible] at hi
      simp only [PeakMarks, peaks, h]
      exact card_upperPartialContour_marks K (W.level i).val m hi.1 hi.2
        (W.upperContour i m T h)

def orientation (τ : Bool) : FaceOrientation (CycleClosure.cycleMap W.length_pos τ) :=
  CycleClosure.cycleOrientation W.length_pos τ false (fun _ => rfl)

def startEquiv (τ : Bool) : Coordinate N ≃ (W.orientation τ).StartFlag :=
  CycleClosure.cycleStartFlagEquiv W.length_pos τ false (fun _ => rfl)

def rawColoring (τ : Bool) : RawEndpointColoring (CycleClosure.cycleMap W.length_pos τ) :=
  CycleClosure.cycleRawColoring W.length_pos τ W.down

def vertexLevel (τ : Bool) : (CycleClosure.cycleMap W.length_pos τ).Vertex → Fin (K + 1) :=
  fun v => W.level (CycleClosure.cycleVertexEquiv W.length_pos τ v)

omit [NeZero K] in
@[simp] theorem vertexLevel_flag (τ : Bool) (i : Fin N) (b s : Bool) :
    W.vertexLevel τ (Quotient.mk _ (i, b, s)) = W.level i := rfl

omit [NeZero K] in
@[simp] theorem vertexLevel_startEquiv (τ : Bool) (a : Coordinate N) :
    W.vertexLevel τ (Quotient.mk _ (W.startEquiv τ a).val) = W.level a.1 := rfl

omit [NeZero K] in
theorem vertexLevel_r0_startEquiv (τ : Bool) (a : Coordinate N) :
    W.vertexLevel τ (Quotient.mk _
      ((CycleClosure.cycleMap W.length_pos τ).r0 (W.startEquiv τ a).val)) =
      W.level (W.next a.1) := by
  change W.vertexLevel τ (Quotient.mk _
    ((CycleClosure.cycleMap W.length_pos τ).r0 (a.1, a.2 && false, a.2))) = _
  simp only [Bool.and_false]
  rw [CycleClosure.cycleMap_r0]
  rfl

omit [NeZero K] in
theorem vertexLevel_unit (τ : Bool) (f : CycleFlagCoordinates.Flag N) :
    (W.vertexLevel τ (Quotient.mk _ f)).val + 1 =
        (W.vertexLevel τ (Quotient.mk _ ((CycleClosure.cycleMap W.length_pos τ).r0 f))).val ∨
      (W.vertexLevel τ
        (Quotient.mk _ ((CycleClosure.cycleMap W.length_pos τ).r0 f))).val + 1 =
        (W.vertexLevel τ (Quotient.mk _ f)).val := by
  rcases f with ⟨i, b, s⟩
  rw [CycleClosure.cycleMap_r0]
  cases b
  · change (W.level i).val + 1 = (W.level (W.next i)).val ∨
      (W.level (W.next i)).val + 1 = (W.level i).val
    exact (W.unitSteps_fin i).elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
  · change (W.level i).val + 1 = (W.level (W.prev i)).val ∨
      (W.level (W.prev i)).val + 1 = (W.level i).val
    have h := W.unitSteps_fin (W.prev i)
    rw [W.next_prev] at h
    exact h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)

omit [NeZero K] in
/-- The concrete raw signs come from the actual lower and higher endpoints. -/
theorem rawColoring_eq_level (τ : Bool) (f : CycleFlagCoordinates.Flag N) :
    (W.rawColoring τ).raw f =
      decide ((W.vertexLevel τ
        (Quotient.mk _ ((CycleClosure.cycleMap W.length_pos τ).r0 f))).val <
        (W.vertexLevel τ (Quotient.mk _ f)).val) := by
  rcases f with ⟨i, b, s⟩
  rw [CycleClosure.cycleMap_r0]
  cases b
  · rfl
  · change (!(W.down (W.prev i))) = decide ((W.level (W.prev i)).val < (W.level i).val)
    cases h : W.down (W.prev i)
    · have hu := (W.down_eq_false_iff (W.prev i)).mp h
      rw [W.next_prev] at hu
      symm
      simp only [Bool.not_false, decide_eq_true_eq]
      omega
    · have hd := (W.down_eq_true_iff (W.prev i)).mp h
      rw [W.next_prev] at hd
      symm
      simp only [Bool.not_true, decide_eq_false_iff_not]
      omega

def corePairing (τ : Bool) : SignedPairing (W.orientation τ).StartFlag :=
  (W.orientation τ).startPairing (W.rawColoring τ)

def corePresentation (τ : Bool) :
    FlagIso (CycleClosure.cycleMap W.length_pos τ)
      ((W.corePairing τ).flagMap (W.orientation τ).boundaryStep) :=
  (W.orientation τ).startPairingFlagIso (W.rawColoring τ)

omit [NeZero K] in
@[simp] theorem corePairing_transpose (τ : Bool) (a : Coordinate N) :
    (W.corePairing τ).transpose (W.startEquiv τ a) = W.down a.1 := by
  rw [corePairing, FaceOrientation.startPairing_transpose]
  change (CycleClosure.cycleRawColoring W.length_pos τ W.down).raw
    (a.1, a.2 && false, a.2) = _
  simp only [Bool.and_false, CycleClosure.cycleRawColoring_forward]

omit [NeZero K] in
@[simp] theorem corePairing_partner (τ : Bool) (a : Coordinate N) :
    (W.corePairing τ).partner (W.startEquiv τ a) =
      W.startEquiv τ (a.1, !a.2) := by
  apply Subtype.ext
  rw [corePairing, FaceOrientation.startPairing_partner_val]
  change InvolutionPairColoring.start
    (CycleClosure.cycleMap W.length_pos τ).r0 (W.orientation τ).endpoint
    ((CycleClosure.cycleMap W.length_pos τ).r2 (a.1, a.2 && false, a.2)) =
      (a.1, (!a.2) && false, !a.2)
  simp only [Bool.and_false]
  rcases a with ⟨i, s⟩
  cases s <;> rfl

omit [NeZero K] in
theorem boundaryStep_startEquiv (τ : Bool) (a : Coordinate N) :
    (W.orientation τ).boundaryStep (W.startEquiv τ a) =
      W.startEquiv τ (CycleOrientationCoordinates.forward W.length_pos τ a) :=
  CycleClosure.cycleStartFlagEquiv_boundaryStep_forward W.length_pos τ (fun _ => rfl) a

def coreColor (τ : Bool) (a : (W.orientation τ).StartFlag) : Fin K :=
  W.edgeColor ((W.startEquiv τ).symm a).1

omit [NeZero K] in
theorem coreColor_min_vertexLevels (τ : Bool) (a : (W.orientation τ).StartFlag) :
    (W.coreColor τ a).val =
      min (W.vertexLevel τ (Quotient.mk _ a.val)).val
        (W.vertexLevel τ (Quotient.mk _
          ((CycleClosure.cycleMap W.length_pos τ).r0 a.val))).val := by
  obtain ⟨x, rfl⟩ := (W.startEquiv τ).surjective a
  simp only [coreColor, Equiv.symm_apply_apply, W.vertexLevel_startEquiv,
    W.vertexLevel_r0_startEquiv]
  rfl

def phase (τ : Bool) (a : (W.orientation τ).StartFlag) : ZMod (2 * K) :=
  W.incomingPhase ((W.startEquiv τ).symm a).1

def length (τ : Bool) (m : Coordinate N → ℕ) (a : (W.orientation τ).StartFlag) : ℕ :=
  W.residualLength ((W.startEquiv τ).symm a).1 (m ((W.startEquiv τ).symm a))

def contours (τ : Bool) (m : Coordinate N → ℕ) (T : W.IndependentContours m)
    (a : (W.orientation τ).StartFlag) :
    PartialGinibreContour K (W.phase τ a) (W.length τ m a) :=
  T ((W.startEquiv τ).symm a)

omit [NeZero K] in
/-- Actual core mates keep the same forward edge color on the other side. -/
theorem coreColor_partner (τ : Bool) (a : (W.orientation τ).StartFlag) :
    W.coreColor τ ((W.corePairing τ).partner a) = W.coreColor τ a := by
  obtain ⟨x, rfl⟩ := (W.startEquiv τ).surjective a
  rw [W.corePairing_partner]
  simp only [coreColor, Equiv.symm_apply_apply]

/-- The contour's actual residual length reaches its retained terminal letter. -/
theorem terminal_letter (τ : Bool) (m : Coordinate N → ℕ)
    (a : (W.orientation τ).StartFlag) :
    ginibreLetter K (W.phase τ a + (W.length τ m a : ZMod (2 * K))) =
      (W.coreColor τ a, (W.corePairing τ).transpose a) := by
  obtain ⟨x, rfl⟩ := (W.startEquiv τ).surjective a
  simp only [phase, length, coreColor, Equiv.symm_apply_apply,
    W.corePairing_transpose]
  rw [W.incomingPhase_add_residualLength]
  exact W.terminalPhase_letter x.1

omit [NeZero K] in
/-- The only effect of the return bit is the literal side change at the cut. -/
theorem phase_seam (τ : Bool) (m : Coordinate N → ℕ)
    (a : (W.orientation τ).StartFlag) :
    W.phase τ ((W.orientation τ).boundaryStep a) =
      W.phase τ a + (W.length τ m a : ZMod (2 * K)) + 1 := by
  obtain ⟨x, rfl⟩ := (W.startEquiv τ).surjective a
  rw [W.boundaryStep_startEquiv]
  simp only [phase, length, Equiv.symm_apply_apply]
  change W.incomingPhase (W.next x.1) =
    W.incomingPhase x.1 + (W.residualLength x.1 (m x) : ZMod (2 * K)) + 1
  rw [W.incomingPhase_add_residualLength]
  exact W.incomingPhase_next x.1

/-- The literal expanded word is obtained from the independent actual
matchings; terminal and seam conditions are conclusions above. -/
theorem expanded_letter (τ : Bool) (m : Coordinate N → ℕ) (T : W.IndependentContours m)
    (a : SignedPairing.BoundarySlots (W.length τ m)) :
    (SignedPairing.boundaryExpandColor (W.length τ m) (W.phase τ) (W.coreColor τ) a,
      (SignedPairing.boundaryExpandPartialPairing (W.corePairing τ) (W.length τ m)
        (W.phase τ) (W.contours τ m T)).transpose a) =
      ginibreLetter K (SignedPairing.boundaryExpandPhase (W.length τ m) (W.phase τ) a) :=
  SignedPairing.boundaryExpand_letter (W.corePairing τ) (W.length τ m) (W.phase τ)
    (W.coreColor τ) (W.contours τ m T) (W.terminal_letter τ m) a

omit [NeZero K] in
theorem expanded_phase_next (τ : Bool) (m : Coordinate N → ℕ)
    (a : SignedPairing.BoundarySlots (W.length τ m)) :
    SignedPairing.boundaryExpandPhase (W.length τ m) (W.phase τ)
        (SignedPairing.boundaryExpandNext (W.length τ m) (W.orientation τ).boundaryStep a) =
      SignedPairing.boundaryExpandPhase (W.length τ m) (W.phase τ) a + 1 :=
  SignedPairing.boundaryExpandPhase_next (W.length τ m) (W.orientation τ).boundaryStep
    (W.phase τ) (W.phase_seam τ m) a

theorem expanded_color_partner (τ : Bool) (m : Coordinate N → ℕ)
    (T : W.IndependentContours m) (a : SignedPairing.BoundarySlots (W.length τ m)) :
    SignedPairing.boundaryExpandColor (W.length τ m) (W.phase τ) (W.coreColor τ)
        ((SignedPairing.boundaryExpandPartialPairing (W.corePairing τ) (W.length τ m)
          (W.phase τ) (W.contours τ m T)).partner a) =
      SignedPairing.boundaryExpandColor (W.length τ m) (W.phase τ) (W.coreColor τ) a :=
  SignedPairing.boundaryExpand_color_partner (W.corePairing τ) (W.length τ m) (W.phase τ)
    (W.coreColor τ) (W.contours τ m T) (W.coreColor_partner τ) a

end HeightWord
end
end GinibreProducts.Ribbon.CycleColoredContours
