import GinibreProducts.Ribbon.PruningTransport
import GinibreProducts.Ribbon.StartPresentation
import GinibreProducts.Ribbon.BoundaryExpansionLetters
import GinibreProducts.Ribbon.BoundaryCornerSeries
import GinibreProducts.Ribbon.PruningBoundaryExpansion
import GinibreProducts.Ribbon.TraceCorePruning
import GinibreProducts.Ribbon.TracePruning
import GinibreProducts.Ribbon.SignedRawColoring

/-!
# Independent colored contours on an arbitrary oriented ribbon

Actual unit vertex levels determine the raw strip roles, local corner
phases, and residual contour lengths. The prescribed boundary permutation
joins those contours with the required seam. No degree restriction or
completed boundary word is part of the input.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.RibbonColoredContours
noncomputable section

open Series.TreeContour

structure LevelData (F : FiniteOrientedRibbon) (K : ℕ) where
  rawColoring : RawEndpointColoring F.map
  level : F.map.Vertex → Fin (K + 1)
  unitSteps : ∀ f : F.Flag,
    (level (Quotient.mk _ f)).val + 1 = (level (Quotient.mk _ (F.map.r0 f))).val ∨
      (level (Quotient.mk _ (F.map.r0 f))).val + 1 = (level (Quotient.mk _ f)).val
  raw_eq_level : ∀ f : F.Flag, rawColoring.raw f =
    decide ((level (Quotient.mk _ (F.map.r0 f))).val < (level (Quotient.mk _ f)).val)

namespace LevelData

variable {F : FiniteOrientedRibbon} {K : ℕ} (D : LevelData F K)

def flagLevel (f : F.Flag) : Fin (K + 1) := D.level (Quotient.mk _ f)

def otherLevel (f : F.Flag) : Fin (K + 1) := D.flagLevel (F.map.r0 f)

def startLevel (a : F.orientation.StartFlag) : Fin (K + 1) := D.flagLevel a.val

def endLevel (a : F.orientation.StartFlag) : Fin (K + 1) := D.otherLevel a.val

def previous (_D : LevelData F K) (a : F.orientation.StartFlag) : F.orientation.StartFlag :=
  F.orientation.boundaryStep.symm a

def down (a : F.orientation.StartFlag) : Bool := D.rawColoring.raw a.val

theorem flagLevel_r1 (f : F.Flag) : D.flagLevel (F.map.r1 f) = D.flagLevel f :=
  congrArg D.level (Quotient.sound (F.map.vertex_r1 f)).symm

theorem flagLevel_r2 (f : F.Flag) : D.flagLevel (F.map.r2 f) = D.flagLevel f :=
  congrArg D.level (Quotient.sound (F.map.vertex_r2 f)).symm

theorem otherLevel_r2 (f : F.Flag) : D.otherLevel (F.map.r2 f) = D.otherLevel f := by
  change D.flagLevel (F.map.r0 (F.map.r2 f)) = D.flagLevel (F.map.r0 f)
  rw [F.map.commute02, D.flagLevel_r2]

/-- Boundary traversal crosses the actual corner at the end of the old side. -/
theorem startLevel_next (a : F.orientation.StartFlag) :
    D.startLevel (F.orientation.boundaryStep a) = D.endLevel a :=
  D.flagLevel_r1 (F.map.r0 a.val)

theorem previous_endLevel (a : F.orientation.StartFlag) :
    D.endLevel (D.previous a) = D.startLevel a := by
  have h := D.startLevel_next (D.previous a)
  change D.startLevel (F.orientation.boundaryStep (F.orientation.boundaryStep.symm a)) =
    D.endLevel (D.previous a) at h
  rw [F.orientation.boundaryStep.apply_symm_apply] at h
  exact h.symm

theorem down_eq_false_iff (a : F.orientation.StartFlag) : D.down a = false ↔
    (D.endLevel a).val = (D.startLevel a).val + 1 := by
  have h := D.unitSteps a.val
  change (D.startLevel a).val + 1 = (D.endLevel a).val ∨
    (D.endLevel a).val + 1 = (D.startLevel a).val at h
  change D.rawColoring.raw a.val = false ↔ _
  rw [D.raw_eq_level]
  change decide ((D.endLevel a).val < (D.startLevel a).val) = false ↔ _
  simp only [decide_eq_false_iff_not]
  omega

theorem down_eq_true_iff (a : F.orientation.StartFlag) : D.down a = true ↔
    (D.startLevel a).val = (D.endLevel a).val + 1 := by
  have h := D.unitSteps a.val
  change (D.startLevel a).val + 1 = (D.endLevel a).val ∨
    (D.endLevel a).val + 1 = (D.startLevel a).val at h
  change D.rawColoring.raw a.val = true ↔ _
  rw [D.raw_eq_level]
  change decide ((D.endLevel a).val < (D.startLevel a).val) = true ↔ _
  simp only [decide_eq_true_eq]
  omega

def flagColor (f : F.Flag) : Fin K :=
  ⟨min (D.flagLevel f).val (D.otherLevel f).val, by
    have h := D.unitSteps f
    change (D.flagLevel f).val + 1 = (D.otherLevel f).val ∨
      (D.otherLevel f).val + 1 = (D.flagLevel f).val at h
    have hb := (D.flagLevel f).isLt
    have he := (D.otherLevel f).isLt
    have hm := Nat.min_le_left (D.flagLevel f).val (D.otherLevel f).val
    have hm' := Nat.min_le_right (D.flagLevel f).val (D.otherLevel f).val
    omega⟩

theorem flagColor_r0 (f : F.Flag) : D.flagColor (F.map.r0 f) = D.flagColor f := by
  apply Fin.ext
  change min (D.flagLevel (F.map.r0 f)).val
      (D.flagLevel (F.map.r0 (F.map.r0 f))).val =
    min (D.flagLevel f).val (D.flagLevel (F.map.r0 f)).val
  rw [F.map.involutive0]
  exact Nat.min_comm _ _

theorem flagColor_r2 (f : F.Flag) : D.flagColor (F.map.r2 f) = D.flagColor f := by
  apply Fin.ext
  change min (D.flagLevel (F.map.r2 f)).val (D.otherLevel (F.map.r2 f)).val = _
  rw [D.flagLevel_r2, D.otherLevel_r2]
  rfl

def corePairing : SignedPairing F.orientation.StartFlag :=
  F.orientation.startPairing D.rawColoring

def corePresentation : FlagIso F.map (D.corePairing.flagMap F.orientation.boundaryStep) :=
  F.orientation.startPairingFlagIso D.rawColoring

@[simp] theorem corePairing_transpose (a : F.orientation.StartFlag) :
    D.corePairing.transpose a = D.down a :=
  F.orientation.startPairing_transpose D.rawColoring a

theorem corePairing_partner_val (a : F.orientation.StartFlag) :
    (D.corePairing.partner a).val =
      InvolutionPairColoring.start F.map.r0 F.orientation.endpoint (F.map.r2 a.val) :=
  F.orientation.startPairing_partner_val D.rawColoring a

theorem corePairing_partner_transpose (a : F.orientation.StartFlag) :
    D.corePairing.transpose (D.corePairing.partner a) =
      if F.orientation.endpoint (F.map.r2 a.val) then (!(D.down a)) else D.down a := by
  rw [corePairing, FaceOrientation.startPairing_transpose,
    FaceOrientation.startPairing_partner_val]
  change D.rawColoring.raw
    (InvolutionPairColoring.start F.map.r0 F.orientation.endpoint (F.map.r2 a.val)) = _
  unfold InvolutionPairColoring.start
  split_ifs
  · rw [D.rawColoring.along, D.rawColoring.strip]
    rfl
  · exact D.rawColoring.strip a.val

def coreColor (a : F.orientation.StartFlag) : Fin K := D.flagColor a.val

@[simp] theorem coreColor_min_vertexLevels (a : F.orientation.StartFlag) :
    (D.coreColor a).val = min (D.startLevel a).val (D.endLevel a).val := rfl

theorem coreColor_partner (a : F.orientation.StartFlag) :
    D.coreColor (D.corePairing.partner a) = D.coreColor a := by
  change D.flagColor (D.corePairing.partner a).val = D.flagColor a.val
  rw [D.corePairing_partner_val]
  unfold InvolutionPairColoring.start
  split_ifs
  · rw [D.flagColor_r0, D.flagColor_r2]
  · exact D.flagColor_r2 a.val

def passage (a : F.orientation.StartFlag) : CornerFactors.Passage :=
  if D.down (D.previous a) then
    if D.down a then .monotone else .lower
  else if D.down a then .upper else .monotone

def corner (a : F.orientation.StartFlag) : CornerFactors.Corner :=
  ⟨(D.startLevel a).val, D.passage a⟩

theorem passage_lower_iff (a : F.orientation.StartFlag) : D.passage a = .lower ↔
    D.down (D.previous a) = true ∧ D.down a = false := by
  cases hin : D.down (D.previous a) <;> cases hout : D.down a <;>
    simp [passage, hin, hout]

theorem passage_upper_iff (a : F.orientation.StartFlag) : D.passage a = .upper ↔
    D.down (D.previous a) = false ∧ D.down a = true := by
  cases hin : D.down (D.previous a) <;> cases hout : D.down a <;>
    simp [passage, hin, hout]

theorem corner_admissible (a : F.orientation.StartFlag) :
    CornerFactors.Admissible K (D.corner a) := by
  have hb := (D.startLevel a).isLt
  have hp := (D.startLevel (D.previous a)).isLt
  have hn := (D.endLevel a).isLt
  cases hin : D.down (D.previous a) <;> cases hout : D.down a
  all_goals
    simp only [corner, passage, hin, hout, Bool.false_eq_true, ↓reduceIte,
      CornerFactors.Admissible]
    first
    | have hprev := (D.down_eq_false_iff (D.previous a)).mp hin
      rw [D.previous_endLevel] at hprev
      have hnext := (D.down_eq_false_iff a).mp hout
      omega
    | have hprev := (D.down_eq_false_iff (D.previous a)).mp hin
      rw [D.previous_endLevel] at hprev
      have hnext := (D.down_eq_true_iff a).mp hout
      omega
    | have hprev := (D.down_eq_true_iff (D.previous a)).mp hin
      rw [D.previous_endLevel] at hprev
      have hnext := (D.down_eq_false_iff a).mp hout
      omega
    | have hprev := (D.down_eq_true_iff (D.previous a)).mp hin
      rw [D.previous_endLevel] at hprev
      have hnext := (D.down_eq_true_iff a).mp hout
      omega

def outgoingPhase (a : F.orientation.StartFlag) : ZMod (2 * K) :=
  if D.down a then -((D.startLevel a).val : ZMod (2 * K))
  else ((D.startLevel a).val : ZMod (2 * K))

/-- Start immediately after the preceding actual boundary side. -/
def incomingPhase (a : F.orientation.StartFlag) : ZMod (2 * K) :=
  D.outgoingPhase (D.previous a) + 1

theorem incomingPhase_eq_signed (a : F.orientation.StartFlag) :
    D.incomingPhase a = if D.down (D.previous a) then
      -((D.startLevel a).val : ZMod (2 * K)) else ((D.startLevel a).val : ZMod (2 * K)) := by
  cases h : D.down (D.previous a)
  · have hu := (D.down_eq_false_iff (D.previous a)).mp h
    rw [D.previous_endLevel] at hu
    simp only [incomingPhase, outgoingPhase, h, Bool.false_eq_true, ↓reduceIte]
    rw [hu, Nat.cast_add, Nat.cast_one]
  · have hd := (D.down_eq_true_iff (D.previous a)).mp h
    rw [D.previous_endLevel] at hd
    simp only [incomingPhase, outgoingPhase, h, ↓reduceIte]
    rw [hd, Nat.cast_add, Nat.cast_one]
    abel

theorem incomingPhase_next (a : F.orientation.StartFlag) :
    D.incomingPhase (F.orientation.boundaryStep a) = D.outgoingPhase a + 1 := by
  simp only [incomingPhase, previous, Equiv.symm_apply_apply]

theorem incomingPhase_lower (a : F.orientation.StartFlag) (h : D.passage a = .lower) :
    D.incomingPhase a = ((2 * K - (D.startLevel a).val : ℕ) : ZMod (2 * K)) := by
  have hin := ((D.passage_lower_iff a).mp h).1
  have hi : (D.startLevel a).val ≤ 2 * K := by
    have hb := (D.startLevel a).isLt
    omega
  rw [D.incomingPhase_eq_signed, hin]
  simp only [↓reduceIte]
  rw [Nat.cast_sub hi, ZMod.natCast_self, zero_sub]

theorem incomingPhase_upper (a : F.orientation.StartFlag) (h : D.passage a = .upper) :
    D.incomingPhase a = ((D.startLevel a).val : ZMod (2 * K)) := by
  have hin := ((D.passage_upper_iff a).mp h).1
  simpa only [hin, Bool.false_eq_true, ↓reduceIte] using D.incomingPhase_eq_signed a

def residualLength (a : F.orientation.StartFlag) (m : ℕ) : ℕ :=
  match D.passage a with
  | .monotone => 2 * K * m
  | .lower => 2 * (D.startLevel a).val + 2 * K * m
  | .upper => 2 * (K - (D.startLevel a).val) + 2 * K * m

def peaks (a : F.orientation.StartFlag) (m : ℕ) : ℕ :=
  match D.passage a with
  | .upper => m + 1
  | _ => m

@[simp] theorem residualLength_lower (a : F.orientation.StartFlag) (m : ℕ)
    (h : D.passage a = .lower) :
    D.residualLength a m = 2 * (D.startLevel a).val + 2 * K * m := by
  rw [residualLength, h]

@[simp] theorem residualLength_upper (a : F.orientation.StartFlag) (m : ℕ)
    (h : D.passage a = .upper) :
    D.residualLength a m = 2 * (K - (D.startLevel a).val) + 2 * K * m := by
  rw [residualLength, h]

@[simp] theorem residualLength_monotone (a : F.orientation.StartFlag) (m : ℕ)
    (h : D.passage a = .monotone) : D.residualLength a m = 2 * K * m := by
  rw [residualLength, h]

@[simp] theorem peaks_upper (a : F.orientation.StartFlag) (m : ℕ)
    (h : D.passage a = .upper) : D.peaks a m = m + 1 := by rw [peaks, h]

private theorem cast_period (m : ℕ) : ((2 * K * m : ℕ) : ZMod (2 * K)) = 0 := by
  rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]

private theorem cast_upper_residual (a : F.orientation.StartFlag) (m : ℕ) :
    ((2 * (K - (D.startLevel a).val) + 2 * K * m : ℕ) : ZMod (2 * K)) =
      -((2 * (D.startLevel a).val : ℕ) : ZMod (2 * K)) := by
  have hi : (D.startLevel a).val ≤ K := Nat.le_of_lt_succ (D.startLevel a).isLt
  have hle : 2 * (D.startLevel a).val ≤ 2 * K := Nat.mul_le_mul_left 2 hi
  rw [Nat.cast_add, cast_period, add_zero, Nat.mul_sub_left_distrib,
    Nat.cast_sub hle, ZMod.natCast_self, zero_sub]

theorem incomingPhase_add_residualLength (a : F.orientation.StartFlag) (m : ℕ) :
    D.incomingPhase a + (D.residualLength a m : ZMod (2 * K)) = D.outgoingPhase a := by
  rw [D.incomingPhase_eq_signed]
  cases hin : D.down (D.previous a) <;> cases hout : D.down a
  all_goals
    simp only [outgoingPhase, residualLength, passage, hin, hout,
      Bool.false_eq_true, ↓reduceIte]
  · rw [cast_period, add_zero]
  · rw [D.cast_upper_residual]
    push_cast
    ring
  · rw [Nat.cast_add, cast_period, add_zero]
    push_cast
    ring
  · rw [cast_period, add_zero]

theorem phase_seam (m : F.orientation.StartFlag → ℕ) (a : F.orientation.StartFlag) :
    D.incomingPhase (F.orientation.boundaryStep a) =
      D.incomingPhase a + (D.residualLength a (m a) : ZMod (2 * K)) + 1 := by
  rw [D.incomingPhase_next, D.incomingPhase_add_residualLength]

variable [NeZero K]

private theorem ginibreLetter_up (i : ℕ) (hi : i < K) :
    ginibreLetter K (i : ZMod (2 * K)) = (⟨i, hi⟩, false) := by
  have hi' : i < 2 * K := by omega
  simp only [ginibreLetter, ZMod.val_natCast_of_lt hi', dif_pos hi]

private theorem ginibreLetter_down (i : ℕ) (hi0 : 0 < i) (hiK : i ≤ K) :
    ginibreLetter K (-(i : ZMod (2 * K))) = (⟨i - 1, by omega⟩, true) := by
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

theorem outgoingPhase_letter (a : F.orientation.StartFlag) :
    ginibreLetter K (D.outgoingPhase a) = (D.coreColor a, D.down a) := by
  cases h : D.down a
  · have hu := (D.down_eq_false_iff a).mp h
    have hb := (D.endLevel a).isLt
    have hi : (D.startLevel a).val < K := by omega
    simp only [outgoingPhase, h, Bool.false_eq_true, ↓reduceIte]
    rw [ginibreLetter_up (D.startLevel a).val hi]
    apply Prod.ext
    · apply Fin.ext
      change (D.startLevel a).val = min (D.startLevel a).val (D.endLevel a).val
      exact (Nat.min_eq_left (by omega)).symm
    · rfl
  · have hd := (D.down_eq_true_iff a).mp h
    have hi0 : 0 < (D.startLevel a).val := by omega
    have hiK : (D.startLevel a).val ≤ K := Nat.le_of_lt_succ (D.startLevel a).isLt
    simp only [outgoingPhase, h, ↓reduceIte]
    rw [ginibreLetter_down (D.startLevel a).val hi0 hiK]
    apply Prod.ext
    · apply Fin.ext
      change (D.startLevel a).val - 1 = min (D.startLevel a).val (D.endLevel a).val
      rw [Nat.min_eq_right (by omega)]
      omega
    · rfl

theorem terminal_letter (m : F.orientation.StartFlag → ℕ) (a : F.orientation.StartFlag) :
    ginibreLetter K (D.incomingPhase a + (D.residualLength a (m a) : ZMod (2 * K))) =
      (D.coreColor a, D.corePairing.transpose a) := by
  rw [D.incomingPhase_add_residualLength, D.corePairing_transpose]
  exact D.outgoingPhase_letter a

def IndependentContours (m : F.orientation.StartFlag → ℕ) : Type :=
  ∀ a : F.orientation.StartFlag,
    PartialGinibreContour K (D.incomingPhase a) (D.residualLength a (m a))

def lowerContour (a : F.orientation.StartFlag) (m : ℕ)
    (T : PartialGinibreContour K (D.incomingPhase a) (D.residualLength a m))
    (h : D.passage a = .lower) : LowerPartialContour K (D.startLevel a).val m := by
  have hp := D.incomingPhase_lower a h
  have hL := D.residualLength_lower a m h
  change PartialGinibreContour K _ _
  rw [← hp, ← hL]
  exact T

def upperContour (a : F.orientation.StartFlag) (m : ℕ)
    (T : PartialGinibreContour K (D.incomingPhase a) (D.residualLength a m))
    (h : D.passage a = .upper) : UpperPartialContour K (D.startLevel a).val m := by
  have hp := D.incomingPhase_upper a h
  have hL := D.residualLength_upper a m h
  change PartialGinibreContour K _ _
  rw [← hp, ← hL]
  exact T

def cornerContourEquiv (a : F.orientation.StartFlag) (m : ℕ) :
    PartialGinibreContour K (D.incomingPhase a) (D.residualLength a m) ≃
      CornerContourAtPeaks K (D.incomingPhase a) (D.corner a) (D.peaks a m) := by
  cases h : D.passage a with
  | monotone =>
      simp only [CornerContourAtPeaks, corner, residualLength, peaks, h]
      exact Equiv.refl _
  | lower =>
      simp only [CornerContourAtPeaks, corner, residualLength, peaks, h]
      rw [D.incomingPhase_lower a h]
  | upper =>
      simp only [CornerContourAtPeaks, corner, residualLength, peaks, h, UpperPartialAtPeaks]
      rw [D.incomingPhase_upper a h]

def independentCornerContoursEquiv (m : F.orientation.StartFlag → ℕ) :
    D.IndependentContours m ≃
      (∀ a : F.orientation.StartFlag, CornerContourAtPeaks K (D.incomingPhase a)
        (D.corner a) (D.peaks a (m a))) :=
  Equiv.piCongrRight (fun a => D.cornerContourEquiv a (m a))

/-- Peak occurrences retain the upper terminal as its own summand. -/
def PeakMarks (a : F.orientation.StartFlag) (m : ℕ) : Type :=
  match D.passage a with
  | .monotone => FullColorKMark K (D.incomingPhase a) m
  | .lower => PartialColorKMark K ((2 * K - (D.startLevel a).val : ℕ) : ZMod (2 * K))
      (2 * (D.startLevel a).val + 2 * K * m)
  | .upper => UpperPartialCorner K (D.startLevel a).val m

instance peakMarksFintype (a : F.orientation.StartFlag) (m : ℕ) : Fintype (D.PeakMarks a m) := by
  cases h : D.passage a <;> simp only [PeakMarks, h] <;> infer_instance

theorem card_peakMarks (a : F.orientation.StartFlag) (m : ℕ)
    (T : PartialGinibreContour K (D.incomingPhase a) (D.residualLength a m)) :
    Fintype.card (D.PeakMarks a m) = D.peaks a m := by
  cases h : D.passage a with
  | monotone =>
      simp only [PeakMarks, peaks, h]
      exact card_fullColorKMark K (D.incomingPhase a) m
  | lower =>
      have hi := D.corner_admissible a
      simp only [corner, h, CornerFactors.Admissible] at hi
      simp only [PeakMarks, peaks, h]
      exact card_lowerPartialContour_marks K (D.startLevel a).val m hi
        (D.lowerContour a m T h)
  | upper =>
      have hi := D.corner_admissible a
      simp only [corner, h, CornerFactors.Admissible] at hi
      simp only [PeakMarks, peaks, h]
      exact card_upperPartialContour_marks K (D.startLevel a).val m hi.1 hi.2
        (D.upperContour a m T h)

theorem expanded_letter (m : F.orientation.StartFlag → ℕ) (T : D.IndependentContours m)
    (a : SignedPairing.BoundarySlots (fun f => D.residualLength f (m f))) :
    (SignedPairing.boundaryExpandColor (fun f => D.residualLength f (m f)) D.incomingPhase
        D.coreColor a,
      (SignedPairing.boundaryExpandPartialPairing D.corePairing
        (fun f => D.residualLength f (m f)) D.incomingPhase T).transpose a) =
      ginibreLetter K (SignedPairing.boundaryExpandPhase
        (fun f => D.residualLength f (m f)) D.incomingPhase a) :=
  SignedPairing.boundaryExpand_letter D.corePairing (fun f => D.residualLength f (m f))
    D.incomingPhase D.coreColor T (D.terminal_letter m) a

omit [NeZero K] in
theorem expanded_phase_next (m : F.orientation.StartFlag → ℕ)
    (a : SignedPairing.BoundarySlots (fun f => D.residualLength f (m f))) :
    SignedPairing.boundaryExpandPhase (fun f => D.residualLength f (m f)) D.incomingPhase
        (SignedPairing.boundaryExpandNext (fun f => D.residualLength f (m f))
          F.orientation.boundaryStep a) =
      SignedPairing.boundaryExpandPhase (fun f => D.residualLength f (m f)) D.incomingPhase a + 1 :=
  SignedPairing.boundaryExpandPhase_next (fun f => D.residualLength f (m f))
    F.orientation.boundaryStep D.incomingPhase (D.phase_seam m) a

theorem expanded_color_partner (m : F.orientation.StartFlag → ℕ)
    (T : D.IndependentContours m)
    (a : SignedPairing.BoundarySlots (fun f => D.residualLength f (m f))) :
    SignedPairing.boundaryExpandColor (fun f => D.residualLength f (m f)) D.incomingPhase
        D.coreColor ((SignedPairing.boundaryExpandPartialPairing D.corePairing
          (fun f => D.residualLength f (m f)) D.incomingPhase T).partner a) =
      SignedPairing.boundaryExpandColor (fun f => D.residualLength f (m f)) D.incomingPhase
        D.coreColor a :=
  SignedPairing.boundaryExpand_color_partner D.corePairing (fun f => D.residualLength f (m f))
    D.incomingPhase D.coreColor T D.coreColor_partner a

end LevelData

open TraceExpansion

/-- The original trace flag's raw role is determined by its endpoint levels. -/
theorem traceRawColoring_eq_flagLevels {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)} (f : MixedTraceSlots K n × Bool) :
    ((traceSignedPairing K n M).rawColoring (traceNext K n)).raw f =
      decide (traceFlagLevelNat K n M ((traceFlagMap K n M).r0 f) <
        traceFlagLevelNat K n M f) := by
  rcases f with ⟨a, b⟩
  change Bool.xor b (traceTranspose K n a) =
    decide ((slotColor K n a).val + Bool.toNat (Bool.xor (!b) (traceTranspose K n a)) <
      (slotColor K n a).val + Bool.toNat (Bool.xor b (traceTranspose K n a)))
  cases b <;> cases traceTranspose K n a <;> simp

theorem traceColor_min_flagLevels {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)} (f : MixedTraceSlots K n × Bool) :
    min (traceFlagLevelNat K n M f)
      (traceFlagLevelNat K n M ((traceFlagMap K n M).r0 f)) =
        (slotColor K n f.1).val := by
  rcases f with ⟨a, b⟩
  change min
    ((slotColor K n a).val + Bool.toNat (Bool.xor b (traceTranspose K n a)))
    ((slotColor K n a).val + Bool.toNat (Bool.xor (!b) (traceTranspose K n a))) = _
  cases b <;> cases traceTranspose K n a <;> simp

end
end GinibreProducts.Ribbon.RibbonColoredContours

namespace GinibreProducts.Ribbon.TraceCorePruning
noncomputable section

open TraceExpansion

variable {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)} (D : TraceCorePruning K n M)

/-- The same retained trace levels and raw signs provide the arbitrary-degree data. -/
def ribbonLevelData : RibbonColoredContours.LevelData D.core K where
  rawColoring := D.transport.restrictRaw ((traceSignedPairing K n M).rawColoring (traceNext K n))
  level := D.transport.traceVertexLevel D.compatible
  unitSteps := D.transport.traceVertexLevel_side_unit_step D.compatible
  raw_eq_level f := by
    change ((traceSignedPairing K n M).rawColoring (traceNext K n)).raw
        (D.transport.inclusion f) =
      decide ((D.transport.traceVertexLevel D.compatible (Quotient.mk _ (D.core.map.r0 f))).val <
        (D.transport.traceVertexLevel D.compatible (Quotient.mk _ f)).val)
    rw [D.transport.traceVertexLevel_mk, D.transport.traceVertexLevel_mk, D.transport.along]
    exact RibbonColoredContours.traceRawColoring_eq_flagLevels (D.transport.inclusion f)

theorem ribbonLevelData_coreColor (a : D.core.orientation.StartFlag) :
    D.ribbonLevelData.coreColor a = slotColor K n (D.transport.inclusion a.val).1 := by
  apply Fin.ext
  change min
      (D.transport.traceVertexLevel D.compatible (Quotient.mk _ a.val)).val
      (D.transport.traceVertexLevel D.compatible (Quotient.mk _ (D.core.map.r0 a.val))).val = _
  rw [D.transport.traceVertexLevel_mk, D.transport.traceVertexLevel_mk, D.transport.along]
  exact RibbonColoredContours.traceColor_min_flagLevels (D.transport.inclusion a.val)

@[simp] theorem ribbonLevelData_corePairing :
    D.ribbonLevelData.corePairing = D.core.orientation.startPairing
      (D.transport.restrictRaw ((traceSignedPairing K n M).rawColoring (traceNext K n))) := rfl

end
end GinibreProducts.Ribbon.TraceCorePruning
