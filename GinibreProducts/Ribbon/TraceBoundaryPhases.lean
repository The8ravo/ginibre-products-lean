import GinibreProducts.Ribbon.FaceOrientation
import GinibreProducts.Ribbon.TraceLevels
import GinibreProducts.Probability.TraceSlotLayers
import GinibreProducts.Probability.TraceLetterLookup

/-!
# Literal phases on every actual trace boundary

The phase of a side occurrence is its numerical position modulo one Gram
period.  The full face position and the Gram-block occurrence remain in the
underlying slot.  Boundary traversal advances the phase by one, including
the cyclic closing step on every nonempty trace face.

The same phase is recovered from the actual quotient vertex level and the
direction of the following side.  These statements use the literal trace
word and do not require a pruning or reconstruction hypothesis.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

open TraceExpansion
open Series.TreeContour

/-- Reduction of the original side position to one Gram period. -/
def traceSlotPhase {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (t : MixedTraceSlots K n) : ZMod (2 * K) :=
  ((ofLex t).2.val : ZMod (2 * K))

private theorem tracePhase_natCast_finRotate {L : ℕ} [NeZero L]
    (u : Fin L) :
    ((finRotate L u).val : ZMod L) = (u.val : ZMod L) + 1 := by
  rw [finRotate_apply, Fin.val_add, ZMod.natCast_mod, Nat.cast_add]
  congr 1
  simp only [Fin.val_one', ZMod.natCast_mod, Nat.cast_one]

private theorem tracePhase_finRotate_of_dvd {L P : ℕ} [NeZero L]
    (h : P ∣ L) (u : Fin L) :
    ((finRotate L u).val : ZMod P) = (u.val : ZMod P) + 1 := by
  have hh := congrArg (ZMod.castHom h (ZMod P))
    (tracePhase_natCast_finRotate u)
  simpa only [map_add, map_natCast, map_one] using hh

/-- A complete labelled face consists of whole Gram periods. -/
theorem traceSlotPhase_wordLength_zero {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (j : Fin s) :
    ((traceLetters K (n j)).length : ZMod (2 * K)) = 0 := by
  rw [length_traceLetters, Nat.cast_mul, ZMod.natCast_self, zero_mul]

/-- Actual boundary successor advances the phase even at the last side.
The existing side supplies the nonemptiness of its own face fiber. -/
theorem traceSlotPhase_traceNext {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (_hK : 0 < K) (t : MixedTraceSlots K n) :
    traceSlotPhase K n (traceNext K n t) = traceSlotPhase K n t + 1 := by
  rcases t with ⟨j, u⟩
  haveI : NeZero (traceLetters K (n j)).length := u.neZero
  have hdiv : 2 * K ∣ (traceLetters K (n j)).length := by
    rw [length_traceLetters]
    exact dvd_mul_right (2 * K) (n j)
  change ((finRotate (traceLetters K (n j)).length u).val : ZMod (2 * K)) =
    (u.val : ZMod (2 * K)) + 1
  exact tracePhase_finRotate_of_dvd hdiv u

/-- Any number of actual successor steps retains its full occurrence index. -/
theorem traceSlotPhase_traceNext_iterate {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (hK : 0 < K) (t : MixedTraceSlots K n) (m : ℕ) :
    traceSlotPhase K n ((traceNext K n)^[m] t) =
      traceSlotPhase K n t + (m : ZMod (2 * K)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply', traceSlotPhase_traceNext K n hK, ih]
      simp only [Nat.cast_succ, add_assoc]

/-- The phase reads the factor color and transpose Boolean of the actual
letter, for an arbitrary labelled trace face and arbitrary trace power. -/
theorem traceSlotLetter_eq_ginibreLetter {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (hK : 0 < K) (t : MixedTraceSlots K n) :
    slotLetter K n t =
      @ginibreLetter K ⟨Nat.ne_of_gt hK⟩ (traceSlotPhase K n t) := by
  letI : NeZero K := ⟨Nat.ne_of_gt hK⟩
  exact traceLetters_get_eq_ginibreLetter K (n (ofLex t).1) (ofLex t).2

/-- The layer coordinates expose the phase without removing the block
occurrence from the underlying slot. -/
theorem traceSlotPhase_layers {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (a : Fin K) (j : Fin s) (q : Fin (n j)) (b : Bool) :
    traceSlotPhase K n ((traceSlotLayersEquiv K n).symm (a, (⟨j, q⟩, b))) =
      ((if b then 2 * K - 1 - a.val else a.val : ℕ) : ZMod (2 * K)) := by
  change (((traceSlotLayersEquiv K n).symm (a, (⟨j, q⟩, b))).2.val : ZMod (2 * K)) = _
  rw [traceSlotLayersEquiv_symm_val, Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, zero_add]

/-- Level before the literal matrix letter, prior to any vertex quotient. -/
theorem traceFlagLevelNat_start_eq {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (t : MixedTraceSlots K n) :
    traceFlagLevelNat K n M (t, false) =
      (slotColor K n t).val + (traceTranspose K n t).toNat := by
  change (slotColor K n t).val +
    Bool.toNat (Bool.xor false (traceTranspose K n t)) = _
  rw [Bool.false_xor]

/-- Level after the literal matrix letter. -/
theorem traceFlagLevelNat_end_eq {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (t : MixedTraceSlots K n) :
    traceFlagLevelNat K n M (t, true) =
      (slotColor K n t).val + (!(traceTranspose K n t)).toNat := by
  change (slotColor K n t).val +
    Bool.toNat (Bool.xor true (traceTranspose K n t)) = _
  cases traceTranspose K n t <;> rfl

theorem traceFlagLevelNat_ascending_iff {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (t : MixedTraceSlots K n) :
    traceFlagLevelNat K n M (t, true) = traceFlagLevelNat K n M (t, false) + 1 ↔
      traceTranspose K n t = false := by
  rw [traceFlagLevelNat_start_eq, traceFlagLevelNat_end_eq]
  cases traceTranspose K n t <;> simp <;> omega

theorem traceFlagLevelNat_descending_iff {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (t : MixedTraceSlots K n) :
    traceFlagLevelNat K n M (t, false) = traceFlagLevelNat K n M (t, true) + 1 ↔
      traceTranspose K n t = true := by
  rw [traceFlagLevelNat_start_eq, traceFlagLevelNat_end_eq]
  cases traceTranspose K n t <;> simp <;> omega

/-- An upward side has phase equal to its start level; a downward side has
phase equal to the negative of its start level in the Gram-period ring. -/
theorem traceSlotPhase_eq_signed_startLevel {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (t : MixedTraceSlots K n) :
    traceSlotPhase K n t =
      if traceTranspose K n t then
        -(traceFlagLevelNat K n M (t, false) : ZMod (2 * K))
      else (traceFlagLevelNat K n M (t, false) : ZMod (2 * K)) := by
  rcases (traceSlotLayersEquiv K n).symm.surjective t with
    ⟨⟨a, ⟨⟨j, q⟩, b⟩⟩, rfl⟩
  rw [traceSlotPhase_layers]
  cases b with
  | false =>
      simp only [traceFlagLevelNat_start_eq, traceTranspose, slotColor,
        slotLetter_traceSlotLayersEquiv_symm, Bool.toNat_false, Nat.add_zero,
        Bool.false_eq_true, ↓reduceIte]
  | true =>
      simp only [traceFlagLevelNat_start_eq, traceTranspose, slotColor,
        slotLetter_traceSlotLayersEquiv_symm, Bool.toNat_true,
        ↓reduceIte]
      change ((2 * K - 1 - a.val : ℕ) : ZMod (2 * K)) =
        -((a.val + 1 : ℕ) : ZMod (2 * K))
      have ha := a.isLt
      have hsub : 2 * K - 1 - a.val = 2 * K - (a.val + 1) := by omega
      have hle : a.val + 1 ≤ 2 * K := by omega
      rw [hsub, Nat.cast_sub hle, ZMod.natCast_self, zero_sub]

theorem traceSlotPhase_eq_startLevel_of_ascending {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (t : MixedTraceSlots K n)
    (hup : traceFlagLevelNat K n M (t, true) =
      traceFlagLevelNat K n M (t, false) + 1) :
    traceSlotPhase K n t = (traceFlagLevelNat K n M (t, false) : ZMod (2 * K)) := by
  have ht := (traceFlagLevelNat_ascending_iff K n M t).mp hup
  rw [traceSlotPhase_eq_signed_startLevel K n M t, ht] <;> rfl

theorem traceSlotPhase_eq_neg_startLevel_of_descending {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (t : MixedTraceSlots K n)
    (hdown : traceFlagLevelNat K n M (t, false) =
      traceFlagLevelNat K n M (t, true) + 1) :
    traceSlotPhase K n t = -(traceFlagLevelNat K n M (t, false) : ZMod (2 * K)) := by
  have ht := (traceFlagLevelNat_descending_iff K n M t).mp hdown
  rw [traceSlotPhase_eq_signed_startLevel K n M t, ht] <;> rfl

theorem traceSlotPhase_add_one_eq_endLevel_of_ascending {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (t : MixedTraceSlots K n)
    (hup : traceFlagLevelNat K n M (t, true) =
      traceFlagLevelNat K n M (t, false) + 1) :
    traceSlotPhase K n t + 1 = (traceFlagLevelNat K n M (t, true) : ZMod (2 * K)) := by
  rw [traceSlotPhase_eq_startLevel_of_ascending K n M t hup]
  have hh := congrArg (fun m : ℕ => (m : ZMod (2 * K))) hup
  simpa only [Nat.cast_add, Nat.cast_one] using hh.symm

theorem traceSlotPhase_add_one_eq_neg_endLevel_of_descending {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (t : MixedTraceSlots K n)
    (hdown : traceFlagLevelNat K n M (t, false) =
      traceFlagLevelNat K n M (t, true) + 1) :
    traceSlotPhase K n t + 1 = -(traceFlagLevelNat K n M (t, true) : ZMod (2 * K)) := by
  rw [traceSlotPhase_eq_neg_startLevel_of_descending K n M t hdown,
    hdown, Nat.cast_add, Nat.cast_one]
  abel

/-- The actual before-letter flags in the prescribed trace-face direction. -/
abbrev TraceBoundaryStartFlag {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) :=
  ((traceSignedPairing K n M).faceOrientation (traceNext K n)).StartFlag

/-- Phase of an actual start-flag occurrence. -/
def traceBoundaryPhase {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (f : TraceBoundaryStartFlag K n M) : ZMod (2 * K) :=
  traceSlotPhase K n f.val.1

@[simp] theorem traceBoundaryPhase_startFlag {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) (t : MixedTraceSlots K n) :
    traceBoundaryPhase K n M
        ((traceSignedPairing K n M).startFlagEquiv (traceNext K n) t) =
      traceSlotPhase K n t := rfl

theorem traceBoundaryPhase_boundaryStep {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) (hK : 0 < K)
    (f : TraceBoundaryStartFlag K n M) :
    traceBoundaryPhase K n M
        (((traceSignedPairing K n M).faceOrientation (traceNext K n)).boundaryStep f) =
      traceBoundaryPhase K n M f + 1 := by
  obtain ⟨t, rfl⟩ :=
    ((traceSignedPairing K n M).startFlagEquiv (traceNext K n)).surjective f
  rw [SignedPairing.boundaryStep_startFlag]
  exact traceSlotPhase_traceNext K n hK t

theorem traceBoundaryPhase_boundaryStep_iterate {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) (hK : 0 < K)
    (f : TraceBoundaryStartFlag K n M) (m : ℕ) :
    traceBoundaryPhase K n M
        ((((traceSignedPairing K n M).faceOrientation (traceNext K n)).boundaryStep^[m]) f) =
      traceBoundaryPhase K n M f + (m : ZMod (2 * K)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply', traceBoundaryPhase_boundaryStep K n M hK, ih]
      simp only [Nat.cast_succ, add_assoc]

theorem traceBoundaryLetter_eq_ginibreLetter {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) (hK : 0 < K)
    (f : TraceBoundaryStartFlag K n M) :
    slotLetter K n f.val.1 =
      @ginibreLetter K ⟨Nat.ne_of_gt hK⟩ (traceBoundaryPhase K n M f) :=
  traceSlotLetter_eq_ginibreLetter K n hK f.val.1

theorem traceBoundaryColorTranspose_eq_ginibreLetter {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) (hK : 0 < K)
    (f : TraceBoundaryStartFlag K n M) :
    (slotColor K n f.val.1, traceTranspose K n f.val.1) =
      @ginibreLetter K ⟨Nat.ne_of_gt hK⟩ (traceBoundaryPhase K n M f) := by
  change slotLetter K n f.val.1 = _
  exact traceBoundaryLetter_eq_ginibreLetter K n M hK f

/-- The actual quotient-vertex level at the start of this occurrence. -/
def traceBoundaryStartLevel {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M)
    (f : TraceBoundaryStartFlag K n M) : ℕ :=
  (traceVertexLevel K n M h
    (Quotient.mk (traceFlagMap K n M).vertexSetoid f.val)).val

/-- The actual quotient-vertex level after traversing the side occurrence. -/
def traceBoundaryEndLevel {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M)
    (f : TraceBoundaryStartFlag K n M) : ℕ :=
  (traceVertexLevel K n M h
    (Quotient.mk (traceFlagMap K n M).vertexSetoid
      ((traceFlagMap K n M).r0 f.val))).val

@[simp] theorem traceBoundaryStartLevel_startFlag {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M) (t : MixedTraceSlots K n) :
    traceBoundaryStartLevel K n M h
        ((traceSignedPairing K n M).startFlagEquiv (traceNext K n) t) =
      traceFlagLevelNat K n M (t, false) := rfl

@[simp] theorem traceBoundaryEndLevel_startFlag {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M) (t : MixedTraceSlots K n) :
    traceBoundaryEndLevel K n M h
        ((traceSignedPairing K n M).startFlagEquiv (traceNext K n) t) =
      traceFlagLevelNat K n M (t, true) := rfl

/-- Crossing the actual face corner preserves its quotient vertex, including
the closing corner of the original trace polygon. -/
theorem traceBoundaryStartLevel_boundaryStep {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M) (f : TraceBoundaryStartFlag K n M) :
    traceBoundaryStartLevel K n M h
        (((traceSignedPairing K n M).faceOrientation (traceNext K n)).boundaryStep f) =
      traceBoundaryEndLevel K n M h f := by
  unfold traceBoundaryStartLevel traceBoundaryEndLevel
  apply congrArg (fun v : (traceFlagMap K n M).Vertex =>
    (traceVertexLevel K n M h v).val)
  exact Quotient.sound ((traceFlagMap K n M).vertexSetoid.symm
    ((traceFlagMap K n M).vertex_r1 ((traceFlagMap K n M).r0 f.val)))

theorem traceBoundaryPhase_eq_signed_startLevel {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M) (f : TraceBoundaryStartFlag K n M) :
    traceBoundaryPhase K n M f =
      if traceTranspose K n f.val.1 then
        -(traceBoundaryStartLevel K n M h f : ZMod (2 * K))
      else (traceBoundaryStartLevel K n M h f : ZMod (2 * K)) := by
  obtain ⟨t, rfl⟩ :=
    ((traceSignedPairing K n M).startFlagEquiv (traceNext K n)).surjective f
  exact traceSlotPhase_eq_signed_startLevel K n M t

theorem traceBoundaryPhase_eq_startLevel_of_ascending {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M) (f : TraceBoundaryStartFlag K n M)
    (hup : traceBoundaryEndLevel K n M h f = traceBoundaryStartLevel K n M h f + 1) :
    traceBoundaryPhase K n M f = (traceBoundaryStartLevel K n M h f : ZMod (2 * K)) := by
  obtain ⟨t, rfl⟩ :=
    ((traceSignedPairing K n M).startFlagEquiv (traceNext K n)).surjective f
  exact traceSlotPhase_eq_startLevel_of_ascending K n M t hup

theorem traceBoundaryPhase_eq_neg_startLevel_of_descending {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M) (f : TraceBoundaryStartFlag K n M)
    (hdown : traceBoundaryStartLevel K n M h f = traceBoundaryEndLevel K n M h f + 1) :
    traceBoundaryPhase K n M f = -(traceBoundaryStartLevel K n M h f : ZMod (2 * K)) := by
  obtain ⟨t, rfl⟩ :=
    ((traceSignedPairing K n M).startFlagEquiv (traceNext K n)).surjective f
  exact traceSlotPhase_eq_neg_startLevel_of_descending K n M t hdown

theorem traceBoundaryPhase_add_one_eq_endLevel_of_ascending {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M) (f : TraceBoundaryStartFlag K n M)
    (hup : traceBoundaryEndLevel K n M h f = traceBoundaryStartLevel K n M h f + 1) :
    traceBoundaryPhase K n M f + 1 = (traceBoundaryEndLevel K n M h f : ZMod (2 * K)) := by
  obtain ⟨t, rfl⟩ :=
    ((traceSignedPairing K n M).startFlagEquiv (traceNext K n)).surjective f
  exact traceSlotPhase_add_one_eq_endLevel_of_ascending K n M t hup

theorem traceBoundaryPhase_add_one_eq_neg_endLevel_of_descending {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M) (f : TraceBoundaryStartFlag K n M)
    (hdown : traceBoundaryStartLevel K n M h f = traceBoundaryEndLevel K n M h f + 1) :
    traceBoundaryPhase K n M f + 1 = -(traceBoundaryEndLevel K n M h f : ZMod (2 * K)) := by
  obtain ⟨t, rfl⟩ :=
    ((traceSignedPairing K n M).startFlagEquiv (traceNext K n)).surjective f
  exact traceSlotPhase_add_one_eq_neg_endLevel_of_descending K n M t hdown

end
end GinibreProducts.Ribbon
