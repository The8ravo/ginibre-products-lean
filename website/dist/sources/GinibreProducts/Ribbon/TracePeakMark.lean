import GinibreProducts.Ribbon.TraceLevels
import GinibreProducts.Ribbon.TraceFaceOrbit
import GinibreProducts.Probability.TraceSlotLayers
import Lean.Elab.Tactic.Omega

/-!
# The upper-turn mark of an actual Ginibre trace face

The existing `traceFaceMark` selects the first endpoint of the literal word,
at matrix level zero.  The reconstruction argument marks the corner at the
upper turn of the first Gram block, at matrix level `K`.  These are distinct
flags of the same cyclic face.  Keeping both marks explicit prevents the
change of cyclic origin from silently changing the factor-level data.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section
open TraceExpansion

private def peakColor (K : ℕ) (hK : 0 < K) : Fin K :=
  ⟨K - 1, by omega⟩

/-- The last ascending matrix letter in the first Gram block.  The positive
trace power supplies that block and the positive factor number supplies its
last ascending letter. -/
def tracePeakSlot {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (j : Fin s) (hK : 0 < K) (hn : 0 < n j) : MixedTraceSlots K n :=
  (traceSlotLayersEquiv K n).symm
    (peakColor K hK, (⟨j, ⟨0, hn⟩⟩, false))

@[simp] theorem tracePeakSlot_face {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (j : Fin s) (hK : 0 < K) (hn : 0 < n j) :
    (tracePeakSlot K n j hK hn).1 = j := by
  exact traceSlotLayersEquiv_symm_face K n (peakColor K hK) j ⟨0, hn⟩ false

@[simp] theorem tracePeakSlot_val {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (j : Fin s) (hK : 0 < K) (hn : 0 < n j) :
    (tracePeakSlot K n j hK hn).2.val = K - 1 := by
  change ((traceSlotLayersEquiv K n).symm
    (peakColor K hK, (⟨j, ⟨0, hn⟩⟩, false))).2.val = K - 1
  rw [traceSlotLayersEquiv_symm_val]
  simp [peakColor]

@[simp] theorem tracePeakSlot_letter {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (j : Fin s) (hK : 0 < K) (hn : 0 < n j) :
    slotLetter K n (tracePeakSlot K n j hK hn) =
      (peakColor K hK, false) := by
  exact slotLetter_traceSlotLayersEquiv_symm K n
    (peakColor K hK) j ⟨0, hn⟩ false

/-- The manuscript's mark is the end flag of the last ascending factor,
equivalently the corner immediately before the first transposed factor. -/
def tracePeakMark {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (j : Fin s) (hK : 0 < K) (hn : 0 < n j) :
    MixedTraceSlots K n × Bool :=
  (tracePeakSlot K n j hK hn, true)

@[simp] theorem tracePeakMark_face {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (j : Fin s) (hK : 0 < K) (hn : 0 < n j) :
    (tracePeakMark K n j hK hn).1.1 = j :=
  tracePeakSlot_face K n j hK hn

theorem tracePeakWordLength_pos {s : ℕ} (K : ℕ)
    (n : Fin s → ℕ) (j : Fin s) (hK : 0 < K) (hn : 0 < n j) :
    0 < (traceLetters K (n j)).length := by
  rw [length_traceLetters]
  exact Nat.mul_pos (Nat.mul_pos (by omega : 0 < 2) hK) hn

/-- The Kth extended corner in the first Gram block of a trace word. -/
def tracePeakCorner {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (j : Fin s) (hK : 0 < K) (hn : 0 < n j) :
    ExtendedTraceCorners K n :=
  ⟨j, ⟨K, by
    rw [length_traceLetters]
    have hmul : 2 * K ≤ 2 * K * n j := by
      calc
        2 * K = 2 * K * 1 := by omega
        _ ≤ 2 * K * n j := Nat.mul_le_mul_left _ hn
    omega⟩⟩

/-- The upper-turn flag lies at literal extended corner `K`, before taking
any Wick quotient of matrix labels. -/
theorem tracePeakMark_corner {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (j : Fin s) (hK : 0 < K) (hn : 0 < n j) :
    traceFlagCorner K n (tracePeakMark K n j hK hn) =
      tracePeakCorner K n j hK hn := by
  change afterCorner K n (tracePeakSlot K n j hK hn) = _
  have hface := tracePeakSlot_face K n j hK hn
  refine Sigma.ext hface ?_
  apply (Fin.heq_ext_iff (congrArg
    (fun i : Fin s => (traceLetters K (n i)).length + 1) hface)).mpr
  simp only [afterCorner, Fin.val_succ, tracePeakCorner]
  rw [tracePeakSlot_val]
  omega

theorem tracePeakMark_eq_colFlag {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (j : Fin s) (hK : 0 < K) (hn : 0 < n j) :
    tracePeakMark K n j hK hn =
      colFlag K n (tracePeakSlot K n j hK hn) := by
  change (tracePeakSlot K n j hK hn, true) =
    (tracePeakSlot K n j hK hn,
      !(traceTranspose K n (tracePeakSlot K n j hK hn)))
  simp [traceTranspose, tracePeakSlot_letter]

/-- The upper-turn level is already `K` before imposing color compatibility. -/
theorem tracePeakMark_levelNat {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (j : Fin s) (hK : 0 < K) (hn : 0 < n j) :
    traceFlagLevelNat K n M (tracePeakMark K n j hK hn) = K := by
  rw [tracePeakMark_eq_colFlag, traceFlagLevelNat_colFlag]
  simp only [slotColor, tracePeakSlot_letter, peakColor]
  omega

/-- A color-compatible Wick map assigns level `K` to the upper-turn vertex. -/
theorem tracePeakMark_vertexLevel {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M)
    (j : Fin s) (hK : 0 < K) (hn : 0 < n j) :
    (traceVertexLevel K n M h
      (Quotient.mk (traceFlagMap K n M).vertexSetoid
        (tracePeakMark K n j hK hn))).val = K := by
  simpa only [traceVertexLevel_mk, traceFlagLevel_val] using
    tracePeakMark_levelNat K n M j hK hn

private theorem traceFaceMark_slotLetter {s : ℕ} (K : ℕ)
    (n : Fin s → ℕ) (j : Fin s) (hK : 0 < K) (hn : 0 < n j)
    (hlen : 0 < (traceLetters K (n j)).length) :
    slotLetter K n (traceFaceMark K n j hlen).1 =
      ((⟨0, hK⟩ : Fin K), false) := by
  let q : Fin (n j) := ⟨0, hn⟩
  let r : Fin (2 * K) := ⟨0, by omega⟩
  let i : Fin (traceLetters K (n j)).length := ⟨0, hlen⟩
  have hblock := traceLetters_get_block K (n j) q r i (by simp [q, r, i])
  have hgram := gramLetters_get_of_val K (⟨0, hK⟩ : Fin K) false
    (⟨0, by rw [length_gramLetters]; omega⟩ :
      Fin (gramLetters K).length) (by simp)
  change (traceLetters K (n j)).get i = _
  rw [hblock]
  simpa [r] using hgram

theorem traceFaceMark_eq_rowFlag {s : ℕ} (K : ℕ)
    (n : Fin s → ℕ) (j : Fin s) (hK : 0 < K) (hn : 0 < n j)
    (hlen : 0 < (traceLetters K (n j)).length) :
    traceFaceMark K n j hlen =
      rowFlag K n (traceFaceMark K n j hlen).1 := by
  change traceFaceMark K n j hlen =
    ((traceFaceMark K n j hlen).1,
      traceTranspose K n (traceFaceMark K n j hlen).1)
  have ht : traceTranspose K n (traceFaceMark K n j hlen).1 = false := by
    simp [traceTranspose, traceFaceMark_slotLetter K n j hK hn hlen]
  rw [ht]
  rfl

/-- The literal-word start flag is at level zero before taking a quotient. -/
theorem traceFaceMark_levelNat_zero {s : ℕ} (K : ℕ)
    (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (j : Fin s) (hK : 0 < K) (hn : 0 < n j)
    (hlen : 0 < (traceLetters K (n j)).length) :
    traceFlagLevelNat K n M (traceFaceMark K n j hlen) = 0 := by
  rw [traceFaceMark_eq_rowFlag K n j hK hn hlen,
    traceFlagLevelNat_rowFlag]
  simp [slotColor, traceFaceMark_slotLetter K n j hK hn hlen]

/-- The original literal-word mark has matrix level zero. -/
theorem traceFaceMark_vertexLevel_zero {s : ℕ} (K : ℕ)
    (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M)
    (j : Fin s) (hK : 0 < K) (hn : 0 < n j)
    (hlen : 0 < (traceLetters K (n j)).length) :
    (traceVertexLevel K n M h
      (Quotient.mk (traceFlagMap K n M).vertexSetoid
        (traceFaceMark K n j hlen))).val = 0 := by
  simpa only [traceVertexLevel_mk, traceFlagLevel_val] using
    traceFaceMark_levelNat_zero K n M j hK hn hlen

/-- Moving the mark from level zero to the upper turn only changes the
cyclic origin of the *same* trace face, including for a twisted Wick pairing. -/
theorem tracePeakMark_sameFace {s : ℕ} (K : ℕ)
    (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (j : Fin s) (hK : 0 < K) (hn : 0 < n j)
    (hlen : 0 < (traceLetters K (n j)).length) :
    (traceFlagMap K n M).faceSetoid
      (traceFaceMark K n j hlen) (tracePeakMark K n j hK hn) := by
  apply (traceFlagFaceSetoid_iff_faceLabel K n M _ _).2
  simp only [traceFaceMark_face, tracePeakMark_face]

/-- The two cyclic marks select literally the same quotient face. -/
theorem tracePeakMark_faceClass_eq {s : ℕ} (K : ℕ)
    (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (j : Fin s) (hK : 0 < K) (hn : 0 < n j)
    (hlen : 0 < (traceLetters K (n j)).length) :
    (Quotient.mk (traceFlagMap K n M).faceSetoid
      (tracePeakMark K n j hK hn) : (traceFlagMap K n M).Face) =
    Quotient.mk (traceFlagMap K n M).faceSetoid
      (traceFaceMark K n j hlen) := by
  exact Quotient.sound
    ((traceFlagMap K n M).faceSetoid.symm
      (tracePeakMark_sameFace K n M j hK hn hlen))

/-- The orbit statement with only the natural positivity assumptions. -/
theorem tracePeakMark_sameFace_of_pos {s : ℕ} (K : ℕ)
    (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (j : Fin s) (hK : 0 < K) (hn : 0 < n j) :
    (traceFlagMap K n M).faceSetoid
      (traceFaceMark K n j (tracePeakWordLength_pos K n j hK hn))
      (tracePeakMark K n j hK hn) :=
  tracePeakMark_sameFace K n M j hK hn _

end
end GinibreProducts.Ribbon

