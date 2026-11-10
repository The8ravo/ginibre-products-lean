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

end
end GinibreProducts.Ribbon

