import GinibreProducts.Ribbon.TracePeakMark
import GinibreProducts.Ribbon.FlagCorners
import GinibreProducts.Probability.LayerCorners
import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega

/-!
# Upper-turn corner occurrences in every Gram block

The upper turn of each repeated Gram block is the corner immediately before
the transposed occurrence of the top matrix factor.  A corner occurrence is
a face-boundary corner, not a quotient vertex: distinct blocks can visit the
same vertex after Wick gluing and must still remain distinct marks.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section
open TraceExpansion
open scoped Classical

/-- The top matrix factor, color `K - 1`, when the product has at least one
factor. -/
def traceTopFactor (K : ℕ) (hK : 0 < K) : Fin K :=
  ⟨K - 1, by omega⟩

@[simp] theorem traceTopFactor_val (K : ℕ) (hK : 0 < K) :
    (traceTopFactor K hK).val = K - 1 := rfl

/-- The transposed top-factor side in the `q`th Gram block of face `j`. -/
def tracePeakSideAtBlock {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (j : Fin s) (hK : 0 < K) (q : Fin (n j)) : MixedTraceSlots K n :=
  (traceSlotLayersEquiv K n).symm
    (traceTopFactor K hK, (⟨j, q⟩, true))

@[simp] theorem tracePeakSideAtBlock_face {s : ℕ} (K : ℕ)
    (n : Fin s → ℕ) (j : Fin s) (hK : 0 < K) (q : Fin (n j)) :
    (tracePeakSideAtBlock K n j hK q).1 = j :=
  traceSlotLayersEquiv_symm_face K n (traceTopFactor K hK) j q true

theorem tracePeakSideAtBlock_val {s : ℕ} (K : ℕ)
    (n : Fin s → ℕ) (j : Fin s) (hK : 0 < K) (q : Fin (n j)) :
    (tracePeakSideAtBlock K n j hK q).2.val = 2 * K * q.val + K := by
  change ((traceSlotLayersEquiv K n).symm
    (traceTopFactor K hK, (⟨j, q⟩, true))).2.val = _
  rw [traceSlotLayersEquiv_symm_val]
  simp only [if_true, traceTopFactor_val]
  omega

/-- The actual corner occurrence before the transposed top-factor side in
one repeated Gram block. -/
def tracePeakCornerAtBlock {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (j : Fin s) (hK : 0 < K) (q : Fin (n j)) :
    (traceFlagMap K n M).Corner :=
  ((traceSignedPairing K n M).cornerEquiv (traceNext K n)).symm
    (tracePeakSideAtBlock K n j hK q)

/-- The corner label is the literal transposed top-factor slot. This retains
each repeated occurrence even when two occurrences support the same vertex. -/
@[simp] theorem tracePeakCornerAtBlock_slot {s : ℕ} (K : ℕ)
    (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (j : Fin s) (hK : 0 < K) (q : Fin (n j)) :
    ((traceSignedPairing K n M).cornerEquiv (traceNext K n))
        (tracePeakCornerAtBlock K n M j hK q) =
      (traceSlotLayersEquiv K n).symm
        (traceTopFactor K hK, (⟨j, q⟩, true)) := by
  exact Equiv.apply_symm_apply _ _

theorem tracePeakCornerAtBlock_injective {s : ℕ} (K : ℕ)
    (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (j : Fin s) (hK : 0 < K) :
    Function.Injective (tracePeakCornerAtBlock K n M j hK) := by
  intro q r h
  have hs := congrArg
    ((traceSignedPairing K n M).cornerEquiv (traceNext K n)) h
  simp only [tracePeakCornerAtBlock_slot] at hs
  have hp := (traceSlotLayersEquiv K n).symm.injective hs
  have hqr : (⟨j, q⟩ : Σ i : Fin s, Fin (n i)) = ⟨j, r⟩ :=
    congrArg
      (fun x : Fin K × ((Σ i : Fin s, Fin (n i)) × Bool) => x.2.1) hp
  apply Fin.ext
  exact congrArg (fun x : Σ i : Fin s, Fin (n i) => x.2.val) hqr

/-- A face of trace power `n j` has exactly `n j` upper-turn corner
occurrences, independently of Wick pairing and any quotient-vertex collisions. -/
theorem tracePeakCornerAtBlock_image_card {s : ℕ} (K : ℕ)
    (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (j : Fin s) (hK : 0 < K) :
    (Finset.univ.image (tracePeakCornerAtBlock K n M j hK)).card = n j := by
  rw [Finset.card_image_of_injective _
    (tracePeakCornerAtBlock_injective K n M j hK)]
  simp

private theorem tracePeakSideAtBlock_zero_eq_next_peakSlot {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (j : Fin s)
    (hK : 0 < K) (hn : 0 < n j) :
    tracePeakSideAtBlock K n j hK ⟨0, hn⟩ =
      traceNext K n (tracePeakSlot K n j hK hn) := by
  have hlen : K < (traceLetters K (n j)).length := by
    rw [length_traceLetters]
    have hmul : 2 * K ≤ 2 * K * n j := by
      calc
        2 * K = 2 * K * 1 := by omega
        _ ≤ 2 * K * n j := Nat.mul_le_mul_left _ hn
    omega
  let u : Fin (traceLetters K (n j)).length := ⟨K - 1, by omega⟩
  let v : Fin (traceLetters K (n j)).length := ⟨K, hlen⟩
  have hpeak : tracePeakSlot K n j hK hn = toLex ⟨j, u⟩ := by
    apply (ofLex : MixedTraceSlots K n ≃
      Σ i : Fin s, Fin (traceLetters K (n i)).length).injective
    have hface := tracePeakSlot_face K n j hK hn
    refine Sigma.ext hface ?_
    apply (Fin.heq_ext_iff (congrArg
      (fun i : Fin s => (traceLetters K (n i)).length) hface)).mpr
    exact tracePeakSlot_val K n j hK hn
  have hside : tracePeakSideAtBlock K n j hK ⟨0, hn⟩ =
      toLex ⟨j, v⟩ := by
    apply (ofLex : MixedTraceSlots K n ≃
      Σ i : Fin s, Fin (traceLetters K (n i)).length).injective
    have hface := tracePeakSideAtBlock_face K n j hK ⟨0, hn⟩
    refine Sigma.ext hface ?_
    apply (Fin.heq_ext_iff (congrArg
      (fun i : Fin s => (traceLetters K (n i)).length) hface)).mpr
    change (tracePeakSideAtBlock K n j hK ⟨0, hn⟩).2.val = K
    simpa using tracePeakSideAtBlock_val K n j hK ⟨0, hn⟩
  have hrot : finRotate (traceLetters K (n j)).length u = v := by
    apply Fin.ext
    have hnowrap : u.val + 1 ≠ (traceLetters K (n j)).length := by
      simp only [u]
      omega
    rw [GinibreProducts.Probability.LayerMatchings.finRotate_val_general,
      if_neg hnowrap]
    simp only [u, v]
    omega
  rw [hside, hpeak, traceNext_apply]
  exact (congrArg
    (fun w : Fin (traceLetters K (n j)).length =>
      (toLex ⟨j, w⟩ : MixedTraceSlots K n)) hrot).symm

/-- The first block's upper-turn corner is exactly the existing manuscript
mark, as a corner occurrence of the signed flag map. -/
theorem tracePeakCornerAtBlock_zero_eq_tracePeakMark {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (j : Fin s) (hK : 0 < K) (hn : 0 < n j) :
    tracePeakCornerAtBlock K n M j hK ⟨0, hn⟩ =
      Quotient.mk (traceFlagMap K n M).cornerSetoid
        (tracePeakMark K n j hK hn) := by
  change ((traceSignedPairing K n M).cornerEquiv (traceNext K n)).symm
      (tracePeakSideAtBlock K n j hK ⟨0, hn⟩) = _
  rw [tracePeakSideAtBlock_zero_eq_next_peakSlot]
  change Quotient.mk (traceFlagMap K n M).cornerSetoid
      (traceNext K n (tracePeakSlot K n j hK hn), false) =
    Quotient.mk (traceFlagMap K n M).cornerSetoid
      (tracePeakSlot K n j hK hn, true)
  exact (traceSignedPairing K n M).end_corner_eq_next_start
    (traceNext K n) (tracePeakSlot K n j hK hn) |>.symm

end
end GinibreProducts.Ribbon
