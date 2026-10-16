import GinibreProducts.Ribbon.TracePeakOccurrenceCore
import GinibreProducts.Ribbon.TraceLevels
import GinibreProducts.Ribbon.FlagCorners
import Lean.Elab.Tactic.Omega

/-!
# Counting the actual upper-turn corners of each trace polygon

A corner is an occurrence on a face boundary, not a vertex.  The latter may
be visited several times.  The corner immediately before the transposed top
factor in each repeated Gram block has level `K`; these are all the level-`K`
corner occurrences of that face.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section
open TraceExpansion

/-- The following matrix side labels a polygon corner occurrence. -/
def traceCornerSlotEquiv {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) :
    (traceFlagMap K n M).Corner ≃ MixedTraceSlots K n :=
  (traceSignedPairing K n M).cornerEquiv (traceNext K n)

@[simp] theorem traceCornerSlotEquiv_peakCornerAtBlock {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (j : Fin s) (hK : 0 < K) (q : Fin (n j)) :
    traceCornerSlotEquiv K n M (tracePeakCornerAtBlock K n M j hK q) =
      (traceSlotLayersEquiv K n).symm
        (traceTopFactor K hK, (⟨j, q⟩, true)) :=
  tracePeakCornerAtBlock_slot K n M j hK q

/-- The level of a corner occurrence is that of its supporting graph vertex.
Using the corner quotient retains repeated visits to one vertex. -/
def traceCornerLevelNat {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M)
    (c : (traceFlagMap K n M).Corner) : ℕ :=
  (traceVertexLevel K n M h
    ((traceFlagMap K n M).cornerVertex c)).val

/-- The face label and level pick out literal upper turns, with multiplicity. -/
def IsTraceLevelKCorner {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M)
    (j : Fin s) (c : (traceFlagMap K n M).Corner) : Prop :=
  (traceCornerSlotEquiv K n M c).1 = j ∧
    traceCornerLevelNat K n M h c = K

/-- The following-side label of a corner is its actual face-orbit label. -/
theorem traceCorner_faceLabel {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (c : (traceFlagMap K n M).Corner) :
    traceFlagFaceLabel K n M ((traceFlagMap K n M).cornerFace c) =
      (traceCornerSlotEquiv K n M c).1 := by
  induction c using Quotient.inductionOn with
  | h f =>
      rcases f with ⟨t, b⟩
      cases b with
      | false => rfl
      | true =>
          change t.1 = (traceNext K n t).1
          exact (traceNext_face K n t).symm

/-- The occurrence predicate uses the face of the actual signed flag map. -/
theorem isTraceLevelKCorner_iff_faceLevel {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M)
    (j : Fin s) (c : (traceFlagMap K n M).Corner) :
    IsTraceLevelKCorner K n M h j c ↔
      traceFlagFaceLabel K n M ((traceFlagMap K n M).cornerFace c) = j ∧
        traceCornerLevelNat K n M h c = K := by
  rw [traceCorner_faceLabel]
  rfl

@[simp] theorem traceCornerSlotEquiv_start {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (t : MixedTraceSlots K n) :
    traceCornerSlotEquiv K n M
      (Quotient.mk (traceFlagMap K n M).cornerSetoid (t, false)) = t := rfl

@[simp] theorem traceCornerLevelNat_start {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M)
    (t : MixedTraceSlots K n) :
    traceCornerLevelNat K n M h
      (Quotient.mk (traceFlagMap K n M).cornerSetoid (t, false)) =
      (slotColor K n t).val + Bool.toNat ((slotLetter K n t).2) := by
  change (slotColor K n t).val +
      Bool.toNat (Bool.xor false ((slotLetter K n t).2)) = _
  rw [Bool.false_xor]

theorem traceCornerLevelNat_eq_slot {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M)
    (c : (traceFlagMap K n M).Corner) :
    traceCornerLevelNat K n M h c =
      (slotColor K n (traceCornerSlotEquiv K n M c)).val +
        Bool.toNat ((slotLetter K n (traceCornerSlotEquiv K n M c)).2) := by
  let t := traceCornerSlotEquiv K n M c
  have hc : c = Quotient.mk (traceFlagMap K n M).cornerSetoid (t, false) := by
    change c = (traceCornerSlotEquiv K n M).symm t
    exact ((traceCornerSlotEquiv K n M).symm_apply_apply c).symm
  rw [hc]
  exact traceCornerLevelNat_start K n M h t

private theorem top_signed_iff {K : ℕ} (hK : 0 < K)
    (a : Fin K) (b : Bool) :
    a.val + b.toNat = K ↔ a = traceTopFactor K hK ∧ b = true := by
  cases b with
  | false =>
      constructor
      · intro hh
        have ha := a.isLt
        simp only [Bool.toNat_false, Nat.add_zero] at hh
        omega
      · intro hh
        cases hh.2
  | true =>
      constructor
      · intro hh
        refine ⟨?_, rfl⟩
        apply Fin.ext
        change a.val = K - 1
        simp only [Bool.toNat_true] at hh
        omega
      · rintro ⟨rfl, _⟩
        change K - 1 + 1 = K
        omega

/-- Every indexed upper turn is a level-`K` occurrence on its own trace
boundary, irrespective of which numerical matrix indices are later assigned. -/
theorem tracePeakCornerAtBlock_isLevelK {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M)
    (j : Fin s) (hK : 0 < K) (q : Fin (n j)) :
    IsTraceLevelKCorner K n M h j
      (tracePeakCornerAtBlock K n M j hK q) := by
  constructor
  · change (traceCornerSlotEquiv K n M
      (tracePeakCornerAtBlock K n M j hK q)).1 = j
    rw [traceCornerSlotEquiv_peakCornerAtBlock]
    exact traceSlotLayersEquiv_symm_face K n (traceTopFactor K hK) j q true
  · rw [traceCornerLevelNat_eq_slot]
    simp only [traceCornerSlotEquiv_peakCornerAtBlock, slotColor,
      slotLetter_traceSlotLayersEquiv_symm, Bool.toNat_true]
    rw [traceTopFactor_val]
    omega

/-- A face corner has level `K` exactly when it is the upper turn of one
of that face's repeated Gram blocks. The witness is the block number, so
multiple visits to the same graph vertex remain distinct. -/
theorem isTraceLevelKCorner_iff_exists_block {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M)
    (j : Fin s) (hK : 0 < K)
    (c : (traceFlagMap K n M).Corner) :
    IsTraceLevelKCorner K n M h j c ↔
      ∃ q : Fin (n j), tracePeakCornerAtBlock K n M j hK q = c := by
  constructor
  · rintro ⟨hface, hlevel⟩
    let t := traceCornerSlotEquiv K n M c
    rcases (traceSlotLayersEquiv K n).symm.surjective t with
      ⟨⟨a, ⟨⟨j', q⟩, b⟩⟩, ht⟩
    have hj : j' = j := by
      change t.1 = j at hface
      rw [← ht, traceSlotLayersEquiv_symm_face] at hface
      exact hface
    have hlevel' : a.val + b.toNat = K := by
      rw [traceCornerLevelNat_eq_slot] at hlevel
      change (slotColor K n t).val +
        Bool.toNat ((slotLetter K n t).2) = K at hlevel
      rw [← ht] at hlevel
      simpa only [slotColor, slotLetter_traceSlotLayersEquiv_symm] using hlevel
    obtain ⟨ha, hb⟩ := (top_signed_iff hK a b).mp hlevel'
    subst j'
    subst a
    subst b
    refine ⟨q, ?_⟩
    apply (traceCornerSlotEquiv K n M).injective
    rw [traceCornerSlotEquiv_peakCornerAtBlock]
    exact ht
  · rintro ⟨q, rfl⟩
    exact tracePeakCornerAtBlock_isLevelK K n M h j hK q

/-- The actual level-`K` corner occurrences on one trace face. -/
def TraceLevelKCorner {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M)
    (j : Fin s) : Type :=
  {c : (traceFlagMap K n M).Corner // IsTraceLevelKCorner K n M h j c}

/-- Block numbers and upper-turn corner occurrences are exactly equivalent. -/
def traceLevelKCornerEquiv {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M)
    (j : Fin s) (hK : 0 < K) :
    Fin (n j) ≃ TraceLevelKCorner K n M h j :=
  Equiv.ofBijective
    (fun q => (⟨tracePeakCornerAtBlock K n M j hK q,
      tracePeakCornerAtBlock_isLevelK K n M h j hK q⟩ :
        TraceLevelKCorner K n M h j)) (by
      constructor
      · intro q r hqr
        exact tracePeakCornerAtBlock_injective K n M j hK
          (congrArg Subtype.val hqr)
      · rintro ⟨c, hc⟩
        rcases (isTraceLevelKCorner_iff_exists_block K n M h j hK c).mp hc with
          ⟨q, hq⟩
        exact ⟨q, Subtype.ext hq⟩)

/-- Each power of the Gram word contributes one upper-turn corner occurrence,
even if distinct occurrences support the same graph vertex. -/
theorem card_traceLevelKCorner {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M)
    (j : Fin s) (hK : 0 < K) :
    Nat.card (TraceLevelKCorner K n M h j) = n j := by
  rw [Nat.card_congr (traceLevelKCornerEquiv K n M h j hK).symm]
  simp

/-- Under the occurrence-counting equivalence, block zero is precisely the
upper-turn mark used in the manuscript. -/
theorem traceLevelKCornerEquiv_zero_eq_tracePeakMark {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M)
    (j : Fin s) (hK : 0 < K) (hn : 0 < n j) :
    ((traceLevelKCornerEquiv K n M h j hK ⟨0, hn⟩).val) =
      Quotient.mk (traceFlagMap K n M).cornerSetoid
        (tracePeakMark K n j hK hn) := by
  exact tracePeakCornerAtBlock_zero_eq_tracePeakMark K n M j hK hn

end
end GinibreProducts.Ribbon
