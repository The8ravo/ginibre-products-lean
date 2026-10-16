import GinibreProducts.Ribbon.Flags
import GinibreProducts.Ribbon.TraceBoundary
import GinibreProducts.Probability.TraceIncidence
import GinibreProducts.Probability.WickQuotient
import GinibreProducts.Cumulants.FaceMap

/-!
# Signed flags of actual real Ginibre trace words

Each slot in an ordered trace word supplies two endpoint flags.  Its Boolean
sign is the transpose flag of the actual matrix letter.  Crossing a Wick pair
preserves the raw row or column endpoint, whether or not the two letters have
the same transpose sign.  A trace's final and initial extended corners are
kept distinct until its closing relation is imposed.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section
open TraceExpansion

/-- The transpose sign of the literal letter at this trace slot. -/
def traceTranspose {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (t : MixedTraceSlots K n) : Bool := (slotLetter K n t).2

/-- The actual Wick matching, with the transpose sign of every letter. -/
def traceSignedPairing {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) :
    SignedPairing (MixedTraceSlots K n) where
  partner :=
    { toFun := M.partner
      invFun := M.partner
      left_inv := M.involutive
      right_inv := M.involutive }
  involutive := M.involutive
  free := M.no_fixed
  transpose := traceTranspose K n

@[simp] theorem traceSignedPairing_partner {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (t : MixedTraceSlots K n) :
    (traceSignedPairing K n M).partner t = M.partner t := rfl

@[simp] theorem traceSignedPairing_transpose {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (t : MixedTraceSlots K n) :
    (traceSignedPairing K n M).transpose t = (slotLetter K n t).2 := rfl

/-- The actual signed combinatorial map associated to a real Wick pairing
of the ordered Ginibre trace words. -/
def traceFlagMap {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) :
    FlagMap (MixedTraceSlots K n × Bool) :=
  (traceSignedPairing K n M).flagMap (traceNext K n)

@[simp] theorem traceFlagMap_r0 {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (f : MixedTraceSlots K n × Bool) :
    (traceFlagMap K n M).r0 f = (traceSignedPairing K n M).along f := rfl

@[simp] theorem traceFlagMap_r1 {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (f : MixedTraceSlots K n × Bool) :
    (traceFlagMap K n M).r1 f =
      (traceSignedPairing K n M).around (traceNext K n) f := rfl

@[simp] theorem traceFlagMap_r2 {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (f : MixedTraceSlots K n × Bool) :
    (traceFlagMap K n M).r2 f = (traceSignedPairing K n M).across f := rfl

theorem traceFlagMap_r0_face {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (f : MixedTraceSlots K n × Bool) :
    ((traceFlagMap K n M).r0 f).1.1 = f.1.1 := by
  rcases f with ⟨t, b⟩
  rfl

theorem traceFlagMap_r1_face {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (f : MixedTraceSlots K n × Bool) :
    ((traceFlagMap K n M).r1 f).1.1 = f.1.1 := by
  rcases f with ⟨t, b⟩
  cases b
  · exact traceNext_symm_face K n t
  · exact traceNext_face K n t

/-- The factor color belongs to the side occurrence. -/
def traceFlagColor {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (f : MixedTraceSlots K n × Bool) : Fin K := slotColor K n f.1

theorem traceFlagColor_r0 {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (f : MixedTraceSlots K n × Bool) :
    traceFlagColor K n ((traceFlagMap K n M).r0 f) = traceFlagColor K n f := by
  rcases f with ⟨t, b⟩
  rfl

theorem traceFlagColor_r2_of_compatible {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M)
    (f : MixedTraceSlots K n × Bool) :
    traceFlagColor K n ((traceFlagMap K n M).r2 f) = traceFlagColor K n f := by
  change slotColor K n (M.partner f.1) = slotColor K n f.1
  exact (h f.1).symm

/-- Each nonzero Wick term assigns one factor color to an entire graph
edge.  The proof uses the actual color compatibility test in the Gaussian
quotient sum. -/
def traceEdgeColor {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M) :
    (traceFlagMap K n M).Edge → Fin K :=
  Quotient.lift (traceFlagColor K n) (by
    intro f g hr
    change Relation.EqvGen
      (fun x y : MixedTraceSlots K n × Bool =>
        (traceFlagMap K n M).r0 x = y ∨ (traceFlagMap K n M).r2 x = y) f g at hr
    induction hr with
    | rel x y hr =>
        rcases hr with h0 | h2
        · subst y
          exact traceFlagColor_r0 K n M x
        · subst y
          exact (traceFlagColor_r2_of_compatible K n M h x).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

@[simp] theorem traceEdgeColor_mk {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M)
    (f : MixedTraceSlots K n × Bool) :
    traceEdgeColor K n M h
        (Quotient.mk (traceFlagMap K n M).edgeSetoid f) =
      slotColor K n f.1 := rfl

/-- A face orbit carries the label of its original trace.  This remains a
well-defined map even when an empty trace has no flags and therefore no face
orbit; the original face-label type retains that empty trace separately. -/
def traceFlagFaceLabel {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) :
    (traceFlagMap K n M).Face → Fin s :=
  Quotient.lift (fun f : MixedTraceSlots K n × Bool => f.1.1) (by
    intro f g h
    change Relation.EqvGen
      (fun x y : MixedTraceSlots K n × Bool =>
        (traceFlagMap K n M).r0 x = y ∨ (traceFlagMap K n M).r1 x = y) f g at h
    induction h with
    | rel x y h =>
        rcases h with h | h
        · subst y
          exact traceFlagMap_r0_face K n M x
        · subst y
          exact (traceFlagMap_r1_face K n M x).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

@[simp] theorem traceFlagFaceLabel_mk {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (f : MixedTraceSlots K n × Bool) :
    traceFlagFaceLabel K n M
        (Quotient.mk (traceFlagMap K n M).faceSetoid f) = f.1.1 := rfl

/-- The first endpoint of the literal ordered trace word, at factor level
zero, selects a representative of each nonempty face orbit. -/
def traceFaceMark {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (j : Fin s) (h : 0 < (traceLetters K (n j)).length) :
    MixedTraceSlots K n × Bool :=
  (toLex ⟨j, ⟨0, h⟩⟩, false)

@[simp] theorem traceFaceMark_face {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (j : Fin s) (h : 0 < (traceLetters K (n j)).length) :
    (traceFaceMark K n j h).1.1 = j := rfl

@[simp] theorem traceFlagFaceLabel_mark {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (j : Fin s) (h : 0 < (traceLetters K (n j)).length) :
    traceFlagFaceLabel K n M
        (Quotient.mk (traceFlagMap K n M).faceSetoid (traceFaceMark K n j h)) = j :=
  traceFaceMark_face K n j h

theorem traceWordLength_pos_of_pos {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin s) :
    0 < (traceLetters K (n j)).length := by
  rw [length_traceLetters]
  exact Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hK) (hn j)

/-- The literal mixed trace word has `2 K` matrix letters per trace power.
This counts side occurrences before Wick pairing. -/
theorem card_mixedTraceSlots {s : ℕ} (K : ℕ) (n : Fin s → ℕ) :
    Fintype.card (MixedTraceSlots K n) = 2 * K * ∑ j : Fin s, n j := by
  calc
    Fintype.card (MixedTraceSlots K n) =
        ∑ j : Fin s, (traceLetters K (n j)).length := by
          simp only [MixedTraceSlots, Fintype.card_lex, Fintype.card_sigma,
            Fintype.card_fin]
    _ = ∑ j : Fin s, 2 * K * n j := by simp only [length_traceLetters]
    _ = 2 * K * ∑ j : Fin s, n j := by rw [Finset.mul_sum]

/-- `false` is before the letter and `true` is after it in face order. -/
def traceFlagCorner {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (f : MixedTraceSlots K n × Bool) : ExtendedTraceCorners K n :=
  if f.2 then afterCorner K n f.1 else beforeCorner K n f.1

@[simp] theorem traceFlagCorner_start {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (t : MixedTraceSlots K n) :
    traceFlagCorner K n (t, false) = beforeCorner K n t := rfl

@[simp] theorem traceFlagCorner_end {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (t : MixedTraceSlots K n) :
    traceFlagCorner K n (t, true) = afterCorner K n t := rfl

@[simp] theorem traceFaceMark_corner {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (j : Fin s) (h : 0 < (traceLetters K (n j)).length) :
    traceFlagCorner K n (traceFaceMark K n j h) = startCorner K n j := rfl

/-- The flag at a row endpoint, expressed in polygon orientation. -/
def rowFlag {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (t : MixedTraceSlots K n) : MixedTraceSlots K n × Bool :=
  (t, traceTranspose K n t)

/-- The flag at a column endpoint, expressed in polygon orientation. -/
def colFlag {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (t : MixedTraceSlots K n) : MixedTraceSlots K n × Bool :=
  (t, !(traceTranspose K n t))

@[simp] theorem rowFlag_corner {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (t : MixedTraceSlots K n) :
    traceFlagCorner K n (rowFlag K n t) = rowCorner K n t := rfl

@[simp] theorem colFlag_corner {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (t : MixedTraceSlots K n) :
    traceFlagCorner K n (colFlag K n t) = colCorner K n t := by
  change (if !(traceTranspose K n t) then afterCorner K n t else beforeCorner K n t) =
    (if traceTranspose K n t then beforeCorner K n t else afterCorner K n t)
  cases traceTranspose K n t <;> rfl

@[simp] theorem rowFlag_across {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (t : MixedTraceSlots K n) :
    (traceSignedPairing K n M).across (rowFlag K n t) =
      rowFlag K n (M.partner t) := by
  change (M.partner t,
      Bool.xor (Bool.xor (traceTranspose K n t) (traceTranspose K n t))
        (traceTranspose K n (M.partner t))) =
      (M.partner t, traceTranspose K n (M.partner t))
  cases traceTranspose K n t <;>
    cases traceTranspose K n (M.partner t) <;> rfl

@[simp] theorem colFlag_across {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (t : MixedTraceSlots K n) :
    (traceSignedPairing K n M).across (colFlag K n t) =
      colFlag K n (M.partner t) := by
  change (M.partner t,
      Bool.xor (Bool.xor (!(traceTranspose K n t)) (traceTranspose K n t))
        (traceTranspose K n (M.partner t))) =
      (M.partner t, !(traceTranspose K n (M.partner t)))
  cases traceTranspose K n t <;>
    cases traceTranspose K n (M.partner t) <;> rfl

/-- The two classes of real Wick endpoint equalities are precisely the two
flag identifications across each signed strip. -/
def signedWickRelation {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (u v : ExtendedTraceCorners K n) : Prop :=
  ∃ f : MixedTraceSlots K n × Bool,
    traceFlagCorner K n f = u ∧
      traceFlagCorner K n ((traceSignedPairing K n M).across f) = v

theorem flag_eq_row_or_col {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (f : MixedTraceSlots K n × Bool) :
    f = rowFlag K n f.1 ∨ f = colFlag K n f.1 := by
  rcases f with ⟨t, b⟩
  cases b <;> cases h : traceTranspose K n t <;>
    simp [rowFlag, colFlag, h]

theorem signedWickRelation_iff {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (u v : ExtendedTraceCorners K n) :
    signedWickRelation K n M u v ↔
      (∃ t, rowCorner K n t = u ∧ rowCorner K n (M.partner t) = v) ∨
        (∃ t, colCorner K n t = u ∧ colCorner K n (M.partner t) = v) := by
  constructor
  · rintro ⟨f, hu, hv⟩
    rcases f with ⟨t, b⟩
    rcases flag_eq_row_or_col K n (t, b) with hrow | hcol
    · rw [hrow, rowFlag_corner] at hu
      rw [hrow, rowFlag_across, rowFlag_corner] at hv
      exact Or.inl ⟨t, hu, hv⟩
    · rw [hcol, colFlag_corner] at hu
      rw [hcol, colFlag_across, colFlag_corner] at hv
      exact Or.inr ⟨t, hu, hv⟩
  · intro h
    rcases h with ⟨t, hu, hv⟩ | ⟨t, hu, hv⟩
    · exact ⟨rowFlag K n t, by simpa using hu, by simpa using hv⟩
    · exact ⟨colFlag K n t, by simpa using hu, by simpa using hv⟩

/-- The endpoint relation generated by literal trace closure and signed
Wick strip gluing.  It remains meaningful when a face has no slots. -/
def signedTraceVertexRelation {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (u v : ExtendedTraceCorners K n) : Prop :=
  (∃ j : Fin s, finalCorner K n j = u ∧ startCorner K n j = v) ∨
    signedWickRelation K n M u v

def signedTraceVertexSetoid {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) :
    Setoid (ExtendedTraceCorners K n) :=
  Relation.EqvGen.setoid (signedTraceVertexRelation K n M)

noncomputable instance signedTraceVertexFintype {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) :
    Fintype (Quotient (signedTraceVertexSetoid K n M)) := Fintype.ofFinite _

theorem traceFinal_start_related {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) (j : Fin s) :
    (signedTraceVertexSetoid K n M).r
      (finalCorner K n j) (startCorner K n j) := by
  exact Relation.EqvGen.rel _ _ (Or.inl ⟨j, rfl, rfl⟩)

theorem traceFlagCorner_across_related {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (f : MixedTraceSlots K n × Bool) :
    (signedTraceVertexSetoid K n M).r
      (traceFlagCorner K n f)
      (traceFlagCorner K n ((traceSignedPairing K n M).across f)) := by
  exact Relation.EqvGen.rel _ _ (Or.inr ⟨f, rfl, rfl⟩)

theorem traceAfter_nextBefore_related {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (t : MixedTraceSlots K n) :
    (signedTraceVertexSetoid K n M).r
      (afterCorner K n t) (beforeCorner K n (traceNext K n t)) := by
  rcases traceNext_corner_eq_or_closure K n t with heq | ⟨j, _, hf, hs⟩
  · rw [heq]
  · rw [hf, hs]
    exact traceFinal_start_related K n M j

/-- Crossing a face corner preserves the signed endpoint vertex class,
including the step from the final corner back to the initial corner. -/
theorem traceFlagCorner_r1_related {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (f : MixedTraceSlots K n × Bool) :
    (signedTraceVertexSetoid K n M).r
      (traceFlagCorner K n f)
      (traceFlagCorner K n ((traceFlagMap K n M).r1 f)) := by
  rcases f with ⟨t, b⟩
  cases b
  · have h := traceAfter_nextBefore_related K n M ((traceNext K n).symm t)
    have hnext : traceNext K n ((traceNext K n).symm t) = t :=
      (traceNext K n).apply_symm_apply t
    rw [hnext] at h
    simpa only [traceFlagCorner_start, traceFlagMap_r1,
      SignedPairing.around_start, traceFlagCorner_end] using
      (signedTraceVertexSetoid K n M).symm h
  · simpa only [traceFlagCorner_end, traceFlagMap_r1,
      SignedPairing.around_end, traceFlagCorner_start] using
      traceAfter_nextBefore_related K n M t

/-- Every actual flag vertex has its corresponding endpoint vertex class.
The map handles empty traces by allowing endpoint vertices with no flags. -/
def traceFlagVertexToSignedVertex {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) :
    (traceFlagMap K n M).Vertex →
      Quotient (signedTraceVertexSetoid K n M) :=
  Quotient.lift
    (fun f : MixedTraceSlots K n × Bool =>
      Quotient.mk (signedTraceVertexSetoid K n M) (traceFlagCorner K n f)) (by
    intro f g h
    apply Quotient.sound
    change Relation.EqvGen
      (fun x y : MixedTraceSlots K n × Bool =>
        (traceFlagMap K n M).r1 x = y ∨ (traceFlagMap K n M).r2 x = y) f g at h
    induction h with
    | rel x y h =>
        rcases h with h | h
        · subst y
          exact traceFlagCorner_r1_related K n M x
        · subst y
          simpa only [traceFlagMap_r2] using traceFlagCorner_across_related K n M x
    | refl => exact (signedTraceVertexSetoid K n M).refl _
    | symm _ _ _ ih => exact (signedTraceVertexSetoid K n M).symm ih
    | trans _ _ _ _ _ ih₁ ih₂ =>
        exact (signedTraceVertexSetoid K n M).trans ih₁ ih₂)

@[simp] theorem traceFlagVertexToSignedVertex_mk {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (f : MixedTraceSlots K n × Bool) :
    traceFlagVertexToSignedVertex K n M
        (Quotient.mk (traceFlagMap K n M).vertexSetoid f) =
      Quotient.mk (signedTraceVertexSetoid K n M) (traceFlagCorner K n f) := rfl

/-- The signed-strip presentation imposes exactly the original Wick row and
column identifications, with the same trace closure generators. -/
theorem signedTraceVertexRelation_iff_endpointRelation {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (u v : ExtendedTraceCorners K n) :
    signedTraceVertexRelation K n M u v ↔
      WickQuotient.endpointRelation (finalCorner K n) (startCorner K n)
        (rowCorner K n) (colCorner K n) M u v := by
  simp only [signedTraceVertexRelation, WickQuotient.endpointRelation,
    signedWickRelation_iff]

/-- The faithful signed-flag endpoint encoding has literally the same vertex
equivalence relation as the exact Gaussian Wick quotient.  Empty trace words
still contribute their own isolated corner class. -/
theorem signedTraceVertexSetoid_eq_traceEndpointSetoid {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) :
    signedTraceVertexSetoid K n M =
      WickQuotient.traceEndpointSetoid K n M := by
  have hrel : signedTraceVertexRelation K n M =
      WickQuotient.endpointRelation (finalCorner K n) (startCorner K n)
        (rowCorner K n) (colCorner K n) M := by
    funext u v
    exact propext (signedTraceVertexRelation_iff_endpointRelation K n M u v)
  simp only [signedTraceVertexSetoid, WickQuotient.traceEndpointSetoid,
    WickQuotient.endpointSetoid, hrel]

theorem signedTraceVertexCount_eq_traceVertexCount {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) :
    Fintype.card (Quotient (signedTraceVertexSetoid K n M)) =
      WickQuotient.traceVertexCount K n M := by
  simpa only [signedTraceVertexSetoid_eq_traceEndpointSetoid,
    WickQuotient.traceVertexCount]

/-- Keep the given trace label on each individual polygon-side occurrence. -/
def traceFace {s : ℕ} (K : ℕ) (n : Fin s → ℕ) :
    MixedTraceSlots K n → Fin s := fun t => t.1

def traceFaceMatching {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) :=
  Cumulants.PairingComponents.matchingOfFaceMap (traceFace K n) M

/-- Crossing a Wick strip joins the same two face labels as the literal
matching edge, including for a twisted strip or a loop edge. -/
def AcrossFaceAdjacent {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (a b : Fin s) : Prop :=
  ∃ f : MixedTraceSlots K n × Bool,
    f.1.1 = a ∧ ((traceSignedPairing K n M).across f).1.1 = b

theorem traceFaceAdjacent_iff_across {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (a b : Fin s) :
    Cumulants.PairingComponents.FaceAdjacent (traceFaceMatching K n M) a b ↔
      AcrossFaceAdjacent K n M a b := by
  unfold traceFaceMatching
  rw [Cumulants.PairingComponents.faceAdjacent_matchingOfFaceMap_iff]
  constructor
  · rintro ⟨t, ht1, ht2⟩
    refine ⟨(t, false), ht1, ?_⟩
    change (M.partner t).1 = b
    exact ht2
  · rintro ⟨f, hf1, hf2⟩
    refine ⟨f.1, hf1, ?_⟩
    change (M.partner f.1).1 = b at hf2
    exact hf2

/-- Connected components of face labels are generated by actual signed
strip crossings.  Faces with no slots stay as isolated components. -/
theorem traceFaceRelated_iff_acrossReachable {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (a b : Fin s) :
    Cumulants.PairingComponents.FaceRelated (traceFaceMatching K n M) a b ↔
      Relation.EqvGen (AcrossFaceAdjacent K n M) a b := by
  have hrel :
      Cumulants.PairingComponents.FaceAdjacent (traceFaceMatching K n M) =
        AcrossFaceAdjacent K n M := by
    funext x y
    exact propext (traceFaceAdjacent_iff_across K n M x y)
  simp only [Cumulants.PairingComponents.FaceRelated, hrel]

def traceFaceComponentPartition {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) :=
  Cumulants.PairingComponents.componentPartition (traceFaceMatching K n M)

end
end GinibreProducts.Ribbon
