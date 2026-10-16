import GinibreProducts.Ribbon.TraceGluing
import Mathlib.Data.Fintype.Card

/-!
# Face orbits of the actual signed Wick flag map

The two face moves run along a matrix side and across the next polygon
corner.  Consequently a nonempty trace word contributes exactly one face
orbit.  An empty trace word has no flags and hence no flag-map face.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

noncomputable section
open TraceExpansion

/-- The face involution `r0` interchanges the two endpoints of one slot. -/
theorem traceFlagFace_along {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (t : MixedTraceSlots K n) (b : Bool) :
    (traceFlagMap K n M).faceSetoid (t, b) (t, !b) := by
  exact (traceFlagMap K n M).face_r0 (t, b)

/-- The face involution `r1` passes from the end of a slot to the beginning
of its cyclic successor. -/
theorem traceFlagFace_around_end {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (t : MixedTraceSlots K n) :
    (traceFlagMap K n M).faceSetoid
      (t, true) (traceNext K n t, false) := by
  exact (traceFlagMap K n M).face_r1 (t, true)

theorem traceFlagFace_next {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (t : MixedTraceSlots K n) :
    (traceFlagMap K n M).faceSetoid
      (t, false) (traceNext K n t, false) := by
  exact ((traceFlagMap K n M).faceSetoid.trans
    (traceFlagFace_along K n M t false)
    (traceFlagFace_around_end K n M t))

theorem traceFlagFace_iterate {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (t : MixedTraceSlots K n) (m : ℕ) :
    (traceFlagMap K n M).faceSetoid
      (t, false) ((traceNext K n)^[m] t, false) := by
  induction m with
  | zero => exact (traceFlagMap K n M).faceSetoid.refl _
  | succ m ih =>
      rw [Function.iterate_succ', Function.comp_apply]
      exact (traceFlagMap K n M).faceSetoid.trans ih
        (traceFlagFace_next K n M ((traceNext K n)^[m] t))

/-- Every flag lies in the face orbit of its slot's start flag. -/
theorem traceFlagFace_to_start {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (t : MixedTraceSlots K n) (b : Bool) :
    (traceFlagMap K n M).faceSetoid (t, b) (t, false) := by
  cases b with
  | false => exact (traceFlagMap K n M).faceSetoid.refl _
  | true => exact traceFlagFace_along K n M t true

/-- The flag-map face orbit relation is exactly equality of trace labels.
No positivity is needed: empty trace words contribute no flags to either
side of this equivalence. -/
theorem traceFlagFaceSetoid_iff_faceLabel {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (f g : MixedTraceSlots K n × Bool) :
    (traceFlagMap K n M).faceSetoid f g ↔ f.1.1 = g.1.1 := by
  constructor
  · intro h
    have hq := congrArg (traceFlagFaceLabel K n M) (Quotient.sound h)
    simpa only [traceFlagFaceLabel_mk] using hq
  · intro h
    rcases f with ⟨t, b⟩
    rcases g with ⟨u, c⟩
    change t.1 = u.1 at h
    obtain ⟨m, hm⟩ := traceNext_reaches_same_face K n t u h
    have hcycle : (traceFlagMap K n M).faceSetoid
        (t, false) (u, false) := by
      simpa only [hm] using traceFlagFace_iterate K n M t m
    exact (traceFlagMap K n M).faceSetoid.trans
      (traceFlagFace_to_start K n M t b)
      ((traceFlagMap K n M).faceSetoid.trans hcycle
        ((traceFlagMap K n M).faceSetoid.symm
          (traceFlagFace_to_start K n M u c)))

/-- A flag-map face always comes from a trace word that has at least one
letter. -/
theorem traceFlagFaceLabel_nonempty {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (q : (traceFlagMap K n M).Face) :
    0 < (traceLetters K (n (traceFlagFaceLabel K n M q))).length := by
  refine Quotient.inductionOn q ?_
  intro f
  change 0 < (traceLetters K (n f.1.1)).length
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) f.1.2.isLt

/-- Nonempty trace indices are exactly the faces represented by flags. -/
def traceFlagFaceEquiv {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) :
    (traceFlagMap K n M).Face ≃
      {j : Fin s // 0 < (traceLetters K (n j)).length} where
  toFun q := ⟨traceFlagFaceLabel K n M q,
    traceFlagFaceLabel_nonempty K n M q⟩
  invFun j := Quotient.mk (traceFlagMap K n M).faceSetoid
    (traceFaceMark K n j.1 j.2)
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro f
    apply Quotient.sound
    apply (traceFlagFaceSetoid_iff_faceLabel K n M _ _).2
    rfl
  right_inv := by
    intro j
    apply Subtype.ext
    exact traceFlagFaceLabel_mark K n M j.1 j.2

instance traceFlagFaceFintype {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) :
    Fintype (traceFlagMap K n M).Face := Fintype.ofFinite _

theorem traceFlagFace_card {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) :
    Fintype.card (traceFlagMap K n M).Face =
      (Finset.univ.filter
        (fun j : Fin s => 0 < (traceLetters K (n j)).length)).card := by
  classical
  calc
    Fintype.card (traceFlagMap K n M).Face =
        Fintype.card {j : Fin s // 0 < (traceLetters K (n j)).length} :=
      Fintype.card_congr (traceFlagFaceEquiv K n M)
    _ = _ := Fintype.card_subtype _

theorem traceFlagFace_card_of_pos {s : ℕ} (K : ℕ)
    (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (hpos : ∀ j : Fin s, 0 < (traceLetters K (n j)).length) :
    Fintype.card (traceFlagMap K n M).Face = s := by
  rw [traceFlagFace_card]
  have hf : (Finset.univ.filter
      (fun j : Fin s => 0 < (traceLetters K (n j)).length)) = Finset.univ :=
    Finset.filter_true_of_mem (fun j _ => hpos j)
  rw [hf]
  simp

end
end GinibreProducts.Ribbon
