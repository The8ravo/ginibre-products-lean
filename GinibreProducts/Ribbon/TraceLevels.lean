import GinibreProducts.Ribbon.TraceGluing
import GinibreProducts.Ribbon.WordLevel
import Lean.Elab.Tactic.Omega

/-!
# Matrix-factor levels on actual signed trace flags

The ordered Ginibre word rises from level `0` to `K` and returns to `0`.
At a side of factor color `c`, the raw row is at level `c` and the raw
column at level `c+1`, independently of whether the letter is transposed.
The Boolean endpoint in the signed flag records exactly this raw endpoint.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section
open TraceExpansion

/-- The level of an endpoint flag in the ordered product of `K` factors. -/
def traceFlagLevelNat {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (f : MixedTraceSlots K n × Bool) : ℕ :=
  (slotColor K n f.1).val +
    Bool.toNat ((traceSignedPairing K n M).rawEndpoint f)

theorem traceFlagLevelNat_le {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (f : MixedTraceSlots K n × Bool) :
    traceFlagLevelNat K n M f ≤ K := by
  have hc := (slotColor K n f.1).isLt
  cases he : (traceSignedPairing K n M).rawEndpoint f <;>
    simp [traceFlagLevelNat, he] <;> omega

/-- The actual level takes values from `0` through `K`. -/
def traceFlagLevel {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (f : MixedTraceSlots K n × Bool) : Fin (K + 1) :=
  ⟨traceFlagLevelNat K n M f, Nat.lt_succ_of_le (traceFlagLevelNat_le K n M f)⟩

@[simp] theorem traceFlagLevel_val {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (f : MixedTraceSlots K n × Bool) :
    (traceFlagLevel K n M f).val = traceFlagLevelNat K n M f := rfl

@[simp] theorem traceFlagLevelNat_rowFlag {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (t : MixedTraceSlots K n) :
    traceFlagLevelNat K n M (rowFlag K n t) = (slotColor K n t).val := by
  change (slotColor K n t).val + Bool.toNat
      (Bool.xor (traceTranspose K n t) (traceTranspose K n t)) = _
  cases traceTranspose K n t <;> rfl

@[simp] theorem traceFlagLevelNat_colFlag {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (t : MixedTraceSlots K n) :
    traceFlagLevelNat K n M (colFlag K n t) = (slotColor K n t).val + 1 := by
  change (slotColor K n t).val + Bool.toNat
      (Bool.xor (!(traceTranspose K n t)) (traceTranspose K n t)) = _
  cases traceTranspose K n t <;> rfl

/-- Real Wick gluing preserves raw row/column endpoints and, for a
color-compatible matching, preserves factor level as well. -/
theorem traceFlagLevelNat_r2_of_compatible {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M)
    (f : MixedTraceSlots K n × Bool) :
    traceFlagLevelNat K n M ((traceFlagMap K n M).r2 f) =
      traceFlagLevelNat K n M f := by
  have hc := traceFlagColor_r2_of_compatible K n M h f
  change slotColor K n (((traceSignedPairing K n M).across f).1) =
    slotColor K n f.1 at hc
  unfold traceFlagLevelNat
  rw [traceFlagMap_r2, hc, SignedPairing.rawEndpoint_across]

theorem traceFlagLevel_r2_of_compatible {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M)
    (f : MixedTraceSlots K n × Bool) :
    traceFlagLevel K n M ((traceFlagMap K n M).r2 f) =
      traceFlagLevel K n M f := by
  apply Fin.ext
  exact traceFlagLevelNat_r2_of_compatible K n M h f

/-- The literal ordered Gram word has the same level on both sides of every
face corner, including the cyclic closing corner of each trace. -/
theorem traceFlagLevelNat_r1 {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (f : MixedTraceSlots K n × Bool) :
    traceFlagLevelNat K n M ((traceFlagMap K n M).r1 f) =
      traceFlagLevelNat K n M f := by
  exact traceFlagLevel_r1_raw K n M f

theorem traceFlagLevel_r1 {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (f : MixedTraceSlots K n × Bool) :
    traceFlagLevel K n M ((traceFlagMap K n M).r1 f) =
      traceFlagLevel K n M f := by
  apply Fin.ext
  exact traceFlagLevelNat_r1 K n M f

/-- Each actual vertex of a color-compatible real Wick map inherits one
well-defined matrix-factor level. -/
def traceVertexLevel {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M) :
    (traceFlagMap K n M).Vertex → Fin (K + 1) :=
  Quotient.lift (traceFlagLevel K n M) (by
    intro f g hr
    change Relation.EqvGen
      (fun x y : MixedTraceSlots K n × Bool =>
        (traceFlagMap K n M).r1 x = y ∨
          (traceFlagMap K n M).r2 x = y) f g at hr
    induction hr with
    | rel x y hxy =>
        rcases hxy with hxy | hxy
        · subst y
          exact (traceFlagLevel_r1 K n M x).symm
        · subst y
          exact (traceFlagLevel_r2_of_compatible K n M h x).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

@[simp] theorem traceVertexLevel_mk {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M)
    (f : MixedTraceSlots K n × Bool) :
    traceVertexLevel K n M h
        (Quotient.mk (traceFlagMap K n M).vertexSetoid f) =
      traceFlagLevel K n M f := rfl

@[simp] theorem traceVertexLevel_rowFlag {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M)
    (t : MixedTraceSlots K n) :
    (traceVertexLevel K n M h
      (Quotient.mk (traceFlagMap K n M).vertexSetoid
        (rowFlag K n t))).val = (slotColor K n t).val := by
  simp only [traceVertexLevel_mk, traceFlagLevel_val, traceFlagLevelNat_rowFlag]

@[simp] theorem traceVertexLevel_colFlag {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M)
    (t : MixedTraceSlots K n) :
    (traceVertexLevel K n M h
      (Quotient.mk (traceFlagMap K n M).vertexSetoid
        (colFlag K n t))).val = (slotColor K n t).val + 1 := by
  simp only [traceVertexLevel_mk, traceFlagLevel_val, traceFlagLevelNat_colFlag]

/-- The same side joins levels `c` and `c+1`, with orientation determined by
its transpose flag. No positivity of trace powers is needed. -/
theorem traceSideLevel_unit_step {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (t : MixedTraceSlots K n) :
    traceFlagLevelNat K n M (t, false) + 1 =
        traceFlagLevelNat K n M (t, true) ∨
      traceFlagLevelNat K n M (t, true) + 1 =
        traceFlagLevelNat K n M (t, false) := by
  change (slotColor K n t).val + Bool.toNat
      (Bool.xor false (traceTranspose K n t)) + 1 =
      (slotColor K n t).val + Bool.toNat
        (Bool.xor true (traceTranspose K n t)) ∨
    (slotColor K n t).val + Bool.toNat
      (Bool.xor true (traceTranspose K n t)) + 1 =
      (slotColor K n t).val + Bool.toNat
        (Bool.xor false (traceTranspose K n t))
  cases traceTranspose K n t <;> simp

/-- The two actual vertices at the ends of a polygon-side occurrence are
adjacent levels of the product chain. -/
theorem traceSideVertexLevel_unit_step {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (h : WickQuotient.traceColorCompatible K n M)
    (t : MixedTraceSlots K n) :
    (traceVertexLevel K n M h
        (Quotient.mk (traceFlagMap K n M).vertexSetoid (t, false))).val + 1 =
      (traceVertexLevel K n M h
        (Quotient.mk (traceFlagMap K n M).vertexSetoid (t, true))).val ∨
    (traceVertexLevel K n M h
        (Quotient.mk (traceFlagMap K n M).vertexSetoid (t, true))).val + 1 =
      (traceVertexLevel K n M h
        (Quotient.mk (traceFlagMap K n M).vertexSetoid (t, false))).val := by
  simpa only [traceVertexLevel_mk, traceFlagLevel_val] using
    traceSideLevel_unit_step K n M t

end
end GinibreProducts.Ribbon

