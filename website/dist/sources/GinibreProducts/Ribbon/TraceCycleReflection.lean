import GinibreProducts.Ribbon.TraceFaceReflection
import Mathlib.SetTheory.Cardinal.NatCard

/-!
The set of eligible cross-face pairs is the same after reflecting the second face.
Its transpose role toggles, pairing the two sectors of zero-defect matchings.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon
noncomputable section

open TraceExpansion Probability Probability.WickMatching Cumulants

/-- The literal relative transpose role on one actual Wick pair. -/
def tracePairRole {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : PerfectMatching (MixedTraceSlots K n)) (t : MixedTraceSlots K n) : Bool :=
  Bool.xor (traceTranspose K n t) (traceTranspose K n (M.partner t))

/-- The role toggles on an actual first-to-second pair when the second
literal trace word is reflected. -/
theorem tracePairRole_reflect_of_crossPair (K : ℕ) (n : Fin 2 → ℕ)
    (M : PerfectMatching (MixedTraceSlots K n)) (t : MixedTraceSlots K n)
    (ht : t.1 = 0) (hp : (M.partner t).1 = 1) :
    tracePairRole K n (traceReflectMatching K n 1 M) t = !(tracePairRole K n M t) := by
  have hfixed : traceReflectSlot K n (1 : Fin 2) t = t :=
    traceReflectSlot_of_ne K n 1 t (by rw [ht]; decide)
  unfold tracePairRole
  rw [traceReflectMatching_partner, hfixed, traceTranspose_reflectSlot]
  have hbit : traceReflectBit K n (1 : Fin 2) (M.partner t) = true := by
    simp [traceReflectBit, hp]
  rw [hbit]
  cases traceTranspose K n t <;> cases traceTranspose K n (M.partner t) <;> rfl

/-- The exact compatible connected two-face Wick sector of graph defect zero. -/
abbrev TraceTwoFaceZeroMatching (K : ℕ) (n : Fin 2 → ℕ) :=
  {M : CompatibleTraceConnectedMatching K n // (traceGraph K n M.1.1).defect = 0}

/-- An original first-to-second cross-face pair. -/
def traceTwoFaceCrossPair (K : ℕ) (n : Fin 2 → ℕ) (M : TraceTwoFaceZeroMatching K n) :
    {t : MixedTraceSlots K n // t.1 = 0 ∧ (M.1.1.1.partner t).1 = 1} :=
  ⟨Classical.choose (traceMatchingConnected_two_exists_crossPair K n M.1.1.1 M.1.1.2),
    Classical.choose_spec (traceMatchingConnected_two_exists_crossPair K n M.1.1.1 M.1.1.2)⟩

def traceTwoFaceRole (K : ℕ) (n : Fin 2 → ℕ) (M : TraceTwoFaceZeroMatching K n) : Bool :=
  tracePairRole K n M.1.1.1 (traceTwoFaceCrossPair K n M).val

/-- Reflection restricted to the actual zero-defect sector. -/
def traceReflectTwoFaceZero (K : ℕ) (n : Fin 2 → ℕ)
    (M : TraceTwoFaceZeroMatching K n) : TraceTwoFaceZeroMatching K n :=
  ⟨traceReflectCompatibleConnectedEquiv K n 1 M.val, by
    change (traceGraph K n (traceReflectMatching K n 1 M.1.1.1)).defect = 0
    rw [traceReflectMatching_graphDefect]
    exact M.property⟩

@[simp] theorem traceReflectTwoFaceZero_matching (K : ℕ) (n : Fin 2 → ℕ)
    (M : TraceTwoFaceZeroMatching K n) :
    (traceReflectTwoFaceZero K n M).1.1.1 = traceReflectMatching K n 1 M.1.1.1 := rfl

@[simp] theorem traceReflectTwoFaceZero_apply_apply (K : ℕ) (n : Fin 2 → ℕ)
    (M : TraceTwoFaceZeroMatching K n) :
    traceReflectTwoFaceZero K n (traceReflectTwoFaceZero K n M) = M := by
  apply Subtype.ext
  exact traceReflectCompatibleConnectedEquiv_apply_apply K n 1 M.val

private theorem choose_eq_of_pred_eq {α : Type*} {p q : α → Prop}
    (h : p = q) (hp : ∃ x, p x) (hq : ∃ x, q x) :
    Classical.choose hp = Classical.choose hq := by
  subst q
  rfl

private theorem traceTwoFaceCrossPair_reflect (K : ℕ) (n : Fin 2 → ℕ)
    (M : TraceTwoFaceZeroMatching K n) :
    (traceTwoFaceCrossPair K n (traceReflectTwoFaceZero K n M)).val =
      (traceTwoFaceCrossPair K n M).val := by
  unfold traceTwoFaceCrossPair
  dsimp only
  apply choose_eq_of_pred_eq
  funext t
  apply propext
  by_cases ht : t.1 = 0
  · have hfixed : traceReflectSlot K n (1 : Fin 2) t = t :=
      traceReflectSlot_of_ne K n 1 t (by rw [ht]; decide)
    simp only [traceReflectTwoFaceZero_matching, traceReflectMatching_partner, hfixed,
      traceReflectSlot_face]
  · simp only [ht, false_and]

theorem traceTwoFaceRole_reflect (K : ℕ) (n : Fin 2 → ℕ)
    (M : TraceTwoFaceZeroMatching K n) :
    traceTwoFaceRole K n (traceReflectTwoFaceZero K n M) = !(traceTwoFaceRole K n M) := by
  unfold traceTwoFaceRole
  rw [traceTwoFaceCrossPair_reflect, traceReflectTwoFaceZero_matching]
  exact tracePairRole_reflect_of_crossPair K n M.1.1.1 _
    (traceTwoFaceCrossPair K n M).property.1 (traceTwoFaceCrossPair K n M).property.2

def traceTwoFaceApplyRole (K : ℕ) (n : Fin 2 → ℕ) (b : Bool)
    (M : TraceTwoFaceZeroMatching K n) : TraceTwoFaceZeroMatching K n :=
  if b then traceReflectTwoFaceZero K n M else M

@[simp] theorem traceTwoFaceApplyRole_apply_apply (K : ℕ) (n : Fin 2 → ℕ)
    (b : Bool) (M : TraceTwoFaceZeroMatching K n) :
    traceTwoFaceApplyRole K n b (traceTwoFaceApplyRole K n b M) = M := by
  cases b <;> simp [traceTwoFaceApplyRole]

/-- The actual false-tag sub-sector, with no additional cycle or core witness. -/
abbrev TraceTwoFaceFalseMatching (K : ℕ) (n : Fin 2 → ℕ) :=
  {M : TraceTwoFaceZeroMatching K n // traceTwoFaceRole K n M = false}

def traceTwoFaceNormalize (K : ℕ) (n : Fin 2 → ℕ)
    (M : TraceTwoFaceZeroMatching K n) : TraceTwoFaceFalseMatching K n :=
  ⟨traceTwoFaceApplyRole K n (traceTwoFaceRole K n M) M, by
    cases hrole : traceTwoFaceRole K n M <;>
      simp [traceTwoFaceApplyRole, hrole, traceTwoFaceRole_reflect]⟩

/-- Each original two-face zero-defect matching is exactly one orientation
of a false-tag matching. The inverse reflects precisely when the tag is true. -/
def traceTwoFaceOrientationEquiv (K : ℕ) (n : Fin 2 → ℕ) :
    TraceTwoFaceZeroMatching K n ≃ Bool × TraceTwoFaceFalseMatching K n where
  toFun M := (traceTwoFaceRole K n M, traceTwoFaceNormalize K n M)
  invFun p := traceTwoFaceApplyRole K n p.1 p.2.val
  left_inv M := by
    change traceTwoFaceApplyRole K n (traceTwoFaceRole K n M)
      (traceTwoFaceApplyRole K n (traceTwoFaceRole K n M) M) = M
    exact traceTwoFaceApplyRole_apply_apply K n _ M
  right_inv p := by
    rcases p with ⟨b, A⟩
    have hrole : traceTwoFaceRole K n (traceTwoFaceApplyRole K n b A.val) = b := by
      cases b <;> simp [traceTwoFaceApplyRole, traceTwoFaceRole_reflect, A.property]
    refine Prod.ext hrole (Subtype.ext ?_)
    change traceTwoFaceApplyRole K n (traceTwoFaceRole K n (traceTwoFaceApplyRole K n b A.val))
      (traceTwoFaceApplyRole K n b A.val) = A.val
    rw [hrole, traceTwoFaceApplyRole_apply_apply]

/-- The Boolean factor counts distinct original matching occurrences. -/
theorem card_traceTwoFaceZeroMatching (K : ℕ) (n : Fin 2 → ℕ) :
    Nat.card (TraceTwoFaceZeroMatching K n) = 2 * Nat.card (TraceTwoFaceFalseMatching K n) := by
  calc
    Nat.card (TraceTwoFaceZeroMatching K n) =
        Nat.card (Bool × TraceTwoFaceFalseMatching K n) :=
      Nat.card_congr (traceTwoFaceOrientationEquiv K n)
    _ = 2 * Nat.card (TraceTwoFaceFalseMatching K n) := by
      rw [Nat.card_prod]
      simp

end
end GinibreProducts.Ribbon
