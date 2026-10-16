import GinibreProducts.Ribbon.TraceFaceReflection
import GinibreProducts.Ribbon.TracePruning
import GinibreProducts.Ribbon.PruningCrossFaces
import GinibreProducts.Ribbon.CyclePruning
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The two orientations of an actual two-face cycle sector

The tag is the relative transpose role on a literal cross-face Wick pair.
Its independence of that pair follows by pruning the actual graph to its
canonical nonempty two-core, where every incidence degree is two. Reflecting
the second trace face toggles the tag and preserves the exact Wick weight.
This gives a bijection onto a Boolean and the false-tag sector.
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

/-- The role is exactly the prescribed endpoint-role change across the
actual strip, independent of which endpoint flag was used. -/
theorem trace_stripRoleDifference {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : PerfectMatching (MixedTraceSlots K n)) (t : MixedTraceSlots K n) (b : Bool) :
    (traceFiniteOrientedRibbon K n M).orientation.stripRoleDifference (t, b) =
      tracePairRole K n M t := by
  change Bool.xor b
    (Bool.xor (Bool.xor b (traceTranspose K n t)) (traceTranspose K n (M.partner t))) =
      Bool.xor (traceTranspose K n t) (traceTranspose K n (M.partner t))
  cases b <;> cases traceTranspose K n t <;>
    cases traceTranspose K n (M.partner t) <;> rfl

/-- Actual connectivity of two trace labels forces both words, and their
common factor count, to be positive. -/
theorem traceMatchingConnected_two_pos (K : ℕ) (n : Fin 2 → ℕ)
    (M : PerfectMatching (MixedTraceSlots K n))
    (hconn : TraceMatchingConnected K n M) :
    0 < K ∧ ∀ j : Fin 2, 0 < n j := by
  obtain ⟨t, ht, hp⟩ := traceMatchingConnected_two_exists_crossPair K n M hconn
  have hlength (u : MixedTraceSlots K n) : 0 < 2 * K * n u.1 := by
    have h : 0 < (traceLetters K (n u.1)).length :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) u.2.isLt
    simpa only [length_traceLetters] using h
  have hzero : 0 < 2 * K * n 0 := by simpa only [ht] using hlength t
  have hone : 0 < 2 * K * n 1 := by simpa only [hp] using hlength (M.partner t)
  have hK : 0 < K := by
    have htwoK : 0 < 2 * K := pos_of_mul_pos_left hzero (Nat.zero_le _)
    exact pos_of_mul_pos_right htwoK (by decide)
  refine ⟨hK, ?_⟩
  intro j
  fin_cases j
  · exact pos_of_mul_pos_right hzero (Nat.zero_le _)
  · exact pos_of_mul_pos_right hone (Nat.zero_le _)

private theorem trace_crossPair_faces_ne {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : PerfectMatching (MixedTraceSlots K n)) (t : MixedTraceSlots K n)
    (hcross : t.1 ≠ (M.partner t).1) :
    (Quotient.mk (traceFlagMap K n M).faceSetoid (t, false) :
      (traceFlagMap K n M).Face) ≠
      Quotient.mk (traceFlagMap K n M).faceSetoid ((traceFlagMap K n M).r2 (t, false)) := by
  intro heq
  have h := (traceFlagFaceSetoid_iff_faceLabel K n M _ _).mp (Quotient.exact heq)
  change t.1 = (M.partner t).1 at h
  exact hcross h

/-- All first-to-second cross-face pairs have the same actual role in the
connected zero-defect sector. The contracting two-core is extracted here. -/
theorem tracePairRole_eq_of_crossPairs (K : ℕ) (n : Fin 2 → ℕ)
    (M : PerfectMatching (MixedTraceSlots K n))
    (hconn : TraceMatchingConnected K n M) (hzero : (traceGraph K n M).defect = 0)
    (t u : MixedTraceSlots K n)
    (ht : t.1 = 0) (hp : (M.partner t).1 = 1)
    (hu : u.1 = 0) (hq : (M.partner u).1 = 1) :
    tracePairRole K n M t = tracePairRole K n M u := by
  obtain ⟨hK, hn⟩ := traceMatchingConnected_two_pos K n M hconn
  let F := traceFiniteOrientedRibbon K n M
  have hconnF : F.graph.Connected :=
    traceGraph_connected_of_traceMatchingConnected K n M (by decide)
      (traceWordLength_pos_of_pos K n hK hn) hconn
  have hzeroF : F.graph.defect = 0 := hzero
  have hfull := (F.graph.connected_iff_isInducedConnected_univ).mp hconnF
  have hmore : Fintype.card F.graph.Vertex ≤ F.graph.edgeCount := by
    change (F.graph.edgeCount : ℤ) - (Fintype.card F.graph.Vertex : ℤ) = 0 at hzeroF
    omega
  have hcore := F.graph.twoCoreVertices_nonempty_of_connected_edgeCard_ge_vertexCard
    hfull hmore
  obtain ⟨H, r, e, _hnatural, hEdges, _hSides, hmin, hdefect⟩ :=
    F.exists_ribbon_twoCore_contracting_natural hconnF hcore
  have hconnH : H.graph.Connected :=
    e.symm.connected_map (F.graph.inducedGraph_connected _
      (F.graph.twoCore_isInducedConnected hfull hcore))
  have hdegree : ∀ v, H.graph.degree v = 2 :=
    H.graph.degree_eq_two_of_minDegree_two_of_defect_eq_zero hmin (hdefect.trans hzeroF)
  have htface := trace_crossPair_faces_ne K n M t (by rw [ht, hp]; decide)
  have huface := trace_crossPair_faces_ne K n M u (by rw [hu, hq]; decide)
  have hroles := r.stripRoleDifference_eq_on_cross_faces hEdges hconnH hdegree
    (t, false) (u, false) htface huface
  change (traceFiniteOrientedRibbon K n M).orientation.stripRoleDifference (t, false) =
    (traceFiniteOrientedRibbon K n M).orientation.stripRoleDifference (u, false) at hroles
  simpa only [trace_stripRoleDifference] using hroles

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

/-- One actual cross-face pair, used only to name the choice-independent tag. -/
def traceTwoFaceCrossPair (K : ℕ) (n : Fin 2 → ℕ) (M : TraceTwoFaceZeroMatching K n) :
    {t : MixedTraceSlots K n // t.1 = 0 ∧ (M.1.1.1.partner t).1 = 1} :=
  ⟨Classical.choose (traceMatchingConnected_two_exists_crossPair K n M.1.1.1 M.1.1.2),
    Classical.choose_spec (traceMatchingConnected_two_exists_crossPair K n M.1.1.1 M.1.1.2)⟩

def traceTwoFaceRole (K : ℕ) (n : Fin 2 → ℕ) (M : TraceTwoFaceZeroMatching K n) : Bool :=
  tracePairRole K n M.1.1.1 (traceTwoFaceCrossPair K n M).val

/-- Any actual cross-face pair computes the same tag. -/
theorem traceTwoFaceRole_eq_crossPair (K : ℕ) (n : Fin 2 → ℕ)
    (M : TraceTwoFaceZeroMatching K n) (t : MixedTraceSlots K n)
    (ht : t.1 = 0) (hp : (M.1.1.1.partner t).1 = 1) :
    traceTwoFaceRole K n M = tracePairRole K n M.1.1.1 t :=
  tracePairRole_eq_of_crossPairs K n M.1.1.1 M.1.1.2 M.2
    (traceTwoFaceCrossPair K n M).val t
    (traceTwoFaceCrossPair K n M).property.1 (traceTwoFaceCrossPair K n M).property.2 ht hp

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

theorem traceTwoFaceRole_reflect (K : ℕ) (n : Fin 2 → ℕ)
    (M : TraceTwoFaceZeroMatching K n) :
    traceTwoFaceRole K n (traceReflectTwoFaceZero K n M) = !(traceTwoFaceRole K n M) := by
  let t := (traceTwoFaceCrossPair K n M).val
  have ht : t.1 = 0 := (traceTwoFaceCrossPair K n M).property.1
  have hp : (M.1.1.1.partner t).1 = 1 := (traceTwoFaceCrossPair K n M).property.2
  have hfixed : traceReflectSlot K n (1 : Fin 2) t = t :=
    traceReflectSlot_of_ne K n 1 t (by rw [ht]; decide)
  have hpr : ((traceReflectTwoFaceZero K n M).1.1.1.partner t).1 = 1 := by
    change (traceReflectSlot K n 1 (M.1.1.1.partner (traceReflectSlot K n 1 t))).1 = 1
    rw [hfixed, traceReflectSlot_face]
    exact hp
  calc
    traceTwoFaceRole K n (traceReflectTwoFaceZero K n M) =
        tracePairRole K n (traceReflectMatching K n 1 M.1.1.1) t :=
      traceTwoFaceRole_eq_crossPair K n (traceReflectTwoFaceZero K n M) t ht hpr
    _ = !(tracePairRole K n M.1.1.1 t) :=
      tracePairRole_reflect_of_crossPair K n M.1.1.1 t ht hp
    _ = !(traceTwoFaceRole K n M) := rfl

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
    cases b with
    | false =>
        change (traceTwoFaceRole K n A.val, traceTwoFaceNormalize K n A.val) = (false, A)
        apply Prod.ext
        · exact A.property
        · apply Subtype.ext
          change traceTwoFaceApplyRole K n (traceTwoFaceRole K n A.val) A.val = A.val
          rw [A.property]
          rfl
    | true =>
        have hrole : traceTwoFaceRole K n (traceReflectTwoFaceZero K n A.val) = true := by
          rw [traceTwoFaceRole_reflect, A.property]
          rfl
        change (traceTwoFaceRole K n (traceReflectTwoFaceZero K n A.val),
          traceTwoFaceNormalize K n (traceReflectTwoFaceZero K n A.val)) = (true, A)
        apply Prod.ext
        · exact hrole
        · apply Subtype.ext
          change traceTwoFaceApplyRole K n
            (traceTwoFaceRole K n (traceReflectTwoFaceZero K n A.val))
            (traceReflectTwoFaceZero K n A.val) = A.val
          rw [hrole]
          exact traceReflectTwoFaceZero_apply_apply K n A.val

@[simp] theorem traceTwoFaceOrientationEquiv_symm_apply (K : ℕ) (n : Fin 2 → ℕ)
    (b : Bool) (A : TraceTwoFaceFalseMatching K n) :
    (traceTwoFaceOrientationEquiv K n).symm (b, A) =
      if b then traceReflectTwoFaceZero K n A.val else A.val := rfl

/-- The two original Wick matchings have exactly the same free-index weight. -/
theorem traceTwoFaceOrientationEquiv_vertexWeight (K : ℕ) (n : Fin 2 → ℕ)
    (x : ℝ) (b : Bool) (A : TraceTwoFaceFalseMatching K n) :
    x ^ WickQuotient.traceVertexCount K n
        ((traceTwoFaceOrientationEquiv K n).symm (b, A)).1.1.1 =
      x ^ WickQuotient.traceVertexCount K n A.val.1.1.1 := by
  obtain ⟨hK, hn⟩ := traceMatchingConnected_two_pos K n A.val.1.1.1 A.val.1.1.2
  cases b with
  | false => rfl
  | true => exact traceReflectMatching_vertexWeight K n 1 A.val.1.1.1 hK hn x

/-- Every scalar in the exact normalized Wick summand is preserved by the
two-to-one orientation splitting. No matrix-size positivity is needed. -/
theorem traceTwoFaceOrientationEquiv_normalizedWeight (N K : ℕ) (n : Fin 2 → ℕ)
    (b : Bool) (A : TraceTwoFaceFalseMatching K n) :
    ((lambda K)⁻¹ ^ (∑ j : Fin 2, n j) *
        (N : ℝ)⁻¹ ^ (K * ∑ j : Fin 2, n j)) *
        (N : ℝ) ^ WickQuotient.traceVertexCount K n
          ((traceTwoFaceOrientationEquiv K n).symm (b, A)).1.1.1 =
      ((lambda K)⁻¹ ^ (∑ j : Fin 2, n j) *
        (N : ℝ)⁻¹ ^ (K * ∑ j : Fin 2, n j)) *
        (N : ℝ) ^ WickQuotient.traceVertexCount K n A.val.1.1.1 := by
  rw [traceTwoFaceOrientationEquiv_vertexWeight]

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
