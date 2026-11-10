import GinibreProducts.Ribbon.CycleFaceOrientation
import GinibreProducts.Ribbon.TraceCycleNormalization
import GinibreProducts.Ribbon.TraceCycleReflection
import GinibreProducts.Ribbon.AttachedTreeFlagMap

/-!
# The canonical actual zero-defect trace core

The original connected matching supplies its own nonempty two-core and its
literal transported face labels.  Lower cuts remain individual corner
occurrences.  The actual face count determines the flag holonomy; in the
two-face false-role sector the original surviving cross-pair determines the
prescribed endpoint roles on the entire core.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section
attribute [local instance] Classical.propDecidable

open TraceExpansion Cumulants

/-- The role is exactly the prescribed endpoint-role change across the
actual strip, independent of which endpoint flag was used. -/
private theorem trace_stripRoleDifference {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) (t : MixedTraceSlots K n) (b : Bool) :
    (traceFiniteOrientedRibbon K n M).orientation.stripRoleDifference (t, b) =
      tracePairRole K n M t := by
  change Bool.xor b
    (Bool.xor (Bool.xor b (traceTranspose K n t)) (traceTranspose K n (M.partner t))) =
      Bool.xor (traceTranspose K n t) (traceTranspose K n (M.partner t))
  cases b <;> cases traceTranspose K n t <;>
    cases traceTranspose K n (M.partner t) <;> rfl

namespace TraceCorePruning

variable {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}

/-- Defect zero forces a nonempty actual two-core in a connected graph. -/
theorem twoCore_nonempty_of_zeroDefect
    (hconn : (traceGraph K n M).Connected)
    (hzero : (traceGraph K n M).defect = 0) :
    (traceGraph K n M).twoCoreVertices.Nonempty := by
  have hmore : Fintype.card (traceGraph K n M).Vertex ≤
      (traceGraph K n M).edgeCount := by
    unfold FiniteMultigraph.defect at hzero
    omega
  exact (traceGraph K n M).twoCoreVertices_nonempty_of_connected_edgeCard_ge_vertexCard
    ((traceGraph K n M).connected_iff_isInducedConnected_univ.mp hconn) hmore

/-- One actual leaf history, extracted without a supplied core witness. -/
def of_zeroDefect (hconn : (traceGraph K n M).Connected)
    (hcompatible : WickQuotient.traceColorCompatible K n M)
    (hzero : (traceGraph K n M).defect = 0) : TraceCorePruning K n M :=
  extract K n M hconn (twoCore_nonempty_of_zeroDefect hconn hzero) hcompatible

variable (D : TraceCorePruning K n M)

/-- This is the image of the original trace mark under this same history. -/
def cycleTraceFace (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin s) : D.core.map.Face :=
  D.transport.faces (Quotient.mk (traceFlagMap K n M).faceSetoid
    (traceFaceMark K n j (traceWordLength_pos_of_pos K n hK hn j)))

@[simp] theorem cycleTraceFace_label (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin s) :
    D.transport.traceFaceLabel (D.cycleTraceFace hK hn j) = j := by
  change traceFlagFaceLabel K n M (D.transport.faces.symm (D.transport.faces _)) = j
  rw [D.transport.faces.symm_apply_apply]
  rfl

/-- The inverse is the literal transported original trace mark, not an
independent enumeration of core faces. -/
def cycleTraceFaceEquiv (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    D.core.map.Face ≃ Fin s where
  toFun := D.transport.traceFaceLabel
  invFun := D.cycleTraceFace hK hn
  left_inv q := by
    apply D.transport.faces.symm.injective
    apply (traceFlagFaceEquiv K n M).injective
    apply Subtype.ext
    change traceFlagFaceLabel K n M (D.transport.faces.symm (D.transport.faces _)) =
      traceFlagFaceLabel K n M (D.transport.faces.symm q)
    rw [D.transport.faces.symm_apply_apply]
    rfl
  right_inv := D.cycleTraceFace_label hK hn

@[simp] theorem cycleTraceFaceEquiv_symm (hK : 0 < K) (hn : ∀ j, 0 < n j)
    (j : Fin s) :
    (D.cycleTraceFaceEquiv hK hn).symm j = D.cycleTraceFace hK hn j := rfl

@[simp] theorem cycleTraceFaceEquiv_face (hK : 0 < K) (hn : ∀ j, 0 < n j)
    (j : Fin s) :
    D.cycleTraceFaceEquiv hK hn (D.cycleTraceFace hK hn j) = j :=
  D.cycleTraceFace_label hK hn j

theorem cycleTraceFace_card (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    Nat.card D.core.map.Face = s := by
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
    Nat.card_congr (D.cycleTraceFaceEquiv hK hn)

/-- The original slot label of every surviving flag is its core face label. -/
theorem cycleTraceFaceLabel_inclusion (f : D.core.Flag) :
    D.transport.traceFaceLabel (Quotient.mk D.core.map.faceSetoid f) =
      (D.transport.inclusion f).1.1 := by
  change traceFlagFaceLabel K n M
    (D.transport.faces.symm (Quotient.mk D.core.map.faceSetoid f)) = _
  rw [← D.transport.face_inclusion f, D.transport.faces.symm_apply_apply]
  rfl

/-- Every actual lower corner on the prescribed transported face is kept. -/
abbrev CycleTraceLowerCuts (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin s) :=
  D.core.map.LowerCornerCutsOnFace D.cycleLevelNat (D.cycleTraceFace hK hn j)

/-- The prescribed orientation selects the start at this exact cut. -/
def cycleLowerCutStart (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin s)
    (c : D.CycleTraceLowerCuts hK hn j) : D.core.orientation.StartFlag :=
  D.core.orientation.cornerStartEquiv c.val

theorem cycleLowerCutStart_corner (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin s)
    (c : D.CycleTraceLowerCuts hK hn j) :
    (Quotient.mk D.core.map.cornerSetoid (D.cycleLowerCutStart hK hn j c).val :
      D.core.map.Corner) = c.val :=
  D.core.orientation.cornerStartEquiv.symm_apply_apply c.val

theorem cycleLowerCutStart_lower (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin s)
    (c : D.CycleTraceLowerCuts hK hn j) :
    D.core.map.IsLowerVertex D.cycleLevelNat
      (Quotient.mk D.core.map.vertexSetoid (D.cycleLowerCutStart hK hn j c).val) := by
  have hc := congrArg D.core.map.cornerVertex (D.cycleLowerCutStart_corner hK hn j c)
  change (Quotient.mk D.core.map.vertexSetoid _ : D.core.map.Vertex) =
    D.core.map.cornerVertex c.val at hc
  rw [hc]
  exact c.property.1

theorem cycleLowerCutStart_face (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin s)
    (c : D.CycleTraceLowerCuts hK hn j) :
    (Quotient.mk D.core.map.faceSetoid (D.cycleLowerCutStart hK hn j c).val :
      D.core.map.Face) = D.cycleTraceFace hK hn j := by
  have hc := congrArg D.core.map.cornerFace (D.cycleLowerCutStart_corner hK hn j c)
  exact hc.trans c.property.2

theorem cycleLowerCutStart_label (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin s)
    (c : D.CycleTraceLowerCuts hK hn j) :
    D.transport.traceFaceLabel
      (Quotient.mk D.core.map.faceSetoid (D.cycleLowerCutStart hK hn j c).val) = j := by
  rw [D.cycleLowerCutStart_face hK hn j c, D.cycleTraceFace_label hK hn j]

/-- This retains occurrences, including distinct cuts at the same vertex. -/
def cycleTraceLowerStartEquiv (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin s) :
    D.CycleTraceLowerCuts hK hn j ≃
      {a : D.core.orientation.StartFlag //
        D.core.map.IsLowerVertex D.cycleLevelNat
            (Quotient.mk D.core.map.vertexSetoid a.val) ∧
          (Quotient.mk D.core.map.faceSetoid a.val : D.core.map.Face) =
            D.cycleTraceFace hK hn j} where
  toFun c := ⟨D.cycleLowerCutStart hK hn j c,
    D.cycleLowerCutStart_lower hK hn j c, D.cycleLowerCutStart_face hK hn j c⟩
  invFun a := ⟨Quotient.mk D.core.map.cornerSetoid a.val.val, a.property⟩
  left_inv c := Subtype.ext (D.cycleLowerCutStart_corner hK hn j c)
  right_inv a := Subtype.ext (D.core.orientation.cornerStartEquiv.apply_symm_apply a.val)

/-- An arbitrary actual core flag, used only to prove nonemptiness of cuts. -/
def cycleWitnessFlag : D.core.Flag :=
  Quotient.out (Classical.choice D.connected.1)

theorem cycleTraceLowerCuts_nonempty (hdef : (traceGraph K n M).defect = 0)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin s) :
    Nonempty (D.CycleTraceLowerCuts hK hn j) := by
  have hr := D.cycleLowerCount_pos hdef D.cycleWitnessFlag
  apply Finite.card_pos_iff.mp
  cases hτ : D.core.map.degreeTwoCycleHolonomy D.cycleWitnessFlag with
  | false =>
      have hc := D.twoFaceCycleCuts_card hdef
        (D.core.map.degreeTwoCycleFaceEquivBool (D.cycle_degree_two hdef)
          D.connected D.cycleWitnessFlag hτ) (D.cycleTraceFace hK hn j)
      change Nat.card (D.CycleTraceLowerCuts hK hn j) = D.cycleLowerCount at hc
      omega
  | true =>
      have hc := D.oneFaceCycleCuts_card hdef
        (D.core.map.degreeTwoCycleFaceEquivPUnit (D.cycle_degree_two hdef)
          D.connected D.cycleWitnessFlag hτ) (D.cycleTraceFace hK hn j)
      change Nat.card (D.CycleTraceLowerCuts hK hn j) = 2 * D.cycleLowerCount at hc
      omega

/-- A canonical setup cut; the full cut type above remains available. -/
def cycleLowerCut (hdef : (traceGraph K n M).defect = 0)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin s) :
    D.CycleTraceLowerCuts hK hn j :=
  Classical.choice (D.cycleTraceLowerCuts_nonempty hdef hK hn j)

def cycleLowerRoot (hdef : (traceGraph K n M).defect = 0)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin s) : D.core.orientation.StartFlag :=
  D.cycleLowerCutStart hK hn j (D.cycleLowerCut hdef hK hn j)

theorem cycleLowerRoot_lower (hdef : (traceGraph K n M).defect = 0)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin s) :
    D.core.map.IsLowerVertex D.cycleLevelNat
      (Quotient.mk D.core.map.vertexSetoid (D.cycleLowerRoot hdef hK hn j).val) :=
  D.cycleLowerCutStart_lower hK hn j _

theorem cycleLowerRoot_face (hdef : (traceGraph K n M).defect = 0)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin s) :
    (Quotient.mk D.core.map.faceSetoid (D.cycleLowerRoot hdef hK hn j).val :
      D.core.map.Face) = D.cycleTraceFace hK hn j :=
  D.cycleLowerCutStart_face hK hn j _

end TraceCorePruning

namespace TraceCorePruning

section OneFace
variable {K : ℕ} {n : Fin 1 → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)} (D : TraceCorePruning K n M)

theorem cycleTraceLowerCuts_card_one (hdef : (traceGraph K n M).defect = 0)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin 1) :
    Nat.card (D.CycleTraceLowerCuts hK hn j) = 2 * D.cycleLowerCount :=
  D.oneFaceCycleCuts_card hdef
    ((D.cycleTraceFaceEquiv hK hn).trans (Equiv.equivPUnit (Fin 1))) _

/-- One original face forces the actual other-side flag return. -/
theorem cycleHolonomy_one_trace (hdef : (traceGraph K n M).defect = 0)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) (root : D.core.orientation.StartFlag) :
    D.cycleHolonomy root = true := by
  have hc := D.core.map.degreeTwoCycleFace_card (D.cycle_degree_two hdef) D.connected root.val
  rw [D.cycleTraceFace_card hK hn] at hc
  change 1 = if D.cycleHolonomy root then 1 else 2 at hc
  cases hτ : D.cycleHolonomy root
  · simp only [hτ, Bool.false_eq_true, ↓reduceIte] at hc
    omega
  · rfl

theorem cycleRole_one_trace (hdef : (traceGraph K n M).defect = 0)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) (root : D.core.orientation.StartFlag) :
    D.core.orientation.stripRoleDifference root.val = false :=
  D.core.orientation.cycle_holonomy_forces_relativeRole_false D.connected
    (D.cycle_degree_two hdef) root (D.cycleHolonomy_one_trace hdef hK hn root)

end OneFace

section TwoFaces
variable {K : ℕ} {n : Fin 2 → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)} (D : TraceCorePruning K n M)

theorem cycleTraceLowerCuts_card_two (hdef : (traceGraph K n M).defect = 0)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin 2) :
    Nat.card (D.CycleTraceLowerCuts hK hn j) = D.cycleLowerCount :=
  D.twoFaceCycleCuts_card hdef ((D.cycleTraceFaceEquiv hK hn).trans finTwoEquiv) _

/-- Two original faces force the actual same-side flag return. -/
theorem cycleHolonomy_two_trace (hdef : (traceGraph K n M).defect = 0)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) (root : D.core.orientation.StartFlag) :
    D.cycleHolonomy root = false := by
  have hc := D.core.map.degreeTwoCycleFace_card (D.cycle_degree_two hdef) D.connected root.val
  rw [D.cycleTraceFace_card hK hn] at hc
  change 2 = if D.cycleHolonomy root then 1 else 2 at hc
  cases hτ : D.cycleHolonomy root
  · rfl
  · simp only [hτ, ↓reduceIte] at hc
    omega

end TwoFaces

/-- An actual first-to-second Wick pair survives this same core extraction. -/
theorem cycleRole_eq_crossPair {K : ℕ} {n : Fin 2 → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)} (D : TraceCorePruning K n M)
    (hdef : (traceGraph K n M).defect = 0) (root : D.core.orientation.StartFlag)
    (t : MixedTraceSlots K n) (ht : t.1 = 0) (hp : (M.partner t).1 = 1) :
    D.core.orientation.stripRoleDifference root.val = tracePairRole K n M t := by
  have hface : (Quotient.mk (traceFlagMap K n M).faceSetoid (t, false) :
      (traceFlagMap K n M).Face) ≠
      Quotient.mk (traceFlagMap K n M).faceSetoid ((traceFlagMap K n M).r2 (t, false)) := by
    intro heq
    have h := (traceFlagFaceSetoid_iff_faceLabel K n M _ _).mp (Quotient.exact heq)
    change t.1 = (M.partner t).1 at h
    rw [ht, hp] at h
    exact (by decide : (0 : Fin 2) ≠ 1) h
  have hret : ∃ g, D.transport.inclusion g = (t, false) := by
    by_contra h
    apply hface
    apply D.transport.faces.injective
    have hc := congrArg D.core.map.cornerFace (D.history.contractsDeletedEdges (t, false) h)
    rw [← D.transport.corner_face, ← D.transport.corner_face] at hc
    exact hc
  obtain ⟨g, hg⟩ := hret
  calc
    D.core.orientation.stripRoleDifference root.val =
        D.core.orientation.stripRoleDifference g :=
      D.core.orientation.stripRoleDifference_eq D.connected (D.cycle_degree_two hdef) _ _
    _ = (traceFiniteOrientedRibbon K n M).orientation.stripRoleDifference
        (D.transport.inclusion g) := by
      unfold FaceOrientation.stripRoleDifference
      rw [D.transport.orientation g, D.transport.orientation (D.core.map.r2 g), D.transport.strip]
    _ = tracePairRole K n M t := by rw [hg, trace_stripRoleDifference]

theorem cycleRole_eq_twoFaceRole {K : ℕ} {n : Fin 2 → ℕ}
    (A : TraceTwoFaceZeroMatching K n) (D : TraceCorePruning K n A.1.1.1)
    (root : D.core.orientation.StartFlag) :
    D.core.orientation.stripRoleDifference root.val = traceTwoFaceRole K n A :=
  D.cycleRole_eq_crossPair A.2 root (traceTwoFaceCrossPair K n A).val
    (traceTwoFaceCrossPair K n A).property.1 (traceTwoFaceCrossPair K n A).property.2

theorem cycleRole_two_trace_false {K : ℕ} {n : Fin 2 → ℕ}
    (A : TraceTwoFaceFalseMatching K n) (D : TraceCorePruning K n A.1.1.1.1)
    (root : D.core.orientation.StartFlag) :
    D.core.orientation.stripRoleDifference root.val = false :=
  (cycleRole_eq_twoFaceRole A.val D root).trans A.property

end TraceCorePruning

namespace TraceZeroCore

/-- The original compatible connected defect-zero matching, with no core,
root, role, or cyclic-word datum included. -/
abbrev Matching {s : ℕ} (K : ℕ) (n : Fin s → ℕ) :=
  {A : CompatibleTraceConnectedMatching K n // (traceGraph K n A.1.1).defect = 0}

variable {s K : ℕ} {n : Fin s → ℕ}

def extract (A : Matching K n) (hs : 0 < s) (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    TraceCorePruning K n A.1.1.1 :=
  TraceCorePruning.of_zeroDefect
    (traceGraph_connected_of_traceMatchingConnected K n A.1.1.1 hs
      (traceWordLength_pos_of_pos K n hK hn) A.1.1.2) A.1.2 A.2

theorem degree_two (A : Matching K n) (hs : 0 < s) (hK : 0 < K)
    (hn : ∀ j, 0 < n j) :
    ∀ v, (extract A hs hK hn).core.graph.degree v = 2 :=
  (extract A hs hK hn).cycle_degree_two A.2

abbrev Cuts (A : Matching K n) (hs : 0 < s) (hK : 0 < K) (hn : ∀ j, 0 < n j)
    (j : Fin s) := (extract A hs hK hn).CycleTraceLowerCuts hK hn j

def root (A : Matching K n) (hs : 0 < s) (hK : 0 < K) (hn : ∀ j, 0 < n j)
    (j : Fin s) : (extract A hs hK hn).core.orientation.StartFlag :=
  (extract A hs hK hn).cycleLowerRoot A.2 hK hn j

theorem root_lower (A : Matching K n) (hs : 0 < s) (hK : 0 < K)
    (hn : ∀ j, 0 < n j) (j : Fin s) :
    (extract A hs hK hn).core.map.IsLowerVertex (extract A hs hK hn).cycleLevelNat
      (Quotient.mk (extract A hs hK hn).core.map.vertexSetoid (root A hs hK hn j).val) :=
  (extract A hs hK hn).cycleLowerRoot_lower A.2 hK hn j

theorem root_face (A : Matching K n) (hs : 0 < s) (hK : 0 < K)
    (hn : ∀ j, 0 < n j) (j : Fin s) :
    (Quotient.mk (extract A hs hK hn).core.map.faceSetoid (root A hs hK hn j).val :
      (extract A hs hK hn).core.map.Face) = (extract A hs hK hn).cycleTraceFace hK hn j :=
  (extract A hs hK hn).cycleLowerRoot_face A.2 hK hn j

theorem root_holonomy_one {K : ℕ} {n : Fin 1 → ℕ} (A : Matching K n)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    (extract A (by decide) hK hn).cycleHolonomy (root A (by decide) hK hn 0) = true :=
  (extract A (by decide) hK hn).cycleHolonomy_one_trace A.2 hK hn _

theorem root_role_one {K : ℕ} {n : Fin 1 → ℕ} (A : Matching K n)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    (extract A (by decide) hK hn).core.orientation.stripRoleDifference
      (root A (by decide) hK hn 0).val = false :=
  (extract A (by decide) hK hn).cycleRole_one_trace A.2 hK hn _

theorem root_holonomy_two {K : ℕ} {n : Fin 2 → ℕ} (A : TraceTwoFaceZeroMatching K n)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    (extract A (by decide) hK hn).cycleHolonomy (root A (by decide) hK hn 0) = false :=
  (extract A (by decide) hK hn).cycleHolonomy_two_trace A.2 hK hn _

theorem root_role_two_false {K : ℕ} {n : Fin 2 → ℕ}
    (A : TraceTwoFaceFalseMatching K n) (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    (extract A.val (by decide) hK hn).core.orientation.stripRoleDifference
      (root A.val (by decide) hK hn 0).val = false :=
  TraceCorePruning.cycleRole_two_trace_false A (extract A.val (by decide) hK hn) _

end TraceZeroCore
end
end GinibreProducts.Ribbon
