import GinibreProducts.Ribbon.PruningGapNaturality
import GinibreProducts.Ribbon.TraceForestExpansion
import GinibreProducts.Ribbon.PartialSignedContours

/-!
# The actual extracted trace forests are independent of the leaf history

Two strict prunings of the same original trace matching retain the same
original flags. The unique comparison commuting with those inclusions
therefore identifies each entire corner gap, its literal word phase, its
signed matching, and every original marked occurrence in that gap.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

open TraceExpansion Series.TreeContour

private theorem forest_pairing_ext {α : Type*} {P Q : SignedPairing α}
    (hp : P.partner = Q.partner) (ht : P.transpose = Q.transpose) : P = Q := by
  cases P
  cases Q
  cases hp
  cases ht
  rfl

private theorem partialContour_heq_of_partner {K L L' : ℕ} [NeZero K]
    {phase phase' : ZMod (2 * K)} (hp : phase = phase') (hL : L = L')
    (T : PartialGinibreContour K phase L) (U : PartialGinibreContour K phase' L')
    (h : ∀ i : Fin L, U.val.partner (Fin.cast hL i) =
      Fin.cast hL (T.val.partner i)) : HEq T U := by
  subst phase'
  subst L'
  apply heq_of_eq
  apply SignedPairing.partialContourPairing_injective
  apply forest_pairing_ext
  · apply Equiv.ext
    intro i
    exact (h i).symm
  · rfl

namespace TraceCorePruning

variable {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}
    (D E : TraceCorePruning K n M)

/-- The comparison is obtained from the actual two leaf histories. -/
def coreComparison : FlagIso D.core.map E.core.map :=
  D.history.coreFlagIso E.history D.min_degree E.min_degree

theorem coreComparison_inclusion (f : D.core.Flag) :
    E.transport.inclusion ((D.coreComparison E).equiv f) = D.transport.inclusion f :=
  D.history.coreFlagIso_inclusion E.history D.min_degree E.min_degree f

theorem coreComparison_orientation (f : D.core.Flag) :
    E.core.orientation.endpoint ((D.coreComparison E).equiv f) =
      D.core.orientation.endpoint f := by
  rw [E.transport.orientation, D.coreComparison_inclusion E, D.transport.orientation]

theorem coreComparison_corner
    (c : (traceFiniteOrientedRibbon K n M).map.Corner) :
    (D.coreComparison E).cornerEquiv (D.transport.corners c) = E.transport.corners c :=
  D.history.coreFlagIso_corner E.history D.min_degree E.min_degree c

theorem coreComparison_face
    (r : (traceFiniteOrientedRibbon K n M).map.Face) :
    (D.coreComparison E).faceEquiv (D.transport.faces r) = E.transport.faces r :=
  D.history.coreFlagIso_face E.history D.min_degree E.min_degree r

/-- The induced comparison keeps the prescribed role of each retained flag. -/
def coreStartComparison : D.core.orientation.StartFlag ≃ E.core.orientation.StartFlag :=
  (D.coreComparison E).orientedStartEquiv D.core.orientation E.core.orientation
    (D.coreComparison_orientation E)

theorem coreStartComparison_boundaryStep (a : D.core.orientation.StartFlag) :
    D.coreStartComparison E (D.core.orientation.boundaryStep a) =
      E.core.orientation.boundaryStep (D.coreStartComparison E a) :=
  (D.coreComparison E).orientedStartEquiv_boundaryStep D.core.orientation E.core.orientation
    (D.coreComparison_orientation E) a

theorem coreStartComparison_original (a : D.core.orientation.StartFlag) :
    E.transport.startFlagEmbedding (D.coreStartComparison E a) =
      D.transport.startFlagEmbedding a :=
  D.transport.startEmbedding_naturality E.transport (D.coreComparison E)
    (D.coreComparison_orientation E) (D.coreComparison_inclusion E) a

theorem gapPrevious_naturality (a : D.core.orientation.StartFlag) :
    D.transport.gapPrevious a =
      E.transport.gapPrevious (D.coreStartComparison E a) :=
  D.transport.gapPrevious_naturality E.transport (D.coreComparison E)
    (D.coreComparison_orientation E) (D.coreComparison_inclusion E) D.history E.history a

theorem cornerGapLength_naturality (a : D.core.orientation.StartFlag) :
    D.transport.cornerGapLength a =
      E.transport.cornerGapLength (D.coreStartComparison E a) :=
  D.transport.cornerGapLength_naturality E.transport (D.coreComparison E)
    (D.coreComparison_orientation E) (D.coreComparison_inclusion E) D.history E.history a

theorem expansionLength_naturality (a : D.core.orientation.StartFlag) :
    D.transport.expansionLength a =
      E.transport.expansionLength (D.coreStartComparison E a) :=
  congrArg (fun L => L - 1) (D.cornerGapLength_naturality E a)

theorem cornerGapEquiv_naturality (a : D.core.orientation.StartFlag)
    (i : Fin (D.transport.cornerGapLength a)) :
    (E.transport.cornerGapEquiv E.history.contractsDeletedSides
      (D.coreStartComparison E a) (Fin.cast (D.cornerGapLength_naturality E a) i)).val =
        (D.transport.cornerGapEquiv D.history.contractsDeletedSides a i).val :=
  D.transport.cornerGapEquiv_naturality E.transport (D.coreComparison E)
    (D.coreComparison_orientation E) (D.coreComparison_inclusion E) D.history E.history a i

/-- Only the finite bound changes; the natural coordinate is unchanged. -/
def expansionSlotComparison :
    SignedPairing.BoundarySlots D.transport.expansionLength ≃
      SignedPairing.BoundarySlots E.transport.expansionLength :=
  Equiv.sigmaCongr (D.coreStartComparison E)
    (fun a => finCongr (congrArg (fun L => L + 1) (D.expansionLength_naturality E a)))

@[simp] theorem expansionSlotComparison_apply (a : D.core.orientation.StartFlag)
    (i : Fin (D.transport.expansionLength a + 1)) :
    D.expansionSlotComparison E ⟨a, i⟩ =
      ⟨D.coreStartComparison E a,
        Fin.cast (congrArg (fun L => L + 1) (D.expansionLength_naturality E a)) i⟩ := rfl

@[simp] theorem expansionSlotComparison_val
    (x : SignedPairing.BoundarySlots D.transport.expansionLength) :
    (D.expansionSlotComparison E x).2.val = x.2.val := rfl

/-- The compared coordinates name exactly the same original occurrence. -/
theorem expansionStartEquiv_naturality
    (x : SignedPairing.BoundarySlots D.transport.expansionLength) :
    E.transport.expansionStartEquiv E.history.contractsDeletedSides
        (D.expansionSlotComparison E x) =
      D.transport.expansionStartEquiv D.history.contractsDeletedSides x := by
  rcases x with ⟨a, i⟩
  rw [D.expansionSlotComparison_apply E, E.transport.expansionStartEquiv_val,
    D.transport.expansionStartEquiv_val]
  change ((traceFiniteOrientedRibbon K n M).orientation.boundaryStep^[i.val + 1])
      (E.transport.gapPrevious (D.coreStartComparison E a)) =
    ((traceFiniteOrientedRibbon K n M).orientation.boundaryStep^[i.val + 1])
      (D.transport.gapPrevious a)
  rw [← D.gapPrevious_naturality E a]

/-- Pulling back any original occurrence commutes with the history comparison. -/
theorem expansionStartEquiv_symm_naturality
    (f : (traceFiniteOrientedRibbon K n M).orientation.StartFlag) :
    D.expansionSlotComparison E
        ((D.transport.expansionStartEquiv D.history.contractsDeletedSides).symm f) =
      (E.transport.expansionStartEquiv E.history.contractsDeletedSides).symm f := by
  apply (E.transport.expansionStartEquiv E.history.contractsDeletedSides).injective
  rw [D.expansionStartEquiv_naturality E, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- This is equality of natural positions in the full gaps, before taking residues. -/
theorem originalGapPosition_naturality
    (f : (traceFiniteOrientedRibbon K n M).orientation.StartFlag) :
    ((E.transport.expansionStartEquiv E.history.contractsDeletedSides).symm f).2.val =
      ((D.transport.expansionStartEquiv D.history.contractsDeletedSides).symm f).2.val := by
  have h := congrArg
    (fun x : SignedPairing.BoundarySlots E.transport.expansionLength => x.2.val)
    (D.expansionStartEquiv_symm_naturality E f)
  exact h.symm

theorem expansionBlockSide_naturality (a : D.core.orientation.StartFlag)
    (i : Fin (D.transport.expansionLength a)) :
    (E.transport.expansionBlockSideEquiv E.history.contractsDeletedSides
      (D.coreStartComparison E a) (Fin.cast (D.expansionLength_naturality E a) i)).val =
        (D.transport.expansionBlockSideEquiv D.history.contractsDeletedSides a i).val := by
  apply (traceFiniteOrientedRibbon K n M).orientation.sideStartEquiv.injective
  rw [E.transport.expansionBlockSide_start, D.transport.expansionBlockSide_start]
  have hslot :
      D.expansionSlotComparison E ⟨a, i.castSucc⟩ =
        ⟨D.coreStartComparison E a,
          (Fin.cast (D.expansionLength_naturality E a) i).castSucc⟩ := by
    apply Sigma.ext rfl
    exact heq_of_eq (Fin.ext rfl)
  rw [← hslot]
  exact D.expansionStartEquiv_naturality E _

theorem expansionBlockPairing_partner_naturality
    (R : RawEndpointColoring (traceFiniteOrientedRibbon K n M).map)
    (a : D.core.orientation.StartFlag) (i : Fin (D.transport.expansionLength a)) :
    (E.transport.expansionBlockPairing E.history.contractsDeletedEdges
      E.history.contractsDeletedSides R (D.coreStartComparison E a)).partner
        (Fin.cast (D.expansionLength_naturality E a) i) =
      Fin.cast (D.expansionLength_naturality E a)
        ((D.transport.expansionBlockPairing D.history.contractsDeletedEdges
          D.history.contractsDeletedSides R a).partner i) := by
  apply (E.transport.expansionBlockSideEquiv E.history.contractsDeletedSides
    (D.coreStartComparison E a)).injective
  apply Subtype.ext
  rw [E.transport.expansionBlockPairing_partner_original,
    D.expansionBlockSide_naturality E, D.expansionBlockSide_naturality E,
    D.transport.expansionBlockPairing_partner_original]

section Colored

variable [NeZero K]

omit [NeZero K] in
theorem traceExpansionPhase_naturality (a : D.core.orientation.StartFlag) :
    D.transport.traceExpansionPhase a =
      E.transport.traceExpansionPhase (D.coreStartComparison E a) := by
  have h := D.gapPrevious_naturality E a
  have hD : D.transport.traceExpansionPhase a =
      traceBoundaryPhase K n M (D.transport.gapPrevious a) + 1 := by
    simp only [RibbonPruningTransport.traceExpansionPhase,
      RibbonPruningTransport.traceIntervalPhase,
      RibbonPruningTransport.tracePreviousRetained,
      RibbonPruningTransport.gapPrevious, Equiv.apply_symm_apply]
  have hE : E.transport.traceExpansionPhase (D.coreStartComparison E a) =
      traceBoundaryPhase K n M
        (E.transport.gapPrevious (D.coreStartComparison E a)) + 1 := by
    simp only [RibbonPruningTransport.traceExpansionPhase,
      RibbonPruningTransport.traceIntervalPhase,
      RibbonPruningTransport.tracePreviousRetained,
      RibbonPruningTransport.gapPrevious, Equiv.apply_symm_apply]
  rw [hD, hE, h]

omit [NeZero K] in
theorem traceExpansionCoreColor_naturality (a : D.core.orientation.StartFlag) :
    E.transport.traceExpansionCoreColor (D.coreStartComparison E a) =
      D.transport.traceExpansionCoreColor a := by
  unfold RibbonPruningTransport.traceExpansionCoreColor
  rw [D.coreStartComparison_original E a]

theorem expansionContour_partner_naturality (a : D.core.orientation.StartFlag)
    (i : Fin (D.transport.expansionLength a)) :
    (E.expansionContour (D.coreStartComparison E a)).val.partner
        (Fin.cast (D.expansionLength_naturality E a) i) =
      Fin.cast (D.expansionLength_naturality E a) ((D.expansionContour a).val.partner i) := by
  change (SignedPairing.partialContourPairing
      (E.expansionContour (D.coreStartComparison E a))).partner
        (Fin.cast (D.expansionLength_naturality E a) i) =
    Fin.cast (D.expansionLength_naturality E a)
      ((SignedPairing.partialContourPairing (D.expansionContour a)).partner i)
  rw [E.expansionContour_pairing, D.expansionContour_pairing]
  exact D.expansionBlockPairing_partner_naturality E _ a i

theorem expansionContour_transpose_naturality (a : D.core.orientation.StartFlag)
    (i : Fin (D.transport.expansionLength a)) :
    (SignedPairing.partialContourPairing
      (E.expansionContour (D.coreStartComparison E a))).transpose
        (Fin.cast (D.expansionLength_naturality E a) i) =
      (SignedPairing.partialContourPairing (D.expansionContour a)).transpose i := by
  rw [SignedPairing.partialContourPairing_transpose,
    SignedPairing.partialContourPairing_transpose, ← D.traceExpansionPhase_naturality E a]
  rfl

/-- The actual signed interval pairing is transported by the bound cast alone. -/
theorem expansionContour_pairing_naturality (a : D.core.orientation.StartFlag) :
    (SignedPairing.partialContourPairing (D.expansionContour a)).relabel
        (finCongr (D.expansionLength_naturality E a)) =
      SignedPairing.partialContourPairing (E.expansionContour (D.coreStartComparison E a)) := by
  apply forest_pairing_ext
  · apply Equiv.ext
    intro j
    obtain ⟨i, rfl⟩ := (finCongr (D.expansionLength_naturality E a)).surjective j
    rw [SignedPairing.relabel_partner]
    exact (D.expansionContour_partner_naturality E a i).symm
  · funext j
    obtain ⟨i, rfl⟩ := (finCongr (D.expansionLength_naturality E a)).surjective j
    rw [SignedPairing.relabel_transpose]
    exact (D.expansionContour_transpose_naturality E a i).symm

/-- The extracted actual matching is the same contour after only bound and phase casts. -/
theorem expansionContour_heq (a : D.core.orientation.StartFlag) :
    HEq (D.expansionContour a) (E.expansionContour (D.coreStartComparison E a)) :=
  partialContour_heq_of_partner (D.traceExpansionPhase_naturality E a)
    (D.expansionLength_naturality E a) (D.expansionContour a)
    (E.expansionContour (D.coreStartComparison E a))
    (D.expansionContour_partner_naturality E a)

/-- Every designated original peak retains its full gap position. -/
def peakGapCoordinates (j : Fin s) (b : Fin (n j)) :
    SignedPairing.BoundarySlots D.transport.expansionLength :=
  (D.transport.expansionStartEquiv D.history.contractsDeletedSides).symm
    ((traceSignedPairing K n M).startFlagEquiv (traceNext K n)
      (tracePeakSideAtBlock K n j (NeZero.pos K) b))

theorem peakGapCoordinates_naturality (j : Fin s) (b : Fin (n j)) :
    D.expansionSlotComparison E (D.peakGapCoordinates j b) = E.peakGapCoordinates j b :=
  D.expansionStartEquiv_symm_naturality E _

theorem peakGapPosition_naturality (j : Fin s) (b : Fin (n j)) :
    (E.peakGapCoordinates j b).2.val = (D.peakGapCoordinates j b).2.val :=
  D.originalGapPosition_naturality E _

theorem peakGapCoordinates_original (j : Fin s) (b : Fin (n j)) :
    D.transport.traceExpansionSlots D.history.contractsDeletedSides
      (D.peakGapCoordinates j b) = tracePeakSideAtBlock K n j (NeZero.pos K) b := by
  change (D.transport.expansionStartEquiv D.history.contractsDeletedSides
    ((D.transport.expansionStartEquiv D.history.contractsDeletedSides).symm
      ((traceSignedPairing K n M).startFlagEquiv (traceNext K n)
        (tracePeakSideAtBlock K n j (NeZero.pos K) b)))).val.1 = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem peakGapCoordinates_original_val (j : Fin s) (b : Fin (n j)) :
    (D.transport.traceExpansionSlots D.history.contractsDeletedSides
      (D.peakGapCoordinates j b)).2.val = 2 * K * b.val + K := by
  rw [D.peakGapCoordinates_original]
  exact tracePeakSideAtBlock_val K n j (NeZero.pos K) b

end Colored
end TraceCorePruning
end
end GinibreProducts.Ribbon
