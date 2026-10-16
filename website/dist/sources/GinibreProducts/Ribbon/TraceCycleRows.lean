import GinibreProducts.Ribbon.TraceCornerRows
import GinibreProducts.Ribbon.TraceCycleNormalization
import GinibreProducts.Ribbon.TraceExpansionFaces

/-!
# The original extracted contours in actual cycle coordinates

The coordinate change preserves the actual phases, lengths, independent
contours, and every full original side position. No completed word or
contour compatibility identity is an input.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.TraceCorePruning
noncomputable section

open TraceExpansion Series.TreeContour CycleColoredContours SignedPairing

private theorem cycleSlot_ext {α : Type*} {ℓ : α → ℕ} {x y : BoundarySlots ℓ}
    (h : x.1 = y.1) (hi : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨a, i⟩
  rcases y with ⟨b, j⟩
  dsimp only at h hi
  subst b
  exact congrArg (fun v => (⟨a, v⟩ : BoundarySlots ℓ)) (Fin.ext hi)

variable {s K : ℕ} [NeZero K] {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}
    (D : TraceCorePruning K n M) (hdef : (traceGraph K n M).defect = 0)
    (root : D.core.orientation.StartFlag)
    (hδ : D.core.orientation.stripRoleDifference root.val = false)

local notation "W" => D.cycleHeightWord hdef root
local notation "τ" => D.cycleHolonomy root
local notation "E" => D.cycleNormalizationStartEquiv hdef root hδ
local notation "C" => D.cycleNormalizationCoordinates hdef root hδ

include hδ

omit [NeZero K] in
theorem cycleRow_level (x : CycleColoredContours.Coordinate D.cycleVertexCount) :
    D.ribbonLevelData.startLevel (C x) = (W).level x.1 := by
  change D.cycleLevel (Quotient.mk _
    ((D.cycleNormalizationIso hdef root).equiv ((W).startEquiv τ x).val)) = _
  exact (D.cycleNormalizationIso_level_flag hdef root _).trans
    ((W).vertexLevel_startEquiv τ x)

omit [NeZero K] in
theorem cycleRow_down (x : CycleColoredContours.Coordinate D.cycleVertexCount) :
    D.ribbonLevelData.down (C x) = (W).down x.1 := by
  have h := D.cycleNormalizationCoordinates_transpose hdef root hδ x
  change (D.core.orientation.startPairing D.cycleCoreRaw).transpose (C x) = _ at h
  rw [FaceOrientation.startPairing_transpose] at h
  exact h

omit [NeZero K] in
private theorem cycleRow_previous_index (x : CycleColoredContours.Coordinate D.cycleVertexCount) :
    ((C).symm (D.core.orientation.boundaryStep.symm (C x))).1 = (W).prev x.1 := by
  let y := (C).symm (D.core.orientation.boundaryStep.symm (C x))
  have hy : C y = D.core.orientation.boundaryStep.symm (C x) :=
    (C).apply_symm_apply _
  have hh := D.cycleNormalizationCoordinates_boundaryStep hdef root hδ y
  rw [hy, D.core.orientation.boundaryStep.apply_symm_apply] at hh
  have hxy : x = CycleOrientationCoordinates.forward (W).length_pos τ y :=
    (C).injective hh
  have hi : x.1 = (W).next y.1 := congrArg Prod.fst hxy
  have hp := congrArg (W).prev hi
  rw [(W).prev_next] at hp
  exact hp.symm

omit [NeZero K] in
theorem cycleRow_previous_down (x : CycleColoredContours.Coordinate D.cycleVertexCount) :
    D.ribbonLevelData.down (D.ribbonLevelData.previous (C x)) =
      (W).down ((W).prev x.1) := by
  have hh := D.cycleRow_down hdef root hδ
    ((C).symm (D.core.orientation.boundaryStep.symm (C x)))
  rw [(C).apply_symm_apply, D.cycleRow_previous_index hdef root hδ] at hh
  exact hh

omit [NeZero K] in
theorem cycleRow_passage (x : CycleColoredContours.Coordinate D.cycleVertexCount) :
    D.ribbonLevelData.passage (C x) = (W).passage x.1 := by
  simp only [RibbonColoredContours.LevelData.passage, HeightWord.passage,
    D.cycleRow_previous_down hdef root hδ, D.cycleRow_down hdef root hδ]

omit [NeZero K] in
theorem cycleRow_phase (x : CycleColoredContours.Coordinate D.cycleVertexCount) :
    D.transport.traceExpansionPhase (C x) = (W).incomingPhase x.1 := by
  rw [D.rowPhase_eq, D.ribbonLevelData.incomingPhase_eq_signed]
  simp only [HeightWord.incomingPhase, D.cycleRow_previous_down hdef root hδ,
    D.cycleRow_level hdef root hδ]

/-- The grade is the actual number of complete periods of this original gap. -/
def cycleRowSizes (x : CycleColoredContours.Coordinate D.cycleVertexCount) : ℕ := D.rowPeriods (C x)

theorem cycleRow_length (x : CycleColoredContours.Coordinate D.cycleVertexCount) :
    D.transport.expansionLength (C x) =
      (W).residualLength x.1 (D.cycleRowSizes hdef root hδ x) := by
  rw [D.rowLength_eq]
  simp only [RibbonColoredContours.LevelData.residualLength, HeightWord.residualLength,
    D.cycleRow_passage hdef root hδ, D.cycleRow_level hdef root hδ, cycleRowSizes]
  rfl

omit hδ in
private def cycleContourCongr {phase phase' : ZMod (2 * K)} {L L' : ℕ}
    (hp : phase = phase') (hL : L = L') (T : PartialGinibreContour K phase L) :
    PartialGinibreContour K phase' L' := by
  subst phase'
  exact castPartialContour hL T

omit hδ in
private theorem cycleContourCongr_heq {phase phase' : ZMod (2 * K)} {L L' : ℕ}
    (hp : phase = phase') (hL : L = L') (T : PartialGinibreContour K phase L) :
    HEq (cycleContourCongr hp hL T) T := by
  subst phase'
  subst L'
  rfl

/-- These are the same extracted original matchings, with their proved bounds. -/
def cycleRowContours : (W).IndependentContours (D.cycleRowSizes hdef root hδ) :=
  fun x => cycleContourCongr (D.cycleRow_phase hdef root hδ x)
    (D.cycleRow_length hdef root hδ x) (D.expansionContour (C x))

theorem cycleRowContours_heq (x : CycleColoredContours.Coordinate D.cycleVertexCount) :
    HEq (D.cycleRowContours hdef root hδ x) (D.expansionContour (C x)) :=
  cycleContourCongr_heq _ _ _

omit hδ in
private theorem cycleContourCongr_partner {phase phase' : ZMod (2 * K)} {L L' : ℕ}
    (hp : phase = phase') (hL : L = L') (T : PartialGinibreContour K phase L)
    (i : Fin L) :
    ((cycleContourCongr hp hL T).val.partner (Fin.cast hL i)).val =
      (T.val.partner i).val := by
  subst phase'
  subst L'
  rfl

theorem cycleRowContours_partner_val (x : CycleColoredContours.Coordinate D.cycleVertexCount)
    (i : Fin (D.transport.expansionLength (C x))) :
    ((D.cycleRowContours hdef root hδ x).val.partner
      (Fin.cast (D.cycleRow_length hdef root hδ x) i)).val =
        ((D.expansionContour (C x)).val.partner i).val :=
  cycleContourCongr_partner _ _ _ _

theorem cycleRow_length_start (a : ((W).orientation τ).StartFlag) :
    (W).length τ (D.cycleRowSizes hdef root hδ) a = D.transport.expansionLength (E a) := by
  obtain ⟨x, rfl⟩ := ((W).startEquiv τ).surjective a
  change (W).residualLength (((W).startEquiv τ).symm ((W).startEquiv τ x)).1
      (D.cycleRowSizes hdef root hδ (((W).startEquiv τ).symm ((W).startEquiv τ x))) = _
  rw [Equiv.symm_apply_apply]
  exact (D.cycleRow_length hdef root hδ x).symm

omit [NeZero K] in
theorem cycleRow_phase_start (a : ((W).orientation τ).StartFlag) :
    (W).phase τ a = D.transport.traceExpansionPhase (E a) := by
  obtain ⟨x, rfl⟩ := ((W).startEquiv τ).surjective a
  change (W).incomingPhase (((W).startEquiv τ).symm ((W).startEquiv τ x)).1 = _
  rw [Equiv.symm_apply_apply]
  exact (D.cycleRow_phase hdef root hδ x).symm

theorem cycleRowContours_start_heq (a : ((W).orientation τ).StartFlag) :
    HEq ((W).contours τ (D.cycleRowSizes hdef root hδ)
      (D.cycleRowContours hdef root hδ) a) (D.expansionContour (E a)) := by
  obtain ⟨x, rfl⟩ := ((W).startEquiv τ).surjective a
  change HEq (D.cycleRowContours hdef root hδ
    (((W).startEquiv τ).symm ((W).startEquiv τ x))) _
  rw [Equiv.symm_apply_apply]
  exact D.cycleRowContours_heq hdef root hδ x

omit hδ in
private theorem contour_partner_of_heq {phase phase' : ZMod (2 * K)} {L L' : ℕ}
    (hp : phase = phase') (hL : L = L')
    (T : PartialGinibreContour K phase L) (U : PartialGinibreContour K phase' L')
    (h : HEq T U) (i : Fin L) :
    Fin.cast hL (T.val.partner i) = U.val.partner (Fin.cast hL i) := by
  subst phase'
  subst L'
  cases h
  rfl

theorem cycleRowContours_start_partner (a : ((W).orientation τ).StartFlag)
    (i : Fin ((W).length τ (D.cycleRowSizes hdef root hδ) a)) :
    Fin.cast (D.cycleRow_length_start hdef root hδ a)
        (((W).contours τ (D.cycleRowSizes hdef root hδ)
          (D.cycleRowContours hdef root hδ) a).val.partner i) =
      (D.expansionContour (E a)).val.partner
        (Fin.cast (D.cycleRow_length_start hdef root hδ a) i) :=
  contour_partner_of_heq (D.cycleRow_phase_start hdef root hδ a)
    (D.cycleRow_length_start hdef root hδ a) _ _
    (D.cycleRowContours_start_heq hdef root hδ a) i

/-- A normalized expanded position has the same full position in the old gap. -/
def cycleRowSlotEquiv :
    BoundarySlots ((W).length τ (D.cycleRowSizes hdef root hδ)) ≃
      BoundarySlots D.transport.expansionLength :=
  Equiv.sigmaCongr E (fun a => finCongr
    (congrArg (fun L => L + 1) (D.cycleRow_length_start hdef root hδ a)))

@[simp] theorem cycleRowSlotEquiv_apply (a : ((W).orientation τ).StartFlag)
    (i : Fin ((W).length τ (D.cycleRowSizes hdef root hδ) a + 1)) :
    D.cycleRowSlotEquiv hdef root hδ ⟨a, i⟩ =
      ⟨E a, Fin.cast (congrArg (fun L => L + 1)
        (D.cycleRow_length_start hdef root hδ a)) i⟩ := rfl

@[simp] theorem cycleRowSlotEquiv_position
    (x : BoundarySlots ((W).length τ (D.cycleRowSizes hdef root hδ))) :
    (D.cycleRowSlotEquiv hdef root hδ x).2.val = x.2.val := rfl

theorem cycleRowSlotEquiv_last (a : ((W).orientation τ).StartFlag) :
    D.cycleRowSlotEquiv hdef root hδ
        ⟨a, Fin.last ((W).length τ (D.cycleRowSizes hdef root hδ) a)⟩ =
      ⟨E a, Fin.last (D.transport.expansionLength (E a))⟩ := by
  apply cycleSlot_ext
  · rfl
  · exact D.cycleRow_length_start hdef root hδ a

theorem cycleRowSlotEquiv_interior (a : ((W).orientation τ).StartFlag)
    (i : Fin ((W).length τ (D.cycleRowSizes hdef root hδ) a)) :
    D.cycleRowSlotEquiv hdef root hδ ⟨a, i.castSucc⟩ =
      ⟨E a, (Fin.cast (D.cycleRow_length_start hdef root hδ a) i).castSucc⟩ := by
  apply Sigma.ext rfl
  exact heq_of_eq (Fin.ext rfl)

theorem cycleRowSlotEquiv_next
    (x : BoundarySlots ((W).length τ (D.cycleRowSizes hdef root hδ))) :
    D.cycleRowSlotEquiv hdef root hδ
        (boundaryExpandNext ((W).length τ (D.cycleRowSizes hdef root hδ))
          ((W).orientation τ).boundaryStep x) =
      boundaryExpandNext D.transport.expansionLength D.core.orientation.boundaryStep
        (D.cycleRowSlotEquiv hdef root hδ x) := by
  rcases x with ⟨a, i⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [boundaryExpandNext_apply_last, D.cycleRowSlotEquiv_last hdef root hδ,
      boundaryExpandNext_apply_last]
    apply cycleSlot_ext
    · exact D.cycleNormalizationStartEquiv_boundaryStep hdef root hδ a
    · rfl
  · let j : Fin (D.transport.expansionLength (E a)) :=
      Fin.cast (D.cycleRow_length_start hdef root hδ a) i
    have hi : D.cycleRowSlotEquiv hdef root hδ ⟨a, i.castSucc⟩ =
        ⟨E a, j.castSucc⟩ := by
      apply Sigma.ext rfl
      exact heq_of_eq (Fin.ext rfl)
    rw [boundaryExpandNext_apply_interior, hi, boundaryExpandNext_apply_interior]
    apply Sigma.ext rfl
    exact heq_of_eq (Fin.ext rfl)

theorem cycleRowSlotEquiv_phase
    (x : BoundarySlots ((W).length τ (D.cycleRowSizes hdef root hδ))) :
    boundaryExpandPhase ((W).length τ (D.cycleRowSizes hdef root hδ)) ((W).phase τ) x =
      boundaryExpandPhase D.transport.expansionLength D.transport.traceExpansionPhase
        (D.cycleRowSlotEquiv hdef root hδ x) := by
  change (W).phase τ x.1 + (x.2.val : ZMod (2 * K)) = _
  rw [D.cycleRow_phase_start hdef root hδ]
  rfl

theorem cycleRowSlotEquiv_partner
    (x : BoundarySlots ((W).length τ (D.cycleRowSizes hdef root hδ))) :
    D.cycleRowSlotEquiv hdef root hδ
      ((boundaryExpandPartialPairing ((W).corePairing τ)
        ((W).length τ (D.cycleRowSizes hdef root hδ)) ((W).phase τ)
        ((W).contours τ (D.cycleRowSizes hdef root hδ)
          (D.cycleRowContours hdef root hδ))).partner x) =
      (boundaryExpandPartialPairing D.transport.traceExpansionCorePairing
        D.transport.expansionLength D.transport.traceExpansionPhase
        D.expansionContour).partner (D.cycleRowSlotEquiv hdef root hδ x) := by
  rcases x with ⟨a, i⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [boundaryExpandPartialPairing, boundaryExpand_partner_last,
      D.cycleRowSlotEquiv_last hdef root hδ]
    rw [D.cycleNormalizationStartEquiv_partner hdef root hδ]
    rfl
  · simp only [boundaryExpandPartialPairing, boundaryExpand_partner_interior,
      D.cycleRowSlotEquiv_interior hdef root hδ]
    have hp := D.cycleRowContours_start_partner hdef root hδ a i
    apply cycleSlot_ext
    · rfl
    · exact congrArg (fun j : Fin (D.transport.expansionLength (E a)) => j.val) hp

/-- Every normalized occurrence is identified with its original labelled slot. -/
def cycleOriginalSlots :
    BoundarySlots ((W).length τ (D.cycleRowSizes hdef root hδ)) ≃ MixedTraceSlots K n :=
  (D.cycleRowSlotEquiv hdef root hδ).trans
    (D.transport.traceExpansionSlots D.history.contractsDeletedSides)

theorem cycleOriginalSlots_next
    (x : BoundarySlots ((W).length τ (D.cycleRowSizes hdef root hδ))) :
    D.cycleOriginalSlots hdef root hδ
        (boundaryExpandNext ((W).length τ (D.cycleRowSizes hdef root hδ))
          ((W).orientation τ).boundaryStep x) =
      traceNext K n (D.cycleOriginalSlots hdef root hδ x) := by
  change D.transport.traceExpansionSlots D.history.contractsDeletedSides
    (D.cycleRowSlotEquiv hdef root hδ _) = _
  rw [D.cycleRowSlotEquiv_next hdef root hδ]
  exact (D.transport.tracePruningWordChart D.history.contractsDeletedEdges
    D.history.contractsDeletedSides D.history.firstReturnCompatible).next_image _

theorem cycleOriginalSlots_phase
    (x : BoundarySlots ((W).length τ (D.cycleRowSizes hdef root hδ))) :
    boundaryExpandPhase ((W).length τ (D.cycleRowSizes hdef root hδ)) ((W).phase τ) x =
      traceSlotPhase K n (D.cycleOriginalSlots hdef root hδ x) := by
  rw [D.cycleRowSlotEquiv_phase hdef root hδ,
    D.transport.traceExpansionPhase_original D.history.contractsDeletedSides]
  rfl

theorem cycleOriginalSlots_last (a : ((W).orientation τ).StartFlag) :
    D.cycleOriginalSlots hdef root hδ
        ⟨a, Fin.last ((W).length τ (D.cycleRowSizes hdef root hδ) a)⟩ =
      (D.transport.inclusion (E a).val).1 := by
  change (D.transport.expansionStartEquiv D.history.contractsDeletedSides
    (D.cycleRowSlotEquiv hdef root hδ _)).val.1 = _
  rw [D.cycleRowSlotEquiv_last hdef root hδ, D.transport.expansionStartEquiv_last]
  rfl

/-- The completed original word is a conclusion of the literal occurrence chart. -/
def cycleOriginalWordChart :
    TraceWordChart
      (boundaryExpandPartialPairing ((W).corePairing τ)
        ((W).length τ (D.cycleRowSizes hdef root hδ)) ((W).phase τ)
        ((W).contours τ (D.cycleRowSizes hdef root hδ) (D.cycleRowContours hdef root hδ)))
      (boundaryExpandNext ((W).length τ (D.cycleRowSizes hdef root hδ))
        ((W).orientation τ).boundaryStep)
      K (boundaryExpandColor ((W).length τ (D.cycleRowSizes hdef root hδ))
        ((W).phase τ) ((W).coreColor τ)) n where
  slots := D.cycleOriginalSlots hdef root hδ
  next_image := D.cycleOriginalSlots_next hdef root hδ
  letter_image x := by
    rw [(W).expanded_letter, D.cycleOriginalSlots_phase hdef root hδ]
    exact (traceSlotLetter_eq_ginibreLetter K n (NeZero.pos K) _).symm

theorem cycleOriginalWordChart_matching : (D.cycleOriginalWordChart hdef root hδ).matching = M := by
  apply (D.cycleOriginalWordChart hdef root hδ).matching_unique M
  intro x
  change M.partner (D.transport.traceExpansionSlots D.history.contractsDeletedSides
      (D.cycleRowSlotEquiv hdef root hδ x)) =
    D.transport.traceExpansionSlots D.history.contractsDeletedSides
      (D.cycleRowSlotEquiv hdef root hδ _)
  rw [D.cycleRowSlotEquiv_partner hdef root hδ]
  have h := D.expansionContoursWordChart.matching_partner_image
    (D.cycleRowSlotEquiv hdef root hδ x)
  rw [D.expansionContours_original_matching, D.expansionContoursWordChart_slots] at h
  exact h

omit [NeZero K] in
theorem cycleNormalizationCoordinates_root :
    C (⟨0, (W).length_pos⟩, false) = root := by
  apply Subtype.ext
  change D.core.map.degreeTwoCycleFlag root.val (⟨0, (W).length_pos⟩, false, false) = root.val
  rfl

end
end GinibreProducts.Ribbon.TraceCorePruning
