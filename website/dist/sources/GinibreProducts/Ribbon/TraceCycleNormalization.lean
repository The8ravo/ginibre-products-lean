import GinibreProducts.Ribbon.TraceCycleBlocks
import GinibreProducts.Ribbon.CycleColoredContours
import GinibreProducts.Ribbon.TracePruningWordChart

/-!
# The literal colored normalization of an actual trace cycle core

The height word is read from the actual retained quotient vertices. Its
raw edge roles are consequences of the original trace endpoint levels.
The resulting cycle isomorphism preserves the prescribed face direction,
the restricted original signed coloring, and every individual side letter.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.TraceCorePruning
noncomputable section
attribute [local instance] Classical.propDecidable

open TraceExpansion

variable {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)} (D : TraceCorePruning K n M)

/-- The same raw coloring restricted from the original signed trace flags. -/
def cycleCoreRaw : RawEndpointColoring D.core.map :=
  D.transport.restrictRaw ((traceSignedPairing K n M).rawColoring (traceNext K n))

private theorem trace_raw_eq_levels (f : MixedTraceSlots K n × Bool) :
    ((traceSignedPairing K n M).rawColoring (traceNext K n)).raw f =
      decide (traceFlagLevelNat K n M ((traceFlagMap K n M).r0 f) <
        traceFlagLevelNat K n M f) := by
  rcases f with ⟨a, b⟩
  change Bool.xor b (traceTranspose K n a) =
    decide ((slotColor K n a).val + Bool.toNat (Bool.xor (!b) (traceTranspose K n a)) <
      (slotColor K n a).val + Bool.toNat (Bool.xor b (traceTranspose K n a)))
  cases b <;> cases traceTranspose K n a <;> simp

private theorem trace_min_levels (f : MixedTraceSlots K n × Bool) :
    min (traceFlagLevelNat K n M f)
      (traceFlagLevelNat K n M ((traceFlagMap K n M).r0 f)) =
        (slotColor K n f.1).val := by
  rcases f with ⟨a, b⟩
  change min
    ((slotColor K n a).val + Bool.toNat (Bool.xor b (traceTranspose K n a)))
    ((slotColor K n a).val + Bool.toNat (Bool.xor (!b) (traceTranspose K n a))) = _
  cases b <;> cases traceTranspose K n a <;> simp

/-- The actual restricted raw role is determined by its old two endpoint levels. -/
theorem cycleCoreRaw_eq_level (f : D.core.Flag) :
    D.cycleCoreRaw.raw f =
      decide ((D.cycleLevel (Quotient.mk _ (D.core.map.r0 f))).val <
        (D.cycleLevel (Quotient.mk _ f)).val) := by
  change ((traceSignedPairing K n M).rawColoring (traceNext K n)).raw
      (D.transport.inclusion f) =
    decide ((D.transport.traceVertexLevel D.compatible
      (Quotient.mk _ (D.core.map.r0 f))).val <
      (D.transport.traceVertexLevel D.compatible (Quotient.mk _ f)).val)
  rw [D.transport.traceVertexLevel_mk, D.transport.traceVertexLevel_mk, D.transport.along]
  exact trace_raw_eq_levels (D.transport.inclusion f)

def cycleCoreColor (a : D.core.orientation.StartFlag) : Fin K :=
  slotColor K n (D.transport.inclusion a.val).1

theorem cycleCoreColor_min_levels (a : D.core.orientation.StartFlag) :
    (D.cycleCoreColor a).val =
      min (D.cycleLevel (Quotient.mk _ a.val)).val
        (D.cycleLevel (Quotient.mk _ (D.core.map.r0 a.val))).val := by
  change (slotColor K n (D.transport.inclusion a.val).1).val =
    min (D.transport.traceVertexLevel D.compatible (Quotient.mk _ a.val)).val
      (D.transport.traceVertexLevel D.compatible (Quotient.mk _ (D.core.map.r0 a.val))).val
  rw [D.transport.traceVertexLevel_mk, D.transport.traceVertexLevel_mk, D.transport.along]
  exact (trace_min_levels (D.transport.inclusion a.val)).symm

def cycleCorePairing : SignedPairing D.core.orientation.StartFlag :=
  D.core.orientation.startPairing D.cycleCoreRaw

def cycleHolonomy (root : D.core.orientation.StartFlag) : Bool :=
  D.core.map.degreeTwoCycleHolonomy root.val

theorem cycleFactorCount_pos (root : D.core.orientation.StartFlag) : 0 < K :=
  Nat.lt_of_le_of_lt (Nat.zero_le _)
    (slotColor K n (D.transport.inclusion root.val).1).isLt

theorem cycleFactorCountNeZero (root : D.core.orientation.StartFlag) : NeZero K :=
  ⟨Nat.ne_of_gt (D.cycleFactorCount_pos root)⟩

/-- No word identity is supplied: the word is read on the actual core walk. -/
def cycleHeightWord (hdef : (traceGraph K n M).defect = 0)
    (root : D.core.orientation.StartFlag) :
    CycleColoredContours.HeightWord K D.cycleVertexCount where
  length_pos := D.cycleVertexCount_pos root.val
  colors := D.core.map.degreeTwoCycleColors (D.cycle_degree_two hdef) D.connected
    root.val D.cycleLevel
  unitSteps := D.core.map.degreeTwoCycleColors_unitSteps (D.cycle_degree_two hdef) D.connected
    root.val D.cycleLevel D.cycleLevel_unit

variable (hdef : (traceGraph K n M).defect = 0) (root : D.core.orientation.StartFlag)

local notation "τ" => D.cycleHolonomy root

theorem cycleHeightWord_level (i : Fin D.cycleVertexCount) :
    (D.cycleHeightWord hdef root).level i = D.cycleLevel (D.core.map.degreeTwoVertexWalkEquiv
      (D.cycle_degree_two hdef) D.connected (Quotient.mk _ root.val) i) := by
  change D.cycleLevel (D.core.map.degreeTwoCycleVertexEquiv (D.cycle_degree_two hdef)
    D.connected root.val (i.val : ZMod D.cycleVertexCount)) = _
  exact congrArg D.cycleLevel
    (D.core.map.degreeTwoCycleVertexEquiv_natCast (D.cycle_degree_two hdef)
      D.connected root.val i)

/-- Closing the extracted literal word gives the actual core flag map. -/
def cycleNormalizationIso :
    FlagIso (CycleClosure.cycleMap (D.cycleHeightWord hdef root).length_pos τ) D.core.map :=
  CycleClosure.actualFlagIso D.core.map (D.cycle_degree_two hdef) D.connected root.val

@[simp] theorem cycleNormalizationIso_apply (x : CycleFlagCoordinates.Flag D.cycleVertexCount) :
    (D.cycleNormalizationIso hdef root).equiv x =
      D.core.map.degreeTwoCycleFlagEquiv (D.cycle_degree_two hdef) D.connected root.val x :=
  CycleClosure.actualFlagIso_equiv_apply D.core.map (D.cycle_degree_two hdef) D.connected root.val x

theorem cycleNormalizationIso_level_flag (x : CycleFlagCoordinates.Flag D.cycleVertexCount) :
    D.cycleLevel (Quotient.mk _ ((D.cycleNormalizationIso hdef root).equiv x)) =
      (D.cycleHeightWord hdef root).vertexLevel τ (Quotient.mk _ x) := by
  rcases x with ⟨i, b, c⟩
  rw [D.cycleNormalizationIso_apply hdef root]
  change D.cycleLevel (Quotient.mk _ (D.core.map.degreeTwoCycleFlag root.val (i, b, c))) =
    (D.cycleHeightWord hdef root).level i
  rw [D.core.map.degreeTwoCycleFlag_vertex (D.cycle_degree_two hdef) D.connected root.val]
  exact (D.cycleHeightWord_level hdef root i).symm

theorem cycleNormalizationIso_level
    (v : (CycleClosure.cycleMap (D.cycleHeightWord hdef root).length_pos τ).Vertex) :
    D.cycleLevel ((D.cycleNormalizationIso hdef root).vertexEquiv v) = (D.cycleHeightWord hdef root).vertexLevel τ v := by
  induction v using Quotient.inductionOn with
  | h f => exact D.cycleNormalizationIso_level_flag hdef root f

/-- Raw signs are derived from the original trace levels on every actual flag. -/
theorem cycleNormalizationIso_raw (x : CycleFlagCoordinates.Flag D.cycleVertexCount) :
    D.cycleCoreRaw.raw ((D.cycleNormalizationIso hdef root).equiv x) =
      ((D.cycleHeightWord hdef root).rawColoring τ).raw x := by
  letI : NeZero K := D.cycleFactorCountNeZero root
  rw [D.cycleCoreRaw_eq_level, (D.cycleHeightWord hdef root).rawColoring_eq_level]
  rw [← (D.cycleNormalizationIso hdef root).map0 x,
    D.cycleNormalizationIso_level_flag hdef root,
    D.cycleNormalizationIso_level_flag hdef root]

/-- The word's direction bit is the same literal forward raw role. -/
theorem cycleHeightWord_down (i : Fin D.cycleVertexCount) :
    (D.cycleHeightWord hdef root).down i = CycleClosure.actualForwardRawRoles D.core.map D.cycleCoreRaw
      (D.cycle_degree_two hdef) D.connected root.val i := by
  have h := D.cycleNormalizationIso_raw hdef root (i, false, false)
  change D.cycleCoreRaw.raw ((D.cycleNormalizationIso hdef root).equiv (i, false, false)) =
    (D.cycleHeightWord hdef root).down i at h
  exact h.symm

private theorem normalization_pairing_ext {α : Type*} {P Q : SignedPairing α}
    (hp : P.partner = Q.partner) (ht : P.transpose = Q.transpose) : P = Q := by
  cases P
  cases Q
  cases hp
  cases ht
  rfl

variable (hδ : D.core.orientation.stripRoleDifference root.val = false)
include hδ

theorem cycleNormalizationIso_endpoint (x : CycleFlagCoordinates.Flag D.cycleVertexCount) :
    D.core.orientation.endpoint ((D.cycleNormalizationIso hdef root).equiv x) =
      ((D.cycleHeightWord hdef root).orientation τ).endpoint x := by
  rw [D.cycleNormalizationIso_apply hdef root]
  change D.core.orientation.endpoint
      (D.core.map.degreeTwoCycleFlagEquiv (D.cycle_degree_two hdef) D.connected root.val x) =
    Bool.xor x.2.1 (x.2.2 && false)
  simpa only [hδ] using
    D.core.orientation.cycleFlag_endpoint D.connected (D.cycle_degree_two hdef) root x

def cycleNormalizationStartEquiv : ((D.cycleHeightWord hdef root).orientation τ).StartFlag ≃ D.core.orientation.StartFlag :=
  (D.cycleNormalizationIso hdef root).equiv.subtypeEquiv (fun x => by
    rw [D.cycleNormalizationIso_endpoint hdef root hδ])

@[simp] theorem cycleNormalizationStartEquiv_val (a : ((D.cycleHeightWord hdef root).orientation τ).StartFlag) :
    (D.cycleNormalizationStartEquiv hdef root hδ a).val =
      (D.cycleNormalizationIso hdef root).equiv a.val := rfl

theorem cycleNormalizationStartEquiv_boundaryStep (a : ((D.cycleHeightWord hdef root).orientation τ).StartFlag) :
    D.cycleNormalizationStartEquiv hdef root hδ (((D.cycleHeightWord hdef root).orientation τ).boundaryStep a) =
      D.core.orientation.boundaryStep (D.cycleNormalizationStartEquiv hdef root hδ a) := by
  apply Subtype.ext
  exact ((D.cycleNormalizationIso hdef root).map1 _).trans
    (congrArg D.core.map.r1 ((D.cycleNormalizationIso hdef root).map0 a.val))

def cycleNormalizationCoordinates :
    (Fin D.cycleVertexCount × Bool) ≃ D.core.orientation.StartFlag :=
  ((D.cycleHeightWord hdef root).startEquiv τ).trans (D.cycleNormalizationStartEquiv hdef root hδ)

theorem cycleNormalizationCoordinates_boundaryStep (x : Fin D.cycleVertexCount × Bool) :
    D.core.orientation.boundaryStep (D.cycleNormalizationCoordinates hdef root hδ x) =
      D.cycleNormalizationCoordinates hdef root hδ
        (CycleOrientationCoordinates.forward (D.cycleHeightWord hdef root).length_pos τ x) := by
  letI : NeZero K := D.cycleFactorCountNeZero root
  change D.core.orientation.boundaryStep
      (D.cycleNormalizationStartEquiv hdef root hδ ((D.cycleHeightWord hdef root).startEquiv τ x)) = _
  rw [← D.cycleNormalizationStartEquiv_boundaryStep hdef root hδ,
    (D.cycleHeightWord hdef root).boundaryStep_startEquiv]
  rfl

theorem cycleNormalizationStartEquiv_transpose (a : ((D.cycleHeightWord hdef root).orientation τ).StartFlag) :
    D.cycleCorePairing.transpose (D.cycleNormalizationStartEquiv hdef root hδ a) =
      ((D.cycleHeightWord hdef root).corePairing τ).transpose a := by
  change (D.core.orientation.startPairing D.cycleCoreRaw).transpose _ =
    (((D.cycleHeightWord hdef root).orientation τ).startPairing ((D.cycleHeightWord hdef root).rawColoring τ)).transpose a
  rw [FaceOrientation.startPairing_transpose, FaceOrientation.startPairing_transpose]
  exact D.cycleNormalizationIso_raw hdef root a.val

theorem cycleNormalizationStartEquiv_partner (a : ((D.cycleHeightWord hdef root).orientation τ).StartFlag) :
    D.cycleNormalizationStartEquiv hdef root hδ (((D.cycleHeightWord hdef root).corePairing τ).partner a) =
      D.cycleCorePairing.partner (D.cycleNormalizationStartEquiv hdef root hδ a) := by
  apply Subtype.ext
  change (D.cycleNormalizationIso hdef root).equiv
      (InvolutionPairColoring.start (CycleClosure.cycleMap (D.cycleHeightWord hdef root).length_pos τ).r0
        ((D.cycleHeightWord hdef root).orientation τ).endpoint ((CycleClosure.cycleMap (D.cycleHeightWord hdef root).length_pos τ).r2 a.val)) =
    InvolutionPairColoring.start D.core.map.r0 D.core.orientation.endpoint
      (D.core.map.r2 ((D.cycleNormalizationIso hdef root).equiv a.val))
  rw [← (D.cycleNormalizationIso hdef root).map2 a.val]
  unfold InvolutionPairColoring.start
  rw [D.cycleNormalizationIso_endpoint hdef root hδ]
  by_cases hb : ((D.cycleHeightWord hdef root).orientation τ).endpoint
      ((CycleClosure.cycleMap (D.cycleHeightWord hdef root).length_pos τ).r2 a.val) = true
  · simp only [if_pos hb]
    exact (D.cycleNormalizationIso hdef root).map0 _
  · simp only [if_neg hb]

theorem cycleNormalizationStartEquiv_color (a : ((D.cycleHeightWord hdef root).orientation τ).StartFlag) :
    D.cycleCoreColor (D.cycleNormalizationStartEquiv hdef root hδ a) = (D.cycleHeightWord hdef root).coreColor τ a := by
  letI : NeZero K := D.cycleFactorCountNeZero root
  apply Fin.ext
  rw [D.cycleCoreColor_min_levels, (D.cycleHeightWord hdef root).coreColor_min_vertexLevels]
  change min
      (D.cycleLevel (Quotient.mk _ ((D.cycleNormalizationIso hdef root).equiv a.val))).val
      (D.cycleLevel (Quotient.mk _
        (D.core.map.r0 ((D.cycleNormalizationIso hdef root).equiv a.val)))).val = _
  rw [← (D.cycleNormalizationIso hdef root).map0 a.val,
    D.cycleNormalizationIso_level_flag hdef root,
    D.cycleNormalizationIso_level_flag hdef root]

theorem cycleNormalizationCoordinates_transpose (x : Fin D.cycleVertexCount × Bool) :
    D.cycleCorePairing.transpose (D.cycleNormalizationCoordinates hdef root hδ x) = (D.cycleHeightWord hdef root).down x.1 := by
  letI : NeZero K := D.cycleFactorCountNeZero root
  change D.cycleCorePairing.transpose
      (D.cycleNormalizationStartEquiv hdef root hδ ((D.cycleHeightWord hdef root).startEquiv τ x)) = _
  rw [D.cycleNormalizationStartEquiv_transpose hdef root hδ, (D.cycleHeightWord hdef root).corePairing_transpose]

theorem cycleNormalizationCoordinates_partner (x : Fin D.cycleVertexCount × Bool) :
    D.cycleCorePairing.partner (D.cycleNormalizationCoordinates hdef root hδ x) =
      D.cycleNormalizationCoordinates hdef root hδ (x.1, !x.2) := by
  letI : NeZero K := D.cycleFactorCountNeZero root
  change D.cycleCorePairing.partner
      (D.cycleNormalizationStartEquiv hdef root hδ ((D.cycleHeightWord hdef root).startEquiv τ x)) = _
  rw [← D.cycleNormalizationStartEquiv_partner hdef root hδ, (D.cycleHeightWord hdef root).corePairing_partner]
  rfl

theorem cycleNormalizationCoordinates_color (x : Fin D.cycleVertexCount × Bool) :
    D.cycleCoreColor (D.cycleNormalizationCoordinates hdef root hδ x) = (D.cycleHeightWord hdef root).edgeColor x.1 := by
  change D.cycleCoreColor
      (D.cycleNormalizationStartEquiv hdef root hδ ((D.cycleHeightWord hdef root).startEquiv τ x)) = _
  rw [D.cycleNormalizationStartEquiv_color hdef root hδ]
  change (D.cycleHeightWord hdef root).edgeColor ((((D.cycleHeightWord hdef root).startEquiv τ).symm ((D.cycleHeightWord hdef root).startEquiv τ x)).1) = _
  rw [Equiv.symm_apply_apply]

/-- Even the entire signed matching is the same actual restricted matching. -/
theorem cycleNormalization_pairing_relabel :
    ((D.cycleHeightWord hdef root).corePairing τ).relabel (D.cycleNormalizationStartEquiv hdef root hδ) =
      D.cycleCorePairing := by
  apply normalization_pairing_ext
  · apply Equiv.ext
    intro f
    obtain ⟨a, rfl⟩ := (D.cycleNormalizationStartEquiv hdef root hδ).surjective f
    rw [SignedPairing.relabel_partner, D.cycleNormalizationStartEquiv_partner hdef root hδ]
  · funext f
    obtain ⟨a, rfl⟩ := (D.cycleNormalizationStartEquiv hdef root hδ).surjective f
    rw [SignedPairing.relabel_transpose, D.cycleNormalizationStartEquiv_transpose hdef root hδ]

end
end GinibreProducts.Ribbon.TraceCorePruning
