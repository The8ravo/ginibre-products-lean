import GinibreProducts.Ribbon.CyclePacketRecovery
import GinibreProducts.Ribbon.TraceBoundaryPhases

/-! # Original endpoint levels of every retained decoded cycle flag -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.CycleTraceDecoding
noncomputable section

open CycleColoredContours SignedPairing
open GinibreProducts.TraceExpansion

variable {K N : ℕ} [NeZero K] {W : HeightWord K N} {τ : Bool}

omit [NeZero K] in
theorem corePresentation_start (a : (W.orientation τ).StartFlag) :
    (corePresentation W τ).equiv a.val = (a, false) := by
  change ((W.orientation τ).sideStartEquiv (Quotient.mk _ a.val),
    (W.orientation τ).endpoint a.val) = _
  rw [← (W.orientation τ).sideStartEquiv_symm_apply a,
    (W.orientation τ).sideStartEquiv.apply_symm_apply, a.property]

omit [NeZero K] in
theorem corePresentation_end (a : (W.orientation τ).StartFlag) :
    (corePresentation W τ).equiv ((CycleClosure.cycleMap W.length_pos τ).r0 a.val) =
      (a, true) := by
  rw [(corePresentation W τ).map0, corePresentation_start]
  rfl

namespace Packet

variable (P : Packet W τ)

def coreTraceFlag (f : CycleFlagCoordinates.Flag N) : MixedTraceSlots K P.powers × Bool :=
  P.expansionIso.equiv (P.retainedFlag f)

theorem coreTraceFlag_start (a : (W.orientation τ).StartFlag) :
    P.coreTraceFlag a.val =
      (P.chart.slots ⟨a, Fin.last (W.length τ P.sizes a)⟩, false) := by
  change (P.chart.slots
    ⟨((corePresentation W τ).equiv a.val).1,
      Fin.last (W.length τ P.sizes ((corePresentation W τ).equiv a.val).1)⟩,
    ((corePresentation W τ).equiv a.val).2) = _
  rw [corePresentation_start]

theorem coreTraceFlag_end (a : (W.orientation τ).StartFlag) :
    P.coreTraceFlag ((CycleClosure.cycleMap W.length_pos τ).r0 a.val) =
      (P.chart.slots ⟨a, Fin.last (W.length τ P.sizes a)⟩, true) := by
  change (P.chart.slots
    ⟨((corePresentation W τ).equiv
      ((CycleClosure.cycleMap W.length_pos τ).r0 a.val)).1,
      Fin.last (W.length τ P.sizes ((corePresentation W τ).equiv
        ((CycleClosure.cycleMap W.length_pos τ).r0 a.val)).1)⟩,
    ((corePresentation W τ).equiv
      ((CycleClosure.cycleMap W.length_pos τ).r0 a.val)).2) = _
  rw [corePresentation_end]

theorem coreTraceFlag_start_level (x : CycleColoredContours.Coordinate N) :
    traceFlagLevelNat K P.powers P.matching
      (P.coreTraceFlag (W.startEquiv τ x).val) = (W.level x.1).val := by
  rw [P.coreTraceFlag_start, traceFlagLevelNat_start_eq,
    P.chart.color_image, P.chart.transpose_image, boundaryExpandColor_last]
  simp only [boundaryExpandPartialPairing, boundaryExpand_transpose_last,
    W.corePairing_transpose, HeightWord.coreColor, Equiv.symm_apply_apply]
  cases h : W.down x.1 with
  | false => rw [W.edgeColor_up x.1 h]; rfl
  | true =>
    rw [W.edgeColor_down x.1 h]
    have hs := (W.down_eq_true_iff x.1).mp h
    simp only [Bool.toNat_true]
    omega

theorem coreTraceFlag_end_level (x : CycleColoredContours.Coordinate N) :
    traceFlagLevelNat K P.powers P.matching
      (P.coreTraceFlag ((CycleClosure.cycleMap W.length_pos τ).r0
        (W.startEquiv τ x).val)) = (W.level (W.next x.1)).val := by
  rw [P.coreTraceFlag_end, traceFlagLevelNat_end_eq,
    P.chart.color_image, P.chart.transpose_image, boundaryExpandColor_last]
  simp only [boundaryExpandPartialPairing, boundaryExpand_transpose_last,
    W.corePairing_transpose, HeightWord.coreColor, Equiv.symm_apply_apply]
  cases h : W.down x.1 with
  | false =>
    rw [W.edgeColor_up x.1 h]
    have hs := (W.down_eq_false_iff x.1).mp h
    simpa only [Bool.not_false, Bool.toNat_true] using hs.symm
  | true =>
    rw [W.edgeColor_down x.1 h]
    have hs := (W.down_eq_true_iff x.1).mp h
    simp only [Bool.not_true, Bool.toNat_false, Nat.add_zero]
    omega

/-- The literal decoded flag carries the original bounded cycle level. -/
theorem coreTraceFlag_level (f : CycleFlagCoordinates.Flag N) :
    traceFlagLevelNat K P.powers P.matching (P.coreTraceFlag f) =
      (W.vertexLevel τ (Quotient.mk _ f)).val := by
  cases he : (W.orientation τ).endpoint f with
  | false =>
    let a : (W.orientation τ).StartFlag := ⟨f, he⟩
    obtain ⟨x, hx⟩ := (W.startEquiv τ).surjective a
    have hf : (W.startEquiv τ x).val = f := congrArg Subtype.val hx
    rw [← hf, W.vertexLevel_startEquiv]
    exact P.coreTraceFlag_start_level x
  | true =>
    let a : (W.orientation τ).StartFlag :=
      ⟨(CycleClosure.cycleMap W.length_pos τ).r0 f, by
        rw [(W.orientation τ).along, he]
        rfl⟩
    obtain ⟨x, hx⟩ := (W.startEquiv τ).surjective a
    have hf : (CycleClosure.cycleMap W.length_pos τ).r0 (W.startEquiv τ x).val = f := by
      rw [congrArg Subtype.val hx]
      exact (CycleClosure.cycleMap W.length_pos τ).involutive0 f
    rw [← hf, W.vertexLevel_r0_startEquiv]
    exact P.coreTraceFlag_end_level x

end Packet
end
end GinibreProducts.Ribbon.CycleTraceDecoding

namespace GinibreProducts.Ribbon.CycleRootedPackets.RootedPacketAt
noncomputable section

open CycleTraceDecoding GinibreProducts.TraceExpansion

variable {K : ℕ} [NeZero K] {τ : Bool} {n : Fin (faceCount τ) → ℕ}
    (P : RootedPacketAt K τ n)

theorem originalFlag_level (f : CycleFlagCoordinates.Flag P.length) :
    traceFlagLevelNat K n P.matching (P.originalFlag f) =
      (P.word.vertexLevel τ (Quotient.mk _ f)).val := by
  rcases P with ⟨N, W, p, hlower, hpowers⟩
  subst n
  exact p.coreTraceFlag_level f

theorem canonicalCycleIso_level (f : CycleFlagCoordinates.Flag P.length) :
    P.canonical.cycleLevelNat (Quotient.mk _ (P.canonicalCycleIso.equiv f)) =
      (P.word.vertexLevel τ (Quotient.mk _ f)).val := by
  change traceFlagLevelNat K n P.matching
    (P.canonical.transport.inclusion (P.canonicalCycleIso.equiv f)) = _
  rw [P.canonicalCycleIso_inclusion]
  exact P.originalFlag_level f

end
end GinibreProducts.Ribbon.CycleRootedPackets.RootedPacketAt
