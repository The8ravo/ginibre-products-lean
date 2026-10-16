import GinibreProducts.Ribbon.CyclePacketLevels

/-! # The actual lower cut recovered from a rooted cycle packet -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.CycleTraceDecoding
noncomputable section

open CycleColoredContours SignedPairing
open GinibreProducts.TraceExpansion

variable {K N : ℕ} [NeZero K]

def firstFace (τ : Bool) : Fin (faceCount τ) := ⟨0, by cases τ <;> decide⟩

omit [NeZero K] in
/-- The standalone root is on face zero in the constructed actual labels. -/
theorem faceLabel_root (W : HeightWord K N) (τ : Bool) :
    faceLabel W τ (W.startEquiv τ (⟨0, W.length_pos⟩, false)) = firstFace τ := by
  cases τ with
  | true =>
    change (_ : Fin 1) = _
    exact Subsingleton.elim _ _
  | false =>
    have hr : (CycleClosure.cycleFaceEquivBool W.length_pos).symm false =
        Quotient.mk _ (CycleClosure.cycleRoot W.length_pos) := by rfl
    change finTwoEquiv.symm (CycleClosure.cycleFaceEquivBool W.length_pos
      (Quotient.mk _ (CycleClosure.cycleRoot W.length_pos))) = 0
    rw [← hr, Equiv.apply_symm_apply]
    rfl

omit [NeZero K] in
theorem heightWord_root_lower (W : HeightWord K N) (τ : Bool)
    (h : CycleColorBlocks.IsLower W.colors 0) :
    (CycleClosure.cycleMap W.length_pos τ).IsLowerVertex
      (fun v => (W.vertexLevel τ v).val)
      (Quotient.mk _ (CycleClosure.cycleRoot W.length_pos)) := by
  apply ((CycleClosure.cycleMap W.length_pos τ).isLowerVertex_iff_corner_neighbors
    (fun v => (W.vertexLevel τ v).val) (CycleClosure.cycleRoot W.length_pos)
    (CycleClosure.cycleMap_degree_two W.length_pos τ _)).mpr
  constructor
  · change (W.level (W.next ⟨0, W.length_pos⟩)).val =
      (W.level ⟨0, W.length_pos⟩).val + 1
    change (W.colors (W.position (W.next ⟨0, W.length_pos⟩))).val =
      (W.colors (W.position ⟨0, W.length_pos⟩)).val + 1
    rw [W.position_next]
    simpa only [HeightWord.position,
      Nat.cast_zero, zero_add] using h.2
  · rw [CycleClosure.cycleMap_r1, CycleClosure.cycleMap_r0]
    change (W.level (W.prev ⟨0, W.length_pos⟩)).val =
      (W.level ⟨0, W.length_pos⟩).val + 1
    change (W.colors (W.position (W.prev ⟨0, W.length_pos⟩))).val =
      (W.colors (W.position ⟨0, W.length_pos⟩)).val + 1
    rw [W.position_prev]
    simpa only [HeightWord.position,
      Nat.cast_zero] using h.1

namespace Packet

variable {W : HeightWord K N} {τ : Bool} (P : Packet W τ)

theorem chart_label (x : BoundarySlots (W.length τ P.sizes)) :
    (P.chart.slots x).1 = faceLabel W τ x.1 :=
  P.data.slots_label
    (boundaryExpandPartialPairing (W.corePairing τ) (W.length τ P.sizes)
      (W.phase τ) (W.contours τ P.sizes P.contours))
    (boundaryExpandColor (W.length τ P.sizes) (W.phase τ) (W.coreColor τ))
    (W.expanded_letter τ P.sizes P.contours) x

theorem coreTraceFlag_root_face :
    (P.coreTraceFlag (CycleClosure.cycleRoot W.length_pos)).1.1 = firstFace τ := by
  change (P.coreTraceFlag
    (W.startEquiv τ (⟨0, W.length_pos⟩, false)).val).1.1 = _
  rw [P.coreTraceFlag_start]
  exact (P.chart_label _).trans (faceLabel_root W τ)

end Packet
end
end GinibreProducts.Ribbon.CycleTraceDecoding

namespace GinibreProducts.Ribbon.CycleRootedPackets.RootedPacketAt
noncomputable section

open CycleTraceDecoding GinibreProducts.TraceExpansion

variable {K : ℕ} [NeZero K] {τ : Bool} {n : Fin (faceCount τ) → ℕ}
    (P : RootedPacketAt K τ n)

theorem originalFlag_root_face :
    (P.originalFlag (CycleClosure.cycleRoot P.word.length_pos)).1.1 = firstFace τ := by
  rcases P with ⟨N, W, p, hlower, hpowers⟩
  subst n
  exact p.coreTraceFlag_root_face

theorem canonicalRoot_lower :
    P.canonical.core.map.IsLowerVertex P.canonical.cycleLevelNat
      (Quotient.mk _ P.canonicalRoot.val) := by
  apply (P.canonical.core.map.isLowerVertex_iff_corner_neighbors
    P.canonical.cycleLevelNat P.canonicalRoot.val
    (P.canonical.cycle_degree_two P.matching_defect _)).mpr
  have h := ((CycleClosure.cycleMap P.word.length_pos τ).isLowerVertex_iff_corner_neighbors
    (fun v => (P.word.vertexLevel τ v).val) (CycleClosure.cycleRoot P.word.length_pos)
    (CycleClosure.cycleMap_degree_two P.word.length_pos τ _)).mp
      (heightWord_root_lower P.word τ P.isLower)
  change P.canonical.cycleLevelNat (Quotient.mk _
      (P.canonical.core.map.r0 (P.canonicalCycleIso.equiv
        (CycleClosure.cycleRoot P.word.length_pos)))) =
      P.canonical.cycleLevelNat (Quotient.mk _ (P.canonicalCycleIso.equiv
        (CycleClosure.cycleRoot P.word.length_pos))) + 1 ∧
    P.canonical.cycleLevelNat (Quotient.mk _
      (P.canonical.core.map.r0 (P.canonical.core.map.r1 (P.canonicalCycleIso.equiv
        (CycleClosure.cycleRoot P.word.length_pos))))) =
      P.canonical.cycleLevelNat (Quotient.mk _ (P.canonicalCycleIso.equiv
        (CycleClosure.cycleRoot P.word.length_pos))) + 1
  simpa only [← P.canonicalCycleIso.map1, ← P.canonicalCycleIso.map0,
    P.canonicalCycleIso_level] using h

theorem canonicalRoot_face :
    (Quotient.mk P.canonical.core.map.faceSetoid P.canonicalRoot.val :
      P.canonical.core.map.Face) =
      P.canonical.cycleTraceFace (NeZero.pos K) P.powers_pos (firstFace τ) := by
  apply (P.canonical.cycleTraceFaceEquiv (NeZero.pos K) P.powers_pos).injective
  have h := P.canonical.cycleTraceFaceLabel_inclusion P.canonicalRoot.val
  rw [P.canonicalRoot_original] at h
  exact (h.trans P.originalFlag_root_face).trans
    (P.canonical.cycleTraceFace_label (NeZero.pos K) P.powers_pos (firstFace τ)).symm

/-- An actual original lower-corner occurrence on the same transported
first trace face, recovered without a supplied cut witness. -/
def reverseCut : TraceZeroCore.Cuts P.zeroMatching (faceCount_pos (τ := τ))
    (NeZero.pos K) P.powers_pos (firstFace τ) :=
  ⟨Quotient.mk _ P.canonicalRoot.val, P.canonicalRoot_lower, P.canonicalRoot_face⟩

theorem reverseCut_start :
    P.canonical.cycleLowerCutStart (NeZero.pos K) P.powers_pos (firstFace τ) P.reverseCut =
      P.canonicalRoot :=
  P.canonical.core.orientation.cornerStartEquiv.apply_symm_apply P.canonicalRoot

theorem reverseCut_original :
    P.canonical.transport.inclusion
      (P.canonical.cycleLowerCutStart (NeZero.pos K) P.powers_pos (firstFace τ)
        P.reverseCut).val = P.originalFlag (CycleClosure.cycleRoot P.word.length_pos) := by
  rw [P.reverseCut_start]
  exact P.canonicalRoot_original

theorem canonicalRoot_role :
    P.canonical.core.orientation.stripRoleDifference P.canonicalRoot.val = false := by
  change Bool.xor
    (P.canonical.core.orientation.endpoint (P.canonicalCycleIso.equiv
      (CycleClosure.cycleRoot P.word.length_pos)))
    (P.canonical.core.orientation.endpoint (P.canonical.core.map.r2
      (P.canonicalCycleIso.equiv (CycleClosure.cycleRoot P.word.length_pos)))) = false
  rw [← P.canonicalCycleIso.map2, P.canonicalCycleIso_endpoint, P.canonicalCycleIso_endpoint]
  rfl

def falseMatching {n : Fin 2 → ℕ} (P : RootedPacketAt K false n) :
    TraceTwoFaceFalseMatching K n :=
  ⟨P.zeroMatching,
    (TraceCorePruning.cycleRole_eq_twoFaceRole P.zeroMatching P.canonical P.canonicalRoot).symm.trans
      P.canonicalRoot_role⟩

@[simp] theorem falseMatching_val {n : Fin 2 → ℕ} (P : RootedPacketAt K false n) :
    P.falseMatching.val = P.zeroMatching := rfl

end
end GinibreProducts.Ribbon.CycleRootedPackets.RootedPacketAt
