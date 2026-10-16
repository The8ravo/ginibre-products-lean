import GinibreProducts.Ribbon.TraceCycleRows
import GinibreProducts.Ribbon.TraceZeroCore
import GinibreProducts.Ribbon.TraceOwnedExpansionMarks
import GinibreProducts.Ribbon.CyclePacketRoot
import GinibreProducts.Ribbon.BoundaryDecoderUniqueness

/-!
# Extracting the actual marked cycle packet from every original lower cut

The word, contours, and whole-face marks are read from one common actual
pruning. The public one-face and two-face false-role constructors take an
original matching and a literal lower cut only. All coordinate, phase,
letter, role, and reconstruction equalities are conclusions.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.TraceCycleForward
noncomputable section

open TraceExpansion Series.TreeContour CycleColoredContours SignedPairing
open CycleTraceDecoding CycleRootedPackets

variable {s K : ℕ} [NeZero K] {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}

def faceZero (τ : Bool) : Fin (faceCount τ) := firstFace τ

/-- The actual coordinate data are outputs of the common pruning history. -/
structure Coordinates (D : TraceCorePruning K n M)
    (root : D.core.orientation.StartFlag) (W : HeightWord K D.cycleVertexCount) (τ : Bool) where
  coreIso : FlagIso (CycleClosure.cycleMap W.length_pos τ) D.core.map
  coreStart : (W.orientation τ).StartFlag ≃ D.core.orientation.StartFlag
  coreStart_val : ∀ a, (coreStart a).val = coreIso.equiv a.val
  coreStart_root : coreStart (W.startEquiv τ (⟨0, W.length_pos⟩, false)) = root
  sizes : CycleColoredContours.Coordinate D.cycleVertexCount → ℕ
  contours : W.IndependentContours sizes
  oldSlots : BoundarySlots (W.length τ sizes) ≃ BoundarySlots D.transport.expansionLength
  oldSlots_block : ∀ x, (oldSlots x).1 = coreStart x.1
  oldSlots_position : ∀ x, (oldSlots x).2.val = x.2.val
  oldSlots_next : ∀ x,
    oldSlots (boundaryExpandNext (W.length τ sizes) (W.orientation τ).boundaryStep x) =
      boundaryExpandNext D.transport.expansionLength D.core.orientation.boundaryStep (oldSlots x)
  oldSlots_phase : ∀ x,
    boundaryExpandPhase (W.length τ sizes) (W.phase τ) x =
      boundaryExpandPhase D.transport.expansionLength D.transport.traceExpansionPhase (oldSlots x)
  oldSlots_last : ∀ a,
    oldSlots ⟨a, Fin.last (W.length τ sizes a)⟩ =
      ⟨coreStart a, Fin.last (D.transport.expansionLength (coreStart a))⟩
  original_partner : ∀ x,
    M.partner (D.transport.traceExpansionSlots D.history.contractsDeletedSides (oldSlots x)) =
      D.transport.traceExpansionSlots D.history.contractsDeletedSides
        (oldSlots ((boundaryExpandPartialPairing (W.corePairing τ) (W.length τ sizes)
          (W.phase τ) (W.contours τ sizes contours)).partner x))

end
end GinibreProducts.Ribbon.TraceCycleForward

namespace GinibreProducts.Ribbon.TraceCorePruning
noncomputable section

open TraceExpansion Series.TreeContour TraceCycleForward

variable {s K : ℕ} [NeZero K] {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}
    (D : TraceCorePruning K n M) (hdef : (traceGraph K n M).defect = 0)
    (root : D.core.orientation.StartFlag)
    (hδ : D.core.orientation.stripRoleDifference root.val = false)

/-- Changing the proved holonomy index changes no actual datum. -/
def cycleExtractionCoordinates (τ : Bool) (hτ : D.cycleHolonomy root = τ) :
    Coordinates D root (D.cycleHeightWord hdef root) τ := by
  subst τ
  exact {
    coreIso := D.cycleNormalizationIso hdef root
    coreStart := D.cycleNormalizationStartEquiv hdef root hδ
    coreStart_val := D.cycleNormalizationStartEquiv_val hdef root hδ
    coreStart_root := D.cycleNormalizationCoordinates_root hdef root hδ
    sizes := D.cycleRowSizes hdef root hδ
    contours := D.cycleRowContours hdef root hδ
    oldSlots := D.cycleRowSlotEquiv hdef root hδ
    oldSlots_block := fun _ => rfl
    oldSlots_position := D.cycleRowSlotEquiv_position hdef root hδ
    oldSlots_next := D.cycleRowSlotEquiv_next hdef root hδ
    oldSlots_phase := D.cycleRowSlotEquiv_phase hdef root hδ
    oldSlots_last := D.cycleRowSlotEquiv_last hdef root hδ
    original_partner := by
      intro x
      have h := (D.cycleOriginalWordChart hdef root hδ).matching_partner_image x
      rw [D.cycleOriginalWordChart_matching hdef root hδ] at h
      exact h }

omit [NeZero K] in
theorem cycleHeightWord_lower_count :
    Nat.card (CycleColorBlocks.lowerSet (D.cycleHeightWord hdef root).colors) =
      D.cycleLowerCount :=
  D.core.map.degreeTwoCycleColors_lower_card (D.cycle_degree_two hdef)
    D.connected root.val D.cycleLevel

end
end GinibreProducts.Ribbon.TraceCorePruning

namespace GinibreProducts.Ribbon.TraceCycleForward
noncomputable section

open TraceExpansion Series.TreeContour CycleColoredContours SignedPairing
open CycleTraceDecoding CycleRootedPackets

variable {s K : ℕ} [NeZero K] {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}
    {D : TraceCorePruning K n M} {root : D.core.orientation.StartFlag}
    {W : HeightWord K D.cycleVertexCount} {τ : Bool}

namespace Coordinates

variable (C : Coordinates D root W τ)

def slots : BoundarySlots (W.length τ C.sizes) ≃ MixedTraceSlots K n :=
  C.oldSlots.trans (D.transport.traceExpansionSlots D.history.contractsDeletedSides)

def labels (hn : ∀ j, 0 < n j) : Fin (faceCount τ) ≃ Fin s :=
  (faceEquivFin W τ).symm.trans
    (C.coreIso.faceEquiv.trans (D.cycleTraceFaceEquiv (NeZero.pos K) hn))

theorem core_label (hn : ∀ j, 0 < n j) (a : (W.orientation τ).StartFlag) :
    C.labels hn (faceLabel W τ a) =
      D.transport.traceFaceLabel (Quotient.mk D.core.map.faceSetoid (C.coreStart a).val) := by
  change D.transport.traceFaceLabel
    (C.coreIso.faceEquiv ((faceEquivFin W τ).symm
      (faceEquivFin W τ (Quotient.mk _ a.val)))) = _
  rw [Equiv.symm_apply_apply, FlagIso.faceEquiv_mk, ← C.coreStart_val]

theorem slots_label (hn : ∀ j, 0 < n j) (x : BoundarySlots (W.length τ C.sizes)) :
    (C.slots x).1 = C.labels hn (faceLabel W τ x.1) := by
  change (D.transport.traceExpansionSlots D.history.contractsDeletedSides (C.oldSlots x)).1 = _
  rw [D.transport.traceExpansionSlots_label, C.oldSlots_block]
  exact (C.core_label hn x.1).symm

theorem labels_root (hn : ∀ j, 0 < n j) :
    C.labels hn (faceZero τ) =
      D.transport.traceFaceLabel (Quotient.mk D.core.map.faceSetoid root.val) := by
  have h := C.core_label hn (W.startEquiv τ (⟨0, W.length_pos⟩, false))
  rw [faceLabel_root, C.coreStart_root] at h
  exact h

theorem slots_next (x : BoundarySlots (W.length τ C.sizes)) :
    C.slots (boundaryExpandNext (W.length τ C.sizes) (W.orientation τ).boundaryStep x) =
      traceNext K n (C.slots x) := by
  change D.transport.traceExpansionSlots D.history.contractsDeletedSides (C.oldSlots _) = _
  rw [C.oldSlots_next]
  exact (D.transport.tracePruningWordChart D.history.contractsDeletedEdges
    D.history.contractsDeletedSides D.history.firstReturnCompatible).next_image _

theorem slots_phase (x : BoundarySlots (W.length τ C.sizes)) :
    boundaryExpandPhase (W.length τ C.sizes) (W.phase τ) x = traceSlotPhase K n (C.slots x) := by
  rw [C.oldSlots_phase, D.transport.traceExpansionPhase_original D.history.contractsDeletedSides]
  rfl

def chart :
    TraceWordChart
      (boundaryExpandPartialPairing (W.corePairing τ) (W.length τ C.sizes) (W.phase τ)
        (W.contours τ C.sizes C.contours))
      (boundaryExpandNext (W.length τ C.sizes) (W.orientation τ).boundaryStep)
      K (boundaryExpandColor (W.length τ C.sizes) (W.phase τ) (W.coreColor τ)) n where
  slots := C.slots
  next_image := C.slots_next
  letter_image x := by
    rw [W.expanded_letter, C.slots_phase]
    exact (traceSlotLetter_eq_ginibreLetter K n (NeZero.pos K) _).symm

theorem chart_matching : C.chart.matching = M :=
  C.chart.matching_unique M C.original_partner

/-- The original first-block peak, pulled back as a full gap occurrence. -/
def peak (hn : ∀ j, 0 < n j) (j : Fin (faceCount τ)) : BoundarySlots (W.length τ C.sizes) :=
  C.oldSlots.symm (D.expandedPeak hn (C.labels hn j))

theorem peak_original (hn : ∀ j, 0 < n j) (j : Fin (faceCount τ)) :
    C.oldSlots (C.peak hn j) = D.expandedPeak hn (C.labels hn j) :=
  C.oldSlots.apply_symm_apply _

theorem peak_label (hn : ∀ j, 0 < n j) (j : Fin (faceCount τ)) :
    faceLabel W τ (C.peak hn j).1 = j := by
  apply (C.labels hn).injective
  have h := C.slots_label hn (C.peak hn j)
  change (D.transport.traceExpansionSlots D.history.contractsDeletedSides
    (C.oldSlots (C.peak hn j))).1 = _ at h
  rw [C.peak_original hn j, D.expandedPeak_slots_face] at h
  exact h.symm

theorem peak_phase (hn : ∀ j, 0 < n j) (j : Fin (faceCount τ)) :
    boundaryExpandPhase (W.length τ C.sizes) (W.phase τ) (C.peak hn j) =
      (K : ZMod (2 * K)) := by
  rw [C.oldSlots_phase, C.peak_original hn j, D.expandedPeak_phase]

def marks (hn : ∀ j, 0 < n j) : Marks W τ C.sizes :=
  fun j => ⟨C.peak hn j, C.peak_label hn j, C.peak_phase hn j⟩

/-- The packet contains the actual independent contours and original whole-face marks. -/
def packet (hn : ∀ j, 0 < n j) : Packet W τ where
  sizes := C.sizes
  contours := C.contours
  marks := C.marks hn

theorem packet_mark_original (hn : ∀ j, 0 < n j) (j : Fin (faceCount τ)) :
    C.oldSlots ((C.packet hn).marks j).val = D.expandedPeak hn (C.labels hn j) :=
  C.peak_original hn j

theorem packet_mark_position (hn : ∀ j, 0 < n j) (j : Fin (faceCount τ)) :
    (C.slots ((C.packet hn).marks j).val).2.val = K := by
  change (D.transport.traceExpansionSlots D.history.contractsDeletedSides
    (C.oldSlots (C.peak hn j))).2.val = K
  rw [C.peak_original hn j]
  exact D.expandedPeak_slots_val hn _

private theorem inverse_iterate {α β : Type*} (e : α ≃ β)
    (p : Equiv.Perm α) (q : Equiv.Perm β) (h : ∀ x, e (p x) = q (e x))
    (m : ℕ) (x : α) : e ((p.symm^[m]) x) = (q.symm^[m]) (e x) := by
  have hi : ∀ y, e (p.symm y) = q.symm (e y) := by
    intro y
    apply q.injective
    rw [q.apply_symm_apply, ← h, p.apply_symm_apply]
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', hi, ih, Function.iterate_succ_apply']

theorem packet_start_original (hn : ∀ j, 0 < n j) (j : Fin (faceCount τ))
    (hlen : 0 < (traceLetters K (n (C.labels hn j))).length) :
    C.slots
      (((boundaryExpandNext (W.length τ C.sizes) (W.orientation τ).boundaryStep).symm^[K])
        ((C.packet hn).marks j).val) =
      (traceFaceMark K n (C.labels hn j) hlen).1 := by
  change D.transport.traceExpansionSlots D.history.contractsDeletedSides (C.oldSlots _) = _
  rw [inverse_iterate C.oldSlots _ _ C.oldSlots_next K,
    C.packet_mark_original hn j]
  exact D.expandedPeak_inverse_start_slots hn _ hlen

end Coordinates

private theorem face_perm_eq_self (τ : Bool) (e : Equiv.Perm (Fin (faceCount τ)))
    (hzero : e (faceZero τ) = faceZero τ) : ∀ j, e j = j := by
  cases τ with
  | true =>
      intro j
      change (_ : Fin 1) = _
      exact Subsingleton.elim _ _
  | false =>
      let f : Equiv.Perm (Fin 2) := e
      change f 0 = 0 at hzero
      change ∀ j : Fin 2, f j = j
      intro j
      fin_cases j
      · exact hzero
      · have hn : f 1 ≠ 0 := by
          intro h
          have hi := f.injective (h.trans hzero.symm)
          exact (by decide : (1 : Fin 2) ≠ 0) hi
        apply Fin.ext
        change (f (1 : Fin 2)).val = 1
        have hb := (f 1).isLt
        have hv : (f 1).val ≠ 0 := fun h => hn (Fin.ext h)
        omega

private theorem chart_cast_matching {α : Type*} {s K : ℕ}
    {m n : Fin s → ℕ} {P : SignedPairing α} {p : Equiv.Perm α} {color : α → Fin K}
    {A : TraceWordChart P p K color m} {B : TraceWordChart P p K color n}
    (h : (⟨m, A⟩ : Σ q, TraceWordChart P p K color q) = ⟨n, B⟩) (hp : m = n) :
    (hp ▸ A.matching) = B.matching := by
  cases h
  rfl

private theorem chart_cast_flag {α : Type*} {s K : ℕ}
    {m n : Fin s → ℕ} {P : SignedPairing α} {p : Equiv.Perm α} {color : α → Fin K}
    {A : TraceWordChart P p K color m} {B : TraceWordChart P p K color n}
    (h : (⟨m, A⟩ : Σ q, TraceWordChart P p K color q) = ⟨n, B⟩)
    (hp : m = n) (x : α × Bool) :
    (hp ▸ (A.literalFlagIso.equiv x)) = B.literalFlagIso.equiv x := by
  cases h
  rfl

section FixedFaces

variable {τ : Bool} {n : Fin (faceCount τ) → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}
    {D : TraceCorePruning K n M} {root : D.core.orientation.StartFlag}
    {W : HeightWord K D.cycleVertexCount}

namespace Coordinates

variable (C : Coordinates D root W τ)

theorem labels_eq_self (hn : ∀ j, 0 < n j)
    (hroot : D.transport.traceFaceLabel (Quotient.mk D.core.map.faceSetoid root.val) = faceZero τ)
    (j : Fin (faceCount τ)) : C.labels hn j = j :=
  face_perm_eq_self τ (C.labels hn) ((C.labels_root hn).trans hroot) j

/-- Full labelled occurrence fibres determine the original powers. -/
theorem packet_powers (hn : ∀ j, 0 < n j)
    (hroot : D.transport.traceFaceLabel (Quotient.mk D.core.map.faceSetoid root.val) = faceZero τ) :
    (C.packet hn).powers = n := by
  apply (C.packet hn).data.powers_eq_of_chart C.chart
  intro x
  exact (C.slots_label hn x).trans (C.labels_eq_self hn hroot _)

theorem packet_chart_heq (hn : ∀ j, 0 < n j)
    (hroot : D.transport.traceFaceLabel (Quotient.mk D.core.map.faceSetoid root.val) = faceZero τ) :
    HEq (C.packet hn).chart C.chart := by
  apply (C.packet hn).data.traceWordChart_heq_of_chart
    (W.expanded_letter τ C.sizes C.contours) C.chart
  · intro x
    exact (C.slots_label hn x).trans (C.labels_eq_self hn hroot _)
  · exact C.packet_mark_position hn

theorem packet_sigmaChart (hn : ∀ j, 0 < n j)
    (hroot : D.transport.traceFaceLabel (Quotient.mk D.core.map.faceSetoid root.val) = faceZero τ) :
    (⟨(C.packet hn).powers, (C.packet hn).chart⟩ :
      Σ q, TraceWordChart
        (boundaryExpandPartialPairing (W.corePairing τ) (W.length τ C.sizes) (W.phase τ)
          (W.contours τ C.sizes C.contours))
        (boundaryExpandNext (W.length τ C.sizes) (W.orientation τ).boundaryStep)
        K (boundaryExpandColor (W.length τ C.sizes) (W.phase τ) (W.coreColor τ)) q) =
      ⟨n, C.chart⟩ :=
  Sigma.ext (C.packet_powers hn hroot) (C.packet_chart_heq hn hroot)

/-- The rooted carrier retains this exact cut, word, contours, and marks. -/
def rooted (hn : ∀ j, 0 < n j)
    (hroot : D.transport.traceFaceLabel (Quotient.mk D.core.map.faceSetoid root.val) = faceZero τ)
    (hlower : CycleColorBlocks.IsLower W.colors 0) : RootedPacketAt K τ n :=
  ⟨D.cycleVertexCount, W, C.packet hn, hlower, C.packet_powers hn hroot⟩

theorem rooted_matching (hn : ∀ j, 0 < n j)
    (hroot : D.transport.traceFaceLabel (Quotient.mk D.core.map.faceSetoid root.val) = faceZero τ)
    (hlower : CycleColorBlocks.IsLower W.colors 0) : (C.rooted hn hroot hlower).matching = M := by
  change ((C.packet_powers hn hroot) ▸ (C.packet hn).chart.matching) = M
  exact (chart_cast_matching (C.packet_sigmaChart hn hroot)
    (C.packet_powers hn hroot)).trans C.chart_matching

theorem slots_last (a : (W.orientation τ).StartFlag) :
    C.slots ⟨a, Fin.last (W.length τ C.sizes a)⟩ = (D.transport.inclusion (C.coreStart a).val).1 := by
  change (D.transport.expansionStartEquiv D.history.contractsDeletedSides
    (C.oldSlots _)).val.1 = _
  rw [C.oldSlots_last, D.transport.expansionStartEquiv_last]
  rfl

/-- The decoded canonical root is the same original retained flag. -/
theorem rooted_original_root (hn : ∀ j, 0 < n j)
    (hroot : D.transport.traceFaceLabel (Quotient.mk D.core.map.faceSetoid root.val) = faceZero τ)
    (hlower : CycleColorBlocks.IsLower W.colors 0) :
    (C.rooted hn hroot hlower).originalFlag (CycleClosure.cycleRoot W.length_pos) =
      D.transport.inclusion root.val := by
  let a : (W.orientation τ).StartFlag := W.startEquiv τ (⟨0, W.length_pos⟩, false)
  have hrep : (corePresentation W τ).equiv (CycleClosure.cycleRoot W.length_pos) =
      (a, false) := by
    have hs := (W.orientation τ).literalStartPairingFlagIso_symm_start (W.rawColoring τ) a
    change (corePresentation W τ).equiv.symm (a, false) = CycleClosure.cycleRoot W.length_pos at hs
    rw [← hs, Equiv.apply_symm_apply]
  have hret : (C.packet hn).retainedFlag (CycleClosure.cycleRoot W.length_pos) =
      (⟨a, Fin.last (W.length τ C.sizes a)⟩, false) := by
    unfold Packet.retainedFlag
    rw [hrep]
    rfl
  change ((C.packet_powers hn hroot) ▸
    ((C.packet hn).chart.literalFlagIso.equiv
      ((C.packet hn).retainedFlag (CycleClosure.cycleRoot W.length_pos)))) = _
  rw [chart_cast_flag (C.packet_sigmaChart hn hroot), hret, TraceWordChart.literalFlagIso_apply]
  change (C.slots ⟨a, Fin.last (W.length τ C.sizes a)⟩, false) = _
  rw [C.slots_last]
  have hstart : C.coreStart a = root := C.coreStart_root
  rw [hstart]
  apply Prod.ext
  · rfl
  · have ho := D.transport.orientation root.val
    change D.core.orientation.endpoint root.val = (D.transport.inclusion root.val).2 at ho
    exact (ho.symm.trans root.property).symm

end Coordinates
end FixedFaces

section OriginalSectors

variable {K : ℕ} [NeZero K]

def onePruning {n : Fin 1 → ℕ} (A : TraceZeroCore.Matching K n) (hn : ∀ j, 0 < n j) :=
  TraceZeroCore.extract A (by decide) (NeZero.pos K) hn

def oneRoot {n : Fin 1 → ℕ} (A : TraceZeroCore.Matching K n) (hn : ∀ j, 0 < n j)
    (c : TraceZeroCore.Cuts A (by decide) (NeZero.pos K) hn 0) :=
  (onePruning A hn).cycleLowerCutStart (NeZero.pos K) hn 0 c

def oneCoordinates {n : Fin 1 → ℕ} (A : TraceZeroCore.Matching K n) (hn : ∀ j, 0 < n j)
    (c : TraceZeroCore.Cuts A (by decide) (NeZero.pos K) hn 0) :=
  (onePruning A hn).cycleExtractionCoordinates A.2 (oneRoot A hn c)
    ((onePruning A hn).cycleRole_one_trace A.2 (NeZero.pos K) hn (oneRoot A hn c)) true
    ((onePruning A hn).cycleHolonomy_one_trace A.2 (NeZero.pos K) hn (oneRoot A hn c))

theorem oneRoot_label {n : Fin 1 → ℕ} (A : TraceZeroCore.Matching K n) (hn : ∀ j, 0 < n j)
    (c : TraceZeroCore.Cuts A (by decide) (NeZero.pos K) hn 0) :
    (onePruning A hn).transport.traceFaceLabel
      (Quotient.mk (onePruning A hn).core.map.faceSetoid (oneRoot A hn c).val) = faceZero true :=
  (onePruning A hn).cycleLowerCutStart_label (NeZero.pos K) hn 0 c

theorem oneWord_lower {n : Fin 1 → ℕ} (A : TraceZeroCore.Matching K n) (hn : ∀ j, 0 < n j)
    (c : TraceZeroCore.Cuts A (by decide) (NeZero.pos K) hn 0) :
    CycleColorBlocks.IsLower
      ((onePruning A hn).cycleHeightWord A.2 (oneRoot A hn c)).colors 0 :=
  (onePruning A hn).core.map.degreeTwoCycleColors_isLower_zero
    ((onePruning A hn).cycle_degree_two A.2) (onePruning A hn).connected
    (oneRoot A hn c).val (onePruning A hn).cycleLevel
    ((onePruning A hn).cycleLowerCutStart_lower (NeZero.pos K) hn 0 c)

def onePacketAt {n : Fin 1 → ℕ} (A : TraceZeroCore.Matching K n) (hn : ∀ j, 0 < n j)
    (c : TraceZeroCore.Cuts A (by decide) (NeZero.pos K) hn 0) : RootedPacketAt K true n :=
  (oneCoordinates A hn c).rooted hn (oneRoot_label A hn c) (oneWord_lower A hn c)

theorem onePacketAt_lower_count {n : Fin 1 → ℕ} (A : TraceZeroCore.Matching K n)
    (hn : ∀ j, 0 < n j) (c : TraceZeroCore.Cuts A (by decide) (NeZero.pos K) hn 0) :
    Nat.card (CycleColorBlocks.lowerSet (onePacketAt A hn c).word.colors) =
      (onePruning A hn).cycleLowerCount :=
  (onePruning A hn).cycleHeightWord_lower_count A.2 (oneRoot A hn c)

theorem onePacketAt_matching {n : Fin 1 → ℕ} (A : TraceZeroCore.Matching K n)
    (hn : ∀ j, 0 < n j) (c : TraceZeroCore.Cuts A (by decide) (NeZero.pos K) hn 0) :
    (onePacketAt A hn c).matching = A.1.1.1 :=
  Coordinates.rooted_matching (τ := true) (n := n)
    (D := onePruning A hn) (root := oneRoot A hn c)
    (W := (onePruning A hn).cycleHeightWord A.2 (oneRoot A hn c))
    (oneCoordinates A hn c) hn (oneRoot_label A hn c) (oneWord_lower A hn c)

theorem onePacketAt_original_root {n : Fin 1 → ℕ} (A : TraceZeroCore.Matching K n)
    (hn : ∀ j, 0 < n j) (c : TraceZeroCore.Cuts A (by decide) (NeZero.pos K) hn 0) :
    (onePacketAt A hn c).originalFlag
        (CycleClosure.cycleRoot (onePacketAt A hn c).word.length_pos) =
      (onePruning A hn).transport.inclusion (oneRoot A hn c).val :=
  Coordinates.rooted_original_root (τ := true) (n := n)
    (D := onePruning A hn) (root := oneRoot A hn c)
    (W := (onePruning A hn).cycleHeightWord A.2 (oneRoot A hn c))
    (oneCoordinates A hn c) hn (oneRoot_label A hn c) (oneWord_lower A hn c)

def twoPruning {n : Fin 2 → ℕ} (A : TraceTwoFaceFalseMatching K n) (hn : ∀ j, 0 < n j) :=
  TraceZeroCore.extract A.val (by decide) (NeZero.pos K) hn

def twoRoot {n : Fin 2 → ℕ} (A : TraceTwoFaceFalseMatching K n) (hn : ∀ j, 0 < n j)
    (c : TraceZeroCore.Cuts A.val (by decide) (NeZero.pos K) hn 0) :=
  (twoPruning A hn).cycleLowerCutStart (NeZero.pos K) hn 0 c

def twoCoordinates {n : Fin 2 → ℕ} (A : TraceTwoFaceFalseMatching K n) (hn : ∀ j, 0 < n j)
    (c : TraceZeroCore.Cuts A.val (by decide) (NeZero.pos K) hn 0) :=
  (twoPruning A hn).cycleExtractionCoordinates A.val.2 (twoRoot A hn c)
    (TraceCorePruning.cycleRole_two_trace_false A (twoPruning A hn) (twoRoot A hn c)) false
    ((twoPruning A hn).cycleHolonomy_two_trace A.val.2 (NeZero.pos K) hn (twoRoot A hn c))

theorem twoRoot_label {n : Fin 2 → ℕ} (A : TraceTwoFaceFalseMatching K n) (hn : ∀ j, 0 < n j)
    (c : TraceZeroCore.Cuts A.val (by decide) (NeZero.pos K) hn 0) :
    (twoPruning A hn).transport.traceFaceLabel
      (Quotient.mk (twoPruning A hn).core.map.faceSetoid (twoRoot A hn c).val) = faceZero false :=
  (twoPruning A hn).cycleLowerCutStart_label (NeZero.pos K) hn 0 c

theorem twoWord_lower {n : Fin 2 → ℕ} (A : TraceTwoFaceFalseMatching K n) (hn : ∀ j, 0 < n j)
    (c : TraceZeroCore.Cuts A.val (by decide) (NeZero.pos K) hn 0) :
    CycleColorBlocks.IsLower
      ((twoPruning A hn).cycleHeightWord A.val.2 (twoRoot A hn c)).colors 0 :=
  (twoPruning A hn).core.map.degreeTwoCycleColors_isLower_zero
    ((twoPruning A hn).cycle_degree_two A.val.2) (twoPruning A hn).connected
    (twoRoot A hn c).val (twoPruning A hn).cycleLevel
    ((twoPruning A hn).cycleLowerCutStart_lower (NeZero.pos K) hn 0 c)

def twoPacketAt {n : Fin 2 → ℕ} (A : TraceTwoFaceFalseMatching K n) (hn : ∀ j, 0 < n j)
    (c : TraceZeroCore.Cuts A.val (by decide) (NeZero.pos K) hn 0) : RootedPacketAt K false n :=
  (twoCoordinates A hn c).rooted hn (twoRoot_label A hn c) (twoWord_lower A hn c)

theorem twoPacketAt_lower_count {n : Fin 2 → ℕ} (A : TraceTwoFaceFalseMatching K n)
    (hn : ∀ j, 0 < n j) (c : TraceZeroCore.Cuts A.val (by decide) (NeZero.pos K) hn 0) :
    Nat.card (CycleColorBlocks.lowerSet (twoPacketAt A hn c).word.colors) =
      (twoPruning A hn).cycleLowerCount :=
  (twoPruning A hn).cycleHeightWord_lower_count A.val.2 (twoRoot A hn c)

theorem twoPacketAt_matching {n : Fin 2 → ℕ} (A : TraceTwoFaceFalseMatching K n)
    (hn : ∀ j, 0 < n j) (c : TraceZeroCore.Cuts A.val (by decide) (NeZero.pos K) hn 0) :
    (twoPacketAt A hn c).matching = A.1.1.1.1 :=
  Coordinates.rooted_matching (τ := false) (n := n)
    (D := twoPruning A hn) (root := twoRoot A hn c)
    (W := (twoPruning A hn).cycleHeightWord A.val.2 (twoRoot A hn c))
    (twoCoordinates A hn c) hn (twoRoot_label A hn c) (twoWord_lower A hn c)

theorem twoPacketAt_original_root {n : Fin 2 → ℕ} (A : TraceTwoFaceFalseMatching K n)
    (hn : ∀ j, 0 < n j) (c : TraceZeroCore.Cuts A.val (by decide) (NeZero.pos K) hn 0) :
    (twoPacketAt A hn c).originalFlag
        (CycleClosure.cycleRoot (twoPacketAt A hn c).word.length_pos) =
      (twoPruning A hn).transport.inclusion (twoRoot A hn c).val :=
  Coordinates.rooted_original_root (τ := false) (n := n)
    (D := twoPruning A hn) (root := twoRoot A hn c)
    (W := (twoPruning A hn).cycleHeightWord A.val.2 (twoRoot A hn c))
    (twoCoordinates A hn c) hn (twoRoot_label A hn c) (twoWord_lower A hn c)

end OriginalSectors
end
end GinibreProducts.Ribbon.TraceCycleForward
