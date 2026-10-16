import GinibreProducts.Ribbon.CycleColoredContours
import GinibreProducts.Ribbon.OwnedBoundaryDecoding
import GinibreProducts.Ribbon.FaceCircuits
import GinibreProducts.Ribbon.SuppressionIntervalChart
import GinibreProducts.Ribbon.LiteralTraceWordChart

/-!
# Decoding an actual decorated cycle to its original trace matching

The packet contains an arbitrary bounded cyclic unit word, independent
actual contours at its two side occurrences, and a chosen actual top
occurrence on each labelled face.  The cycle closure constructs the face
labels.  Its boundary phases then recover the positive trace powers and
the complete original matching, together with an actual strict leaf
history ending at the same endpoint-preserving cycle core.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.CycleTraceDecoding

noncomputable section

open CycleColoredContours SignedPairing
open GinibreProducts.TraceExpansion GinibreProducts.Series.TreeContour

variable {K N : ℕ} [NeZero K]

def faceCount (τ : Bool) : ℕ := if τ then 1 else 2

private def punitFinOne : PUnit.{1} ≃ Fin 1 where
  toFun _ := 0
  invFun _ := PUnit.unit
  left_inv _ := rfl
  right_inv i := Fin.ext (by have hi := i.isLt; omega)

/-- The one- and two-face labels are constructed from the actual face
quotient of the standalone cycle. -/
def faceEquivFin (W : HeightWord K N) (τ : Bool) :
    (CycleClosure.cycleMap W.length_pos τ).Face ≃ Fin (faceCount τ) := by
  cases τ with
  | false => exact (CycleClosure.cycleFaceEquivBool W.length_pos).trans finTwoEquiv.symm
  | true => exact (CycleClosure.cycleFaceEquivPUnit W.length_pos).trans punitFinOne

def faceLabel (W : HeightWord K N) (τ : Bool) (a : (W.orientation τ).StartFlag) :
    Fin (faceCount τ) :=
  faceEquivFin W τ (Quotient.mk _ a.val)

omit [NeZero K] in
theorem faceLabel_next (W : HeightWord K N) (τ : Bool)
    (a : (W.orientation τ).StartFlag) :
    faceLabel W τ ((W.orientation τ).boundaryStep a) = faceLabel W τ a :=
  congrArg (faceEquivFin W τ)
    (Quotient.sound ((W.orientation τ).boundaryStep_same_face a)).symm

omit [NeZero K] in
theorem faceLabel_cycle (W : HeightWord K N) (τ : Bool)
    (a b : (W.orientation τ).StartFlag) (h : faceLabel W τ a = faceLabel W τ b) :
    (W.orientation τ).boundaryStep.SameCycle a b :=
  ((W.orientation τ).face_iff_boundaryStep_sameCycle a b).mp
    (Quotient.exact ((faceEquivFin W τ).injective h))

def corePresentation (W : HeightWord K N) (τ : Bool) :
    FlagIso (CycleClosure.cycleMap W.length_pos τ)
      ((W.corePairing τ).flagMap (W.orientation τ).boundaryStep) :=
  (W.orientation τ).literalStartPairingFlagIso (W.rawColoring τ)

omit [NeZero K] in
theorem core_connected (W : HeightWord K N) (τ : Bool) :
    ((W.corePairing τ).flagMap (W.orientation τ).boundaryStep).toMultigraph.Connected :=
  (corePresentation W τ).incidenceEquiv.connected_map
    (CycleClosure.cycleMap_connected W.length_pos τ)

omit [NeZero K] in
theorem core_defect (W : HeightWord K N) (τ : Bool) :
    ((W.corePairing τ).flagMap (W.orientation τ).boundaryStep).toMultigraph.defect = 0 :=
  (corePresentation W τ).incidenceEquiv.defect_eq.symm.trans
    (CycleClosure.cycleMap_defect W.length_pos τ)

omit [NeZero K] in
theorem corePresentation_endpoint (W : HeightWord K N) (τ : Bool)
    (f : CycleFlagCoordinates.Flag N) :
    ((corePresentation W τ).equiv f).2 = (W.orientation τ).endpoint f := rfl

/-- The owner of a mark is its whole actual face.  Thus the mark may be
any original top occurrence on that face, including a retained terminal. -/
abbrev Marks (W : HeightWord K N) (τ : Bool)
    (sizes : CycleColoredContours.Coordinate N → ℕ) :=
  OwnedBoundaryMarkChoices (W.length τ sizes) (W.phase τ) (faceLabel W τ)
    (fun j : Fin (faceCount τ) => j)

structure Packet (W : HeightWord K N) (τ : Bool) where
  sizes : CycleColoredContours.Coordinate N → ℕ
  contours : W.IndependentContours sizes
  marks : Marks W τ sizes

abbrev OneFacePacket (W : HeightWord K N) := Packet W true
abbrev TwoFacePacket (W : HeightWord K N) := Packet W false

/-- All geometric and letter premises of the generic decoder are proved
from the actual standalone cycle and its height word. -/
def decoder (W : HeightWord K N) (τ : Bool)
    (sizes : CycleColoredContours.Coordinate N → ℕ) :
    OwnedBoundaryDecoder (W.corePairing τ) (W.orientation τ).boundaryStep
      (W.length τ sizes) (W.phase τ) (W.coreColor τ) (faceLabel W τ)
      (fun j : Fin (faceCount τ) => j) where
  label := faceLabel W τ
  label_next := faceLabel_next W τ
  label_cycle := faceLabel_cycle W τ
  ownerFace := id
  owner_face _ := rfl
  marked_face _ := rfl
  seam := W.phase_seam τ sizes
  terminal := W.terminal_letter τ sizes
  core_compatible := W.coreColor_partner τ
  core_connected := core_connected W τ

namespace Packet

variable {W : HeightWord K N} {τ : Bool} (P : Packet W τ)

def data := (decoder W τ P.sizes).data P.marks

def powers : Fin (faceCount τ) → ℕ := P.data.powers

theorem powers_pos (j : Fin (faceCount τ)) : 0 < P.powers j :=
  P.data.powers_pos j

def chart : TraceWordChart
    (boundaryExpandPartialPairing (W.corePairing τ) (W.length τ P.sizes)
      (W.phase τ) (W.contours τ P.sizes P.contours))
    (boundaryExpandNext (W.length τ P.sizes) (W.orientation τ).boundaryStep)
    K (boundaryExpandColor (W.length τ P.sizes) (W.phase τ) (W.coreColor τ)) P.powers :=
  (decoder W τ P.sizes).chart (W.contours τ P.sizes P.contours) P.marks

def matching : Probability.PerfectMatching (MixedTraceSlots K P.powers) :=
  (decoder W τ P.sizes).matching (W.contours τ P.sizes P.contours) P.marks

theorem matching_compatible : WickQuotient.traceColorCompatible K P.powers P.matching :=
  (decoder W τ P.sizes).matching_compatible (W.contours τ P.sizes P.contours) P.marks

theorem matching_connected : (traceGraph K P.powers P.matching).Connected :=
  (decoder W τ P.sizes).matching_connected (W.contours τ P.sizes P.contours) P.marks

theorem matching_defect : (traceGraph K P.powers P.matching).defect = 0 :=
  ((decoder W τ P.sizes).matching_defect (W.contours τ P.sizes P.contours) P.marks).trans
    (core_defect W τ)

theorem chart_mark (j : Fin (faceCount τ)) :
    P.chart.slots (P.marks j).val = P.data.markSlot j :=
  (decoder W τ P.sizes).chart_mark (W.contours τ P.sizes P.contours) P.marks j

/-- The chosen original occurrence is position `K`, not a different top
occurrence later in the same trace power. -/
theorem chosen_mark_index (j : Fin (faceCount τ)) :
    (P.chart.slots (P.marks j).val).2.val = K := by
  rw [P.chart_mark]
  rfl

theorem chosen_mark_face (j : Fin (faceCount τ)) :
    (P.chart.slots (P.marks j).val).1 = j := by
  rw [P.chart_mark]
  rfl

theorem chart_start (j : Fin (faceCount τ)) :
    P.chart.slots
      (((boundaryExpandNext (W.length τ P.sizes) (W.orientation τ).boundaryStep).symm^[K])
        (P.marks j).val) = P.data.zeroSlot j :=
  (decoder W τ P.sizes).chart_start (W.contours τ P.sizes P.contours) P.marks j

theorem marks_injective : Function.Injective (fun j => (P.marks j).val) :=
  ownedBoundaryMarkChoices_injective (W.length τ P.sizes) (W.phase τ)
    (faceLabel W τ) (faceLabel W τ) id (fun _ => rfl) id (fun _ => rfl) P.marks

/-- The actual original ribbon of the decoded literal trace matching. -/
def ribbon : FiniteOrientedRibbon :=
  FiniteOrientedRibbon.ofMap (traceFlagMap K P.powers P.matching)
    ((traceSignedPairing K P.powers P.matching).faceOrientation (traceNext K P.powers))

def expandedRibbon : FiniteOrientedRibbon :=
  boundaryRibbon (W.length τ P.sizes)
    (boundaryExpandPartialPairing (W.corePairing τ) (W.length τ P.sizes)
      (W.phase τ) (W.contours τ P.sizes P.contours)) (W.orientation τ).boundaryStep

def expansionIso : FlagIso P.expandedRibbon.map P.ribbon.map := P.chart.literalFlagIso

theorem expansionIso_endpoint (f : P.expandedRibbon.Flag) :
    P.ribbon.orientation.endpoint (P.expansionIso.equiv f) =
      P.expandedRibbon.orientation.endpoint f := rfl

/-- A retained cycle flag occurs at the original last position of its
assigned boundary block, with its actual prescribed endpoint role. -/
def retainedFlag (f : CycleFlagCoordinates.Flag N) : P.expandedRibbon.Flag :=
  (⟨((corePresentation W τ).equiv f).1,
    Fin.last (W.length τ P.sizes ((corePresentation W τ).equiv f).1)⟩,
    ((corePresentation W τ).equiv f).2)

/-- A strict actual leaf history, with the same actual cycle isomorphism
governing endpoint roles and every original surviving flag. -/
theorem exists_leafPruning :
    ∃ C : FiniteOrientedRibbon, ∃ t : RibbonPruningTransport P.ribbon C,
      t.IsLeafPruning ∧ ∃ e : FlagIso C.map (CycleClosure.cycleMap W.length_pos τ),
        (∀ f, (W.orientation τ).endpoint (e.equiv f) = C.orientation.endpoint f) ∧
        ∀ f, t.inclusion f = P.expansionIso.equiv (P.retainedFlag (e.equiv f)) := by
  obtain ⟨C, t, ht, e, he, hi⟩ := boundaryExpand_exists_leafPruning
    (W.corePairing τ) (W.orientation τ).boundaryStep (W.length τ P.sizes)
    (fun a => partialContourPairing (W.contours τ P.sizes P.contours a))
    (fun a => (W.contours τ P.sizes P.contours a).val.noncrossing)
    (fun a => partialContourPairing_opposite (W.contours τ P.sizes P.contours a))
  obtain ⟨C', u, hu, d, hd, hinc⟩ := ht.transfer P.ribbon P.expansionIso.symm (by
    intro f
    have h := P.expansionIso_endpoint (P.expansionIso.equiv.symm f)
    rw [P.expansionIso.equiv.apply_symm_apply] at h
    exact h.symm)
  let coreIso := (d.trans e).trans (corePresentation W τ).symm
  refine ⟨C', u, hu, coreIso, ?_, ?_⟩
  · intro f
    have hc := corePresentation_endpoint W τ (coreIso.equiv f)
    change ((corePresentation W τ).equiv
      ((corePresentation W τ).equiv.symm (e.equiv (d.equiv f)))).2 = _ at hc
    rw [(corePresentation W τ).equiv.apply_symm_apply] at hc
    exact hc.symm.trans ((he (d.equiv f)).trans (hd f))
  · intro f
    apply P.expansionIso.equiv.symm.injective
    rw [P.expansionIso.equiv.symm_apply_apply]
    have hlast :
        ((⟨(e.equiv (d.equiv f)).1,
          Fin.last (W.length τ P.sizes (e.equiv (d.equiv f)).1)⟩ :
            BoundarySlots (W.length τ P.sizes)), (e.equiv (d.equiv f)).2) =
          P.retainedFlag (coreIso.equiv f) := by
      unfold retainedFlag
      change _ =
        ((⟨((corePresentation W τ).equiv
          ((corePresentation W τ).equiv.symm (e.equiv (d.equiv f)))).1,
          Fin.last (W.length τ P.sizes ((corePresentation W τ).equiv
            ((corePresentation W τ).equiv.symm (e.equiv (d.equiv f)))).1)⟩ :
              BoundarySlots (W.length τ P.sizes)),
          ((corePresentation W τ).equiv
            ((corePresentation W τ).equiv.symm (e.equiv (d.equiv f)))).2)
      rw [(corePresentation W τ).equiv.apply_symm_apply]
    exact (hinc f).trans ((hi (d.equiv f)).trans hlast)

/-- The standalone reverse construction returns the powers together with
the actual compatible connected zero-defect matching. -/
def decode : Σ n : Fin (faceCount τ) → ℕ,
    {M : Probability.PerfectMatching (MixedTraceSlots K n) //
      (∀ j, 0 < n j) ∧ WickQuotient.traceColorCompatible K n M ∧
        (traceGraph K n M).Connected ∧ (traceGraph K n M).defect = 0} :=
  ⟨P.powers, P.matching, P.powers_pos, P.matching_compatible,
    P.matching_connected, P.matching_defect⟩

end Packet

/-- The fixed-powers carrier retains every actual contour and marked
occurrence; the recovered powers are an output of the decoder. -/
abbrev PacketAt (W : HeightWord K N) (τ : Bool) (n : Fin (faceCount τ) → ℕ) :=
  {P : Packet W τ // P.powers = n}

def oneFaceLabel (W : HeightWord K N) : (W.orientation true).StartFlag → Fin 1 :=
  faceLabel W true

def twoFaceLabel (W : HeightWord K N) : (W.orientation false).StartFlag → Fin 2 :=
  faceLabel W false

def oneFaceDecode (W : HeightWord K N) (P : OneFacePacket W) := P.decode
def twoFaceDecode (W : HeightWord K N) (P : TwoFacePacket W) := P.decode

end

end GinibreProducts.Ribbon.CycleTraceDecoding
