import GinibreProducts.Ribbon.BoundaryTraceDecoder
import GinibreProducts.Ribbon.BoundaryExpansionPruning
import GinibreProducts.Ribbon.PartialSignedContours
import GinibreProducts.Ribbon.FlagLeafConsequences

/-!
# Decoding actual marked-side contours to Wick matchings

Local contour matchings, their terminal letters and seams construct the
whole literal trace chart.  A strict actual leaf history then proves the
decoded matching connected and preserves its exact graph defect.  Neither
expanded connectivity nor a completed trace-word chart is an input.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SignedPairing
noncomputable section

open GinibreProducts.Series.TreeContour
open GinibreProducts.TraceExpansion

section Marks

variable {α β : Type*} {K : ℕ} [NeZero K]
variable (ℓ : α → ℕ) (phase : α → ZMod (2 * K)) (owner : α → β)

abbrev OwnedBoundaryMark (b : β) :=
  {x : BoundarySlots ℓ // owner x.1 = b ∧
    boundaryExpandPhase ℓ phase x = (K : ZMod (2 * K))}

def ownedBoundaryMarkPositionEquiv (b : β) :
    OwnedBoundaryMark ℓ phase owner b ≃
      (Σ a : {a : α // owner a = b},
        {i : Fin (ℓ a.val + 1) //
          phase a.val + (i.val : ZMod (2 * K)) = (K : ZMod (2 * K))}) where
  toFun x := ⟨⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩⟩
  invFun x := ⟨⟨x.1.val, x.2.val⟩, x.1.property, x.2.property⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv x := by
    rcases x with ⟨⟨a, ha⟩, ⟨i, hi⟩⟩
    rfl

abbrev OwnedBoundaryMarkChoices {s : ℕ} (marked : Fin s → β) :=
  ∀ j, OwnedBoundaryMark ℓ phase owner (marked j)

omit [NeZero K] in
theorem ownedBoundaryMark_label {s : ℕ} (label : α → Fin s) (ownerFace : β → Fin s)
    (howner : ∀ a, ownerFace (owner a) = label a) (marked : Fin s → β)
    (hmarked : ∀ j, ownerFace (marked j) = j)
    (marks : OwnedBoundaryMarkChoices ℓ phase owner marked) (j : Fin s) :
    label (marks j).val.1 = j :=
  (howner (marks j).val.1).symm.trans
    ((congrArg ownerFace (marks j).property.1).trans (hmarked j))

omit [NeZero K] in
/-- Marks on distinct labelled faces remain distinct original positions. -/
theorem ownedBoundaryMarkChoices_injective {s : ℕ} (label : α → Fin s)
    (ownerFace : β → Fin s) (howner : ∀ a, ownerFace (owner a) = label a)
    (marked : Fin s → β) (hmarked : ∀ j, ownerFace (marked j) = j)
    (marks : OwnedBoundaryMarkChoices ℓ phase owner marked) :
    Function.Injective (fun j => (marks j).val) := by
  intro i j h
  exact (ownedBoundaryMark_label ℓ phase owner label ownerFace howner
    marked hmarked marks i).symm.trans
      ((congrArg (fun x : BoundarySlots ℓ => label x.1) h).trans
        (ownedBoundaryMark_label ℓ phase owner label ownerFace howner marked hmarked marks j))

end Marks

variable {α : Type} [Fintype α] {β : Type*} {K s : ℕ} [NeZero K]

structure OwnedBoundaryDecoder (P : SignedPairing α) (next : Equiv.Perm α)
    (ℓ : α → ℕ) (phase : α → ZMod (2 * K)) (coreColor : α → Fin K)
    (owner : α → β) (marked : Fin s → β) where
  label : α → Fin s
  label_next : ∀ a, label (next a) = label a
  label_cycle : ∀ a b, label a = label b → next.SameCycle a b
  ownerFace : β → Fin s
  owner_face : ∀ a, ownerFace (owner a) = label a
  marked_face : ∀ j, ownerFace (marked j) = j
  seam : ∀ a, phase (next a) = phase a + (ℓ a : ZMod (2 * K)) + 1
  terminal : ∀ a, ginibreLetter K (phase a + (ℓ a : ZMod (2 * K))) =
    (coreColor a, P.transpose a)
  core_compatible : ∀ a, coreColor (P.partner a) = coreColor a
  core_connected : (P.flagMap next).toMultigraph.Connected

namespace OwnedBoundaryDecoder

variable {P : SignedPairing α} {next : Equiv.Perm α} {ℓ : α → ℕ}
    {phase : α → ZMod (2 * K)} {coreColor : α → Fin K}
    {owner : α → β} {marked : Fin s → β}
    (D : OwnedBoundaryDecoder P next ℓ phase coreColor owner marked)

def data (marks : OwnedBoundaryMarkChoices ℓ phase owner marked) :
    BoundaryTraceDecoder.Data (boundaryExpandNext ℓ next) K s :=
  boundaryExpandTraceDecoderData ℓ next D.label D.label_next D.label_cycle phase D.seam
    (fun j => (marks j).val)
    (ownedBoundaryMark_label ℓ phase owner D.label D.ownerFace D.owner_face
      marked D.marked_face marks) (fun j => (marks j).property.2)

def chart (T : ∀ a, PartialGinibreContour K (phase a) (ℓ a))
    (marks : OwnedBoundaryMarkChoices ℓ phase owner marked) :
    TraceWordChart (boundaryExpandPartialPairing P ℓ phase T)
      (boundaryExpandNext ℓ next) K (boundaryExpandColor ℓ phase coreColor)
      (D.data marks).powers :=
  (D.data marks).traceWordChart (boundaryExpandPartialPairing P ℓ phase T)
    (boundaryExpandColor ℓ phase coreColor)
    (boundaryExpand_letter P ℓ phase coreColor T D.terminal)

def matching (T : ∀ a, PartialGinibreContour K (phase a) (ℓ a))
    (marks : OwnedBoundaryMarkChoices ℓ phase owner marked) :
    Probability.PerfectMatching (MixedTraceSlots K (D.data marks).powers) :=
  (D.chart T marks).matching

theorem matching_compatible (T : ∀ a, PartialGinibreContour K (phase a) (ℓ a))
    (marks : OwnedBoundaryMarkChoices ℓ phase owner marked) :
    WickQuotient.traceColorCompatible K (D.data marks).powers (D.matching T marks) :=
  (D.chart T marks).matching_colorCompatible
    (boundaryExpand_color_partner P ℓ phase coreColor T D.core_compatible)

private theorem leaf_history_connected_defect
    {F H : FiniteOrientedRibbon} {t : RibbonPruningTransport F H}
    (history : t.IsLeafPruning) :
    H.graph.Connected → F.graph.Connected ∧ H.graph.defect = F.graph.defect := by
  induction history with
  | refl F => exact fun hconn => ⟨hconn, rfl⟩
  | leaf F L tail _ ih =>
      intro hconn
      obtain ⟨hnext, hdef⟩ := ih hconn
      have hstart := L.graph_connected_of_map_graph_connected hnext
      exact ⟨hstart, hdef.trans (L.map_defect hstart)⟩

include D in
/-- One constructed strict leaf history proves both properties together. -/
theorem expanded_connected_defect (T : ∀ a, PartialGinibreContour K (phase a) (ℓ a)) :
    ((boundaryExpandPartialPairing P ℓ phase T).flagMap
      (boundaryExpandNext ℓ next)).toMultigraph.Connected ∧
    ((boundaryExpandPartialPairing P ℓ phase T).flagMap
      (boundaryExpandNext ℓ next)).toMultigraph.defect =
        (P.flagMap next).toMultigraph.defect := by
  obtain ⟨C, t, ht, e, _, _⟩ := boundaryExpand_exists_leafPruning P next ℓ
    (fun a => partialContourPairing (T a))
    (fun a => (T a).val.noncrossing)
    (fun a => partialContourPairing_opposite (T a))
  have hterminal : C.graph.Connected :=
    e.incidenceEquiv.symm.connected_map D.core_connected
  obtain ⟨hconnected, hdefect⟩ := leaf_history_connected_defect ht hterminal
  exact ⟨hconnected, hdefect.symm.trans e.incidenceEquiv.defect_eq⟩

theorem matching_connected (T : ∀ a, PartialGinibreContour K (phase a) (ℓ a))
    (marks : OwnedBoundaryMarkChoices ℓ phase owner marked) :
    (traceGraph K (D.data marks).powers (D.matching T marks)).Connected :=
  (D.chart T marks).graph_connected (D.expanded_connected_defect T).1

theorem matching_defect (T : ∀ a, PartialGinibreContour K (phase a) (ℓ a))
    (marks : OwnedBoundaryMarkChoices ℓ phase owner marked) :
    (traceGraph K (D.data marks).powers (D.matching T marks)).defect =
      (P.flagMap next).toMultigraph.defect :=
  (D.chart T marks).graph_defect.trans (D.expanded_connected_defect T).2

theorem chart_mark (T : ∀ a, PartialGinibreContour K (phase a) (ℓ a))
    (marks : OwnedBoundaryMarkChoices ℓ phase owner marked) (j : Fin s) :
    (D.chart T marks).slots (marks j).val = (D.data marks).markSlot j :=
  (D.data marks).slots_mark (boundaryExpandPartialPairing P ℓ phase T)
    (boundaryExpandColor ℓ phase coreColor)
    (boundaryExpand_letter P ℓ phase coreColor T D.terminal) j

theorem chart_start (T : ∀ a, PartialGinibreContour K (phase a) (ℓ a))
    (marks : OwnedBoundaryMarkChoices ℓ phase owner marked) (j : Fin s) :
    (D.chart T marks).slots
      (((boundaryExpandNext ℓ next).symm^[K]) (marks j).val) =
        (D.data marks).zeroSlot j :=
  (D.data marks).slots_start (boundaryExpandPartialPairing P ℓ phase T)
    (boundaryExpandColor ℓ phase coreColor)
    (boundaryExpand_letter P ℓ phase coreColor T D.terminal) j

end OwnedBoundaryDecoder
end
end GinibreProducts.Ribbon.SignedPairing
