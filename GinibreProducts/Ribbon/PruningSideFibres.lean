import GinibreProducts.Ribbon.PruningCorners
import GinibreProducts.Ribbon.PruningCornerComponents
import GinibreProducts.Ribbon.OrientedPresentation

/-!
# The actual pairing in a pruned corner fibre

Every deleted strip has its two literal side occurrences in the same
transported corner fibre.  Restricting the old strip involution therefore
constructs the pairing of that fibre.  No plane-tree or contour hypothesis
is imposed here; noncrossing and the ordered interval description are
subsequent consequences of the actual geometry.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.RibbonPruningTransport
noncomputable section

variable {F H : FiniteOrientedRibbon} (t : RibbonPruningTransport F H)

theorem not_inclusion_r0 {f : F.Flag} (hf : ¬ ∃ g, t.inclusion g = f) :
    ¬ ∃ g, t.inclusion g = F.map.r0 f := by
  rintro ⟨g, hg⟩
  apply hf
  refine ⟨H.map.r0 g, ?_⟩
  rw [t.along, hg, F.map.involutive0]

theorem not_inclusion_r2 {f : F.Flag} (hf : ¬ ∃ g, t.inclusion g = f) :
    ¬ ∃ g, t.inclusion g = F.map.r2 f := by
  rintro ⟨g, hg⟩
  apply hf
  refine ⟨H.map.r2 g, ?_⟩
  rw [t.strip, hg, F.map.involutive2]

/-- Assign an original side by its preceding actual corner occurrence. -/
def sideOwner (s : F.map.Side) : H.map.Side :=
  t.assignedSide (F.orientation.cornerFollowingSideEquiv.symm s)

/-- A deleted side has no surviving original endpoint representative. -/
def DeletedSide (s : F.map.Side) : Prop :=
  ¬ ∃ g, t.inclusion g = (F.orientation.sideStartEquiv s).val

theorem deletedSide_mk_iff (f : F.Flag) :
    t.DeletedSide (Quotient.mk F.map.sideSetoid f) ↔
      ¬ ∃ g, t.inclusion g = f := by
  change (¬ ∃ g, t.inclusion g =
    InvolutionPairColoring.start F.map.r0 F.orientation.endpoint f) ↔ _
  cases hf : F.orientation.endpoint f with
  | false =>
      rw [InvolutionPairColoring.start_of_false F.map.r0 F.orientation.endpoint hf]
  | true =>
      rw [InvolutionPairColoring.start_of_true F.map.r0 F.orientation.endpoint hf]
      constructor
      · intro h h'
        apply h
        obtain ⟨g, hg⟩ := h'
        exact ⟨H.map.r0 g, (t.along g).trans (congrArg F.map.r0 hg)⟩
      · exact t.not_inclusion_r0

theorem deletedSide_partner (s : F.map.Side) (hs : t.DeletedSide s) :
    t.DeletedSide (F.map.stripSidePartner s) := by
  induction s using Quotient.inductionOn with
  | h f =>
      exact (t.deletedSide_mk_iff (F.map.r2 f)).mpr
        (t.not_inclusion_r2 ((t.deletedSide_mk_iff f).mp hs))

theorem corners_sideStart_of_deleted (hSides : t.ContractsDeletedSides)
    (f : F.Flag) (hf : ¬ ∃ g, t.inclusion g = f) :
    t.corners (Quotient.mk F.map.cornerSetoid
      (InvolutionPairColoring.start F.map.r0 F.orientation.endpoint f)) =
      t.corners (Quotient.mk F.map.cornerSetoid f) := by
  cases hb : F.orientation.endpoint f with
  | false =>
      rw [InvolutionPairColoring.start_of_false F.map.r0 F.orientation.endpoint hb]
  | true =>
      rw [InvolutionPairColoring.start_of_true F.map.r0 F.orientation.endpoint hb]
      exact (hSides f hf).symm

theorem sideOwner_mk_of_deleted (hSides : t.ContractsDeletedSides)
    (f : F.Flag) (hf : ¬ ∃ g, t.inclusion g = f) :
    t.sideOwner (Quotient.mk F.map.sideSetoid f) =
      t.assignedSide (Quotient.mk F.map.cornerSetoid f) := by
  change H.orientation.cornerFollowingSideEquiv
    (t.corners (Quotient.mk F.map.cornerSetoid
      (InvolutionPairColoring.start F.map.r0 F.orientation.endpoint f))) = _
  rw [t.corners_sideStart_of_deleted hSides f hf]
  rfl

/-- Both actual occurrences of a deleted strip belong to the same corner
fibre.  In particular a strip cannot join two different such fibres. -/
theorem sideOwner_partner_of_deleted (hEdges : t.ContractsDeletedEdges)
    (hSides : t.ContractsDeletedSides) (s : F.map.Side) (hs : t.DeletedSide s) :
    t.sideOwner (F.map.stripSidePartner s) = t.sideOwner s := by
  induction s using Quotient.inductionOn with
  | h f =>
      have hf := (t.deletedSide_mk_iff f).mp hs
      change t.sideOwner (Quotient.mk F.map.sideSetoid (F.map.r2 f)) =
        t.sideOwner (Quotient.mk F.map.sideSetoid f)
      rw [t.sideOwner_mk_of_deleted hSides _ (t.not_inclusion_r2 hf),
        t.sideOwner_mk_of_deleted hSides _ hf]
      exact congrArg H.orientation.cornerFollowingSideEquiv (hEdges f hf).symm

/-- Literal deleted side occurrences assigned to one surviving side. -/
abbrev DeletedSidesAt (s : H.map.Side) :=
  {a : F.map.Side // t.DeletedSide a ∧ t.sideOwner a = s}

/-- The restricted pairing is the original strip pairing, rather than a
pairing supplied as decoration data. -/
def fibrePairing (hEdges : t.ContractsDeletedEdges)
    (hSides : t.ContractsDeletedSides) (R : RawEndpointColoring F.map)
    (s : H.map.Side) : SignedPairing (t.DeletedSidesAt s) := by
  let flip : t.DeletedSidesAt s → t.DeletedSidesAt s := fun a =>
    ⟨F.map.stripSidePartner a.val, t.deletedSide_partner a.val a.property.1,
      (t.sideOwner_partner_of_deleted hEdges hSides a.val a.property.1).trans a.property.2⟩
  have hflip : Function.Involutive flip := fun a =>
    Subtype.ext (F.map.stripSidePartner.left_inv a.val)
  exact {
    partner := { toFun := flip, invFun := flip, left_inv := hflip, right_inv := hflip }
    involutive := hflip
    free := fun a h => F.map.stripSidePartner_free a.val (congrArg Subtype.val h)
    transpose := fun a => (F.orientation.signedPairing R).transpose a.val }

@[simp] theorem fibrePairing_partner_val (hEdges : t.ContractsDeletedEdges)
    (hSides : t.ContractsDeletedSides) (R : RawEndpointColoring F.map)
    (s : H.map.Side) (a : t.DeletedSidesAt s) :
    ((t.fibrePairing hEdges hSides R s).partner a).val =
      F.map.stripSidePartner a.val := rfl

end
end GinibreProducts.Ribbon.RibbonPruningTransport
