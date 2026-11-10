import GinibreProducts.Ribbon.PruningCorners
import GinibreProducts.Ribbon.PruningCornerComponents
import GinibreProducts.Ribbon.OrientedPresentation
import GinibreProducts.Ribbon.PruningCornerArrival
import GinibreProducts.Ribbon.FirstReturn
import GinibreProducts.Ribbon.SignedRelabel

set_option autoImplicit false

/-!
# The actual pairing in a pruned corner fibre

Every deleted strip has its two literal side occurrences in the same
transported corner fibre.  Restricting the old strip involution therefore
constructs the pairing of that fibre.  No plane-tree or contour hypothesis
is imposed here; noncrossing and the ordered interval description are
subsequent consequences of the actual geometry.
-/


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

/-!
# Literal ordered side intervals in a pruned corner fibre

The old side starts assigned to one reduced corner are exactly one
first-arrival gap.  Removing its final retained side leaves a finite linear
interval of actual deleted side occurrences.  Its pairing is the restricted
original pairing and is relabelled by this exact interval equivalence.
-/


namespace GinibreProducts.Ribbon.RibbonPruningTransport
noncomputable section

variable {F H : FiniteOrientedRibbon} (t : RibbonPruningTransport F H)

def retainedStart (h : H.orientation.StartFlag) : Set.range t.startFlagEmbedding :=
  ⟨t.startFlagEmbedding h, ⟨h, rfl⟩⟩

def cornerGapLength (h : H.orientation.StartFlag) : ℕ :=
  FirstReturn.returnTime F.orientation.boundaryStep (Set.range t.startFlagEmbedding)
    (FirstReturn.previousRetained F.orientation.boundaryStep
      (Set.range t.startFlagEmbedding) (t.retainedStart h))

theorem arrival_iff_corner_eq (hSides : t.ContractsDeletedSides)
    (f : F.orientation.StartFlag) (h : H.orientation.StartFlag) :
    FirstReturn.Arrival F.orientation.boundaryStep
        (Set.range t.startFlagEmbedding) f (t.startFlagEmbedding h) ↔
      t.corners (Quotient.mk F.map.cornerSetoid f.val) =
        Quotient.mk H.map.cornerSetoid h.val := by
  constructor
  · intro ha
    exact (t.corners_eq_of_arrival hSides ha).trans (t.corner_inclusion h.val)
  · intro hc
    have ha := t.cornerStart_arrival hSides f
    have hh : H.orientation.cornerStartEquiv
        (t.corners (Quotient.mk F.map.cornerSetoid f.val)) = h := by
      rw [hc]
      exact H.orientation.cornerStartEquiv.apply_symm_apply h
    rw [hh] at ha
    exact ha

def arrivalCornerFibreEquiv (hSides : t.ContractsDeletedSides)
    (h : H.orientation.StartFlag) :
    {f : F.orientation.StartFlag //
      FirstReturn.Arrival F.orientation.boundaryStep
        (Set.range t.startFlagEmbedding) f (t.startFlagEmbedding h)} ≃
      {f : F.orientation.StartFlag //
        t.corners (Quotient.mk F.map.cornerSetoid f.val) =
          Quotient.mk H.map.cornerSetoid h.val} :=
  Equiv.subtypeEquivRight fun f => t.arrival_iff_corner_eq hSides f h

/-- The complete old corner fibre, in its actual forward boundary order. -/
def cornerGapEquiv (hSides : t.ContractsDeletedSides) (h : H.orientation.StartFlag) :
    Fin (t.cornerGapLength h) ≃
      {f : F.orientation.StartFlag //
        t.corners (Quotient.mk F.map.cornerSetoid f.val) =
          Quotient.mk H.map.cornerSetoid h.val} :=
  (FirstReturn.boundaryGapEquiv F.orientation.boundaryStep
    (Set.range t.startFlagEmbedding) (t.retainedStart h)).trans
      (t.arrivalCornerFibreEquiv hSides h)

@[simp] theorem cornerGapEquiv_val (hSides : t.ContractsDeletedSides)
    (h : H.orientation.StartFlag) (i : Fin (t.cornerGapLength h)) :
    (t.cornerGapEquiv hSides h i).val =
      (F.orientation.boundaryStep^[i.val + 1])
        (FirstReturn.previousRetained F.orientation.boundaryStep
          (Set.range t.startFlagEmbedding) (t.retainedStart h)).val := rfl

def deletedArrivalCornerFibreEquiv (hSides : t.ContractsDeletedSides)
    (h : H.orientation.StartFlag) :
    {f : F.orientation.StartFlag //
      FirstReturn.Arrival F.orientation.boundaryStep
        (Set.range t.startFlagEmbedding) f (t.startFlagEmbedding h) ∧
      f ∉ Set.range t.startFlagEmbedding} ≃
      {f : F.orientation.StartFlag //
        f ∉ Set.range t.startFlagEmbedding ∧
        t.corners (Quotient.mk F.map.cornerSetoid f.val) =
          Quotient.mk H.map.cornerSetoid h.val} :=
  Equiv.subtypeEquivRight fun f => and_comm.trans
    (and_congr_right fun _ => t.arrival_iff_corner_eq hSides f h)

def deletedStartSideFibreEquiv (s : H.map.Side) :
    {f : F.orientation.StartFlag //
      f ∉ Set.range t.startFlagEmbedding ∧
      t.corners (Quotient.mk F.map.cornerSetoid f.val) =
        Quotient.mk H.map.cornerSetoid (H.orientation.sideStartEquiv s).val} ≃
      t.DeletedSidesAt s := by
  refine F.orientation.sideStartEquiv.symm.subtypeEquiv (fun f => ?_)
  have hdeleted : t.DeletedSide (F.orientation.sideStartEquiv.symm f) ↔
      f ∉ Set.range t.startFlagEmbedding := by
    unfold DeletedSide
    rw [F.orientation.sideStartEquiv.apply_symm_apply]
    exact (not_congr (t.mem_range_startFlagEmbedding_iff f)).symm
  have howner : t.sideOwner (F.orientation.sideStartEquiv.symm f) = s ↔
      t.corners (Quotient.mk F.map.cornerSetoid f.val) =
        Quotient.mk H.map.cornerSetoid (H.orientation.sideStartEquiv s).val := by
    change H.orientation.cornerFollowingSideEquiv
      (t.corners (F.orientation.cornerStartEquiv.symm
        (F.orientation.sideStartEquiv (F.orientation.sideStartEquiv.symm f)))) = s ↔ _
    rw [F.orientation.sideStartEquiv.apply_symm_apply,
      F.orientation.cornerStartEquiv_symm_apply]
    have hs := (H.orientation.cornerFollowingSideEquiv_start
      (H.orientation.sideStartEquiv s)).trans (H.orientation.sideStartEquiv.symm_apply_apply s)
    exact ⟨fun h => H.orientation.cornerFollowingSideEquiv.injective (h.trans hs.symm),
      fun h => (congrArg H.orientation.cornerFollowingSideEquiv h).trans hs⟩
  exact and_congr hdeleted.symm howner.symm

/-- The deleted sides at a corner are a literal finite substring of the
original prescribed boundary, in its original order. -/
def deletedSideIntervalEquiv (hSides : t.ContractsDeletedSides) (s : H.map.Side) :
    Fin (t.cornerGapLength (H.orientation.sideStartEquiv s) - 1) ≃
      t.DeletedSidesAt s :=
  ((FirstReturn.deletedBoundaryGapEquiv F.orientation.boundaryStep
    (Set.range t.startFlagEmbedding) (t.retainedStart (H.orientation.sideStartEquiv s))).trans
      (t.deletedArrivalCornerFibreEquiv hSides (H.orientation.sideStartEquiv s))).trans
        (t.deletedStartSideFibreEquiv s)

/-- Slot `i` is literally the `(i+1)`st old boundary step after the previous
retained side start; it has not been reduced modulo the color period. -/
theorem deletedSideIntervalEquiv_start (hSides : t.ContractsDeletedSides)
    (s : H.map.Side)
    (i : Fin (t.cornerGapLength (H.orientation.sideStartEquiv s) - 1)) :
    F.orientation.sideStartEquiv (t.deletedSideIntervalEquiv hSides s i).val =
      (F.orientation.boundaryStep^[i.val + 1])
        (FirstReturn.previousRetained F.orientation.boundaryStep
          (Set.range t.startFlagEmbedding)
          (t.retainedStart (H.orientation.sideStartEquiv s))).val := by
  exact F.orientation.sideStartEquiv.apply_symm_apply _

/-- The interval matching comes from the actual Wick strips on its old
side occurrences.  Its noncrossing tree characterization is a further
geometric theorem, not an input to this definition. -/
def intervalPairing (hEdges : t.ContractsDeletedEdges)
    (hSides : t.ContractsDeletedSides) (R : RawEndpointColoring F.map) (s : H.map.Side) :
    SignedPairing (Fin (t.cornerGapLength (H.orientation.sideStartEquiv s) - 1)) :=
  (t.fibrePairing hEdges hSides R s).relabel (t.deletedSideIntervalEquiv hSides s).symm

theorem intervalPairing_partner_original (hEdges : t.ContractsDeletedEdges)
    (hSides : t.ContractsDeletedSides) (R : RawEndpointColoring F.map) (s : H.map.Side)
    (i : Fin (t.cornerGapLength (H.orientation.sideStartEquiv s) - 1)) :
    (t.deletedSideIntervalEquiv hSides s ((t.intervalPairing hEdges hSides R s).partner i)).val =
      F.map.stripSidePartner (t.deletedSideIntervalEquiv hSides s i).val := by
  change ((t.deletedSideIntervalEquiv hSides s)
    ((t.deletedSideIntervalEquiv hSides s).symm
      ((t.fibrePairing hEdges hSides R s).partner
        (t.deletedSideIntervalEquiv hSides s i)))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem intervalPairing_transpose_original (hEdges : t.ContractsDeletedEdges)
    (hSides : t.ContractsDeletedSides) (R : RawEndpointColoring F.map) (s : H.map.Side)
    (i : Fin (t.cornerGapLength (H.orientation.sideStartEquiv s) - 1)) :
    (t.intervalPairing hEdges hSides R s).transpose i =
      R.raw ((F.orientation.boundaryStep^[i.val + 1])
        (FirstReturn.previousRetained F.orientation.boundaryStep
          (Set.range t.startFlagEmbedding)
          (t.retainedStart (H.orientation.sideStartEquiv s))).val).val := by
  change R.raw (F.orientation.sideStartEquiv
    (t.deletedSideIntervalEquiv hSides s i).val).val = _
  rw [t.deletedSideIntervalEquiv_start]

end
end GinibreProducts.Ribbon.RibbonPruningTransport
