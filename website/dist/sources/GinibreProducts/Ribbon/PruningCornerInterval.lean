import GinibreProducts.Ribbon.PruningCornerArrival
import GinibreProducts.Ribbon.PruningSideFibres
import GinibreProducts.Ribbon.BoundaryGap
import GinibreProducts.Ribbon.SignedRelabel

/-!
# Literal ordered side intervals in a pruned corner fibre

The old side starts assigned to one reduced corner are exactly one
first-arrival gap.  Removing its final retained side leaves a finite linear
interval of actual deleted side occurrences.  Its pairing is the restricted
original pairing and is relabelled by this exact interval equivalence.
-/

set_option autoImplicit false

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
          Quotient.mk H.map.cornerSetoid h.val} where
  toFun f := ⟨f.val, (t.arrival_iff_corner_eq hSides f.val h).mp f.property⟩
  invFun f := ⟨f.val, (t.arrival_iff_corner_eq hSides f.val h).mpr f.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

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
          Quotient.mk H.map.cornerSetoid h.val} where
  toFun f := ⟨f.val, f.property.2,
    (t.arrival_iff_corner_eq hSides f.val h).mp f.property.1⟩
  invFun f := ⟨f.val, (t.arrival_iff_corner_eq hSides f.val h).mpr f.property.2,
    f.property.1⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

def deletedStartSideFibreEquiv (s : H.map.Side) :
    {f : F.orientation.StartFlag //
      f ∉ Set.range t.startFlagEmbedding ∧
      t.corners (Quotient.mk F.map.cornerSetoid f.val) =
        Quotient.mk H.map.cornerSetoid (H.orientation.sideStartEquiv s).val} ≃
      t.DeletedSidesAt s where
  toFun f :=
    ⟨F.orientation.sideStartEquiv.symm f.val, by
      constructor
      · change ¬ ∃ g, t.inclusion g =
          (F.orientation.sideStartEquiv (F.orientation.sideStartEquiv.symm f.val)).val
        rw [F.orientation.sideStartEquiv.apply_symm_apply]
        intro hg
        exact f.property.1 ((t.mem_range_startFlagEmbedding_iff f.val).mpr hg)
      · change H.orientation.cornerFollowingSideEquiv
          (t.corners (F.orientation.cornerStartEquiv.symm
            (F.orientation.sideStartEquiv (F.orientation.sideStartEquiv.symm f.val)))) = s
        rw [F.orientation.sideStartEquiv.apply_symm_apply,
          F.orientation.cornerStartEquiv_symm_apply,
          f.property.2, H.orientation.cornerFollowingSideEquiv_start]
        exact H.orientation.sideStartEquiv.symm_apply_apply s⟩
  invFun a :=
    ⟨F.orientation.sideStartEquiv a.val, by
      constructor
      · intro hf
        exact a.property.1
          ((t.mem_range_startFlagEmbedding_iff (F.orientation.sideStartEquiv a.val)).mp hf)
      · apply H.orientation.cornerFollowingSideEquiv.injective
        rw [H.orientation.cornerFollowingSideEquiv_start]
        change t.sideOwner a.val =
          H.orientation.sideStartEquiv.symm (H.orientation.sideStartEquiv s)
        rw [H.orientation.sideStartEquiv.symm_apply_apply]
        exact a.property.2⟩
  left_inv f := by
    apply Subtype.ext
    exact F.orientation.sideStartEquiv.apply_symm_apply f.val
  right_inv a := by
    apply Subtype.ext
    exact F.orientation.sideStartEquiv.symm_apply_apply a.val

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
