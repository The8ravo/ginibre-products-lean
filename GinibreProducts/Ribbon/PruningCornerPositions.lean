import GinibreProducts.Ribbon.PruningBoundaryCoordinates

/-!
# All original corner occurrences in one retained corner fibre

The last position is the retained corner itself.  Every earlier position
is a different deleted side-start corner, in literal original boundary
order.  These coordinates include the retained terminal occurrence even
when the deleted interval is empty.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.RibbonPruningTransport
noncomputable section

variable {F H : FiniteOrientedRibbon} (t : RibbonPruningTransport F H)

def cornerGapCornerEquiv (hSides : t.ContractsDeletedSides) (s : H.map.Side) :
    Fin (t.cornerGapLength (H.orientation.sideStartEquiv s)) ≃
      CornerAssignment.CornersOn t.assignedSide s :=
  (t.cornerGapEquiv hSides (H.orientation.sideStartEquiv s)).trans {
    toFun := fun f => ⟨F.orientation.cornerStartEquiv.symm f.val, by
      change H.orientation.cornerFollowingSideEquiv
        (t.corners (Quotient.mk F.map.cornerSetoid f.val.val)) = s
      rw [f.property, H.orientation.cornerFollowingSideEquiv_start]
      exact H.orientation.sideStartEquiv.symm_apply_apply s⟩
    invFun := fun c => ⟨F.orientation.cornerStartEquiv c.val, by
      change t.corners
        (F.orientation.cornerStartEquiv.symm (F.orientation.cornerStartEquiv c.val)) =
          Quotient.mk H.map.cornerSetoid (H.orientation.sideStartEquiv s).val
      rw [F.orientation.cornerStartEquiv.symm_apply_apply]
      apply H.orientation.cornerFollowingSideEquiv.injective
      change t.assignedSide c.val = H.orientation.cornerFollowingSideEquiv
        (Quotient.mk H.map.cornerSetoid (H.orientation.sideStartEquiv s).val)
      rw [H.orientation.cornerFollowingSideEquiv_start]
      change t.assignedSide c.val =
        H.orientation.sideStartEquiv.symm (H.orientation.sideStartEquiv s)
      rw [H.orientation.sideStartEquiv.symm_apply_apply]
      exact c.property⟩
    left_inv := fun f => Subtype.ext (F.orientation.cornerStartEquiv.apply_symm_apply f.val)
    right_inv := fun c => Subtype.ext (F.orientation.cornerStartEquiv.symm_apply_apply c.val) }

theorem cornerGapCornerEquiv_val (hSides : t.ContractsDeletedSides) (s : H.map.Side)
    (i : Fin (t.cornerGapLength (H.orientation.sideStartEquiv s))) :
    (t.cornerGapCornerEquiv hSides s i).val =
      Quotient.mk F.map.cornerSetoid
        ((F.orientation.boundaryStep^[i.val + 1])
          (FirstReturn.previousRetained F.orientation.boundaryStep
            (Set.range t.startFlagEmbedding)
            (t.retainedStart (H.orientation.sideStartEquiv s))).val).val := by
  change Quotient.mk F.map.cornerSetoid
    (t.cornerGapEquiv hSides (H.orientation.sideStartEquiv s) i).val.val = _
  rw [t.cornerGapEquiv_val]

theorem cornerGapCornerEquiv_last (hSides : t.ContractsDeletedSides) (s : H.map.Side) :
    (t.cornerGapCornerEquiv hSides s (t.gapLast (H.orientation.sideStartEquiv s))).val =
      t.retainedCorner s := by
  change Quotient.mk F.map.cornerSetoid
    (t.startGapEquiv hSides
      ⟨H.orientation.sideStartEquiv s, t.gapLast (H.orientation.sideStartEquiv s)⟩).val = _
  rw [t.startGapEquiv_last]
  rfl

theorem cornerGapCornerEquiv_eq_retained_iff (hSides : t.ContractsDeletedSides)
    (s : H.map.Side) (i : Fin (t.cornerGapLength (H.orientation.sideStartEquiv s))) :
    (t.cornerGapCornerEquiv hSides s i).val = t.retainedCorner s ↔
      i = t.gapLast (H.orientation.sideStartEquiv s) := by
  rw [← t.cornerGapCornerEquiv_last hSides s]
  constructor
  · intro hi
    exact (t.cornerGapCornerEquiv hSides s).injective (Subtype.ext hi)
  · rintro rfl
    rfl

end
end GinibreProducts.Ribbon.RibbonPruningTransport
