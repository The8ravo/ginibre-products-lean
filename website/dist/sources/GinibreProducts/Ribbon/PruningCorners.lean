import GinibreProducts.Ribbon.PruningTransport
import GinibreProducts.Ribbon.OrientedCorners
import GinibreProducts.Ribbon.CornerAssignment

/-!
# Actual corner ownership after ribbon pruning

An original corner first contracts along the pruning and is then assigned
to the side following it on the surviving oriented boundary.  In particular,
the ownership map used for face marks is supplied by the actual ribbon
operation.  Every surviving side has its own retained original corner.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.RibbonPruningTransport

noncomputable section
attribute [local instance] Classical.propDecidable

variable {F H : FiniteOrientedRibbon} (t : RibbonPruningTransport F H)

/-- The surviving side following the contracted original corner. -/
def assignedSide (c : F.map.Corner) : H.map.Side :=
  H.orientation.cornerFollowingSideEquiv (t.corners c)

theorem assignedSide_face (c : F.map.Corner) :
    H.map.sideFace (t.assignedSide c) = t.faces (F.map.cornerFace c) := by
  rw [assignedSide, H.orientation.cornerFollowingSideEquiv_face, t.corner_face]

/-- The original corner at the start of a surviving oriented side.  Its
representative is an actual included flag, even for the sides of a loop. -/
def retainedCorner (s : H.map.Side) : F.map.Corner :=
  Quotient.mk F.map.cornerSetoid
    (t.inclusion (H.orientation.sideStartEquiv s).val)

theorem assignedSide_retainedCorner (s : H.map.Side) :
    t.assignedSide (t.retainedCorner s) = s := by
  change H.orientation.cornerFollowingSideEquiv
    (t.corners (Quotient.mk F.map.cornerSetoid
      (t.inclusion (H.orientation.sideStartEquiv s).val))) = s
  rw [t.corner_inclusion,
    H.orientation.cornerFollowingSideEquiv_start (H.orientation.sideStartEquiv s)]
  exact H.orientation.sideStartEquiv.symm_apply_apply s

theorem retainedCorner_injective : Function.Injective t.retainedCorner :=
  Function.LeftInverse.injective t.assignedSide_retainedCorner

theorem assignedSide_surjective : Function.Surjective t.assignedSide :=
  Function.RightInverse.surjective t.assignedSide_retainedCorner

theorem retainedCorner_face (s : H.map.Side) :
    t.faces (F.map.cornerFace (t.retainedCorner s)) = H.map.sideFace s := by
  rw [← t.assignedSide_face, t.assignedSide_retainedCorner]

/-- Distinct surviving side occurrences give distinct retained original
corners, without a simplicity condition on the incidence graph. -/
theorem retainedCorner_ne {s u : H.map.Side} (h : s ≠ u) :
    t.retainedCorner s ≠ t.retainedCorner u :=
  fun e => h (t.retainedCorner_injective e)

local instance originalCornerFintype : Fintype F.map.Corner :=
  Quotient.fintype F.map.cornerSetoid

local instance survivingSideFintype : Fintype H.map.Side :=
  Quotient.fintype H.map.sideSetoid

/-- Each surviving side receives at least its retained original corner.
This counts all corners; eligible color-`K` marks are restricted below. -/
theorem assignedCornerCount_pos (s : H.map.Side) :
    0 < CornerAssignment.cornerCount t.assignedSide s := by
  classical
  unfold CornerAssignment.cornerCount
  exact Fintype.card_pos_iff.mpr
    ⟨⟨t.retainedCorner s, t.assignedSide_retainedCorner s⟩⟩

/-- The actual ownership fibres partition each preserved labelled face. -/
def faceCornerPartition (r : H.map.Face) :
    {c : F.map.Corner // t.faces (F.map.cornerFace c) = r} ≃
      (Σ s : {s : H.map.Side // H.map.sideFace s = r},
        CornerAssignment.CornersOn t.assignedSide s.val) :=
  (CornerAssignment.faceCornerPartitionEquiv t.assignedSide
    (fun c => t.faces (F.map.cornerFace c)) H.map.sideFace
    t.assignedSide_face r).symm

/-- Restrict ownership to eligible original corners.  In the trace model the
predicate is level `K`; the other corners are not face-mark choices. -/
def assignedEligibleSide (eligible : F.map.Corner → Prop)
    (c : {c : F.map.Corner // eligible c}) : H.map.Side :=
  t.assignedSide c.val

theorem assignedEligibleSide_face (eligible : F.map.Corner → Prop)
    (c : {c : F.map.Corner // eligible c}) :
    H.map.sideFace (t.assignedEligibleSide eligible c) =
      t.faces (F.map.cornerFace c.val) :=
  t.assignedSide_face c.val

def eligibleFaceCornerPartition (eligible : F.map.Corner → Prop) (r : H.map.Face) :
    {c : {c : F.map.Corner // eligible c} //
      t.faces (F.map.cornerFace c.val) = r} ≃
      (Σ s : {s : H.map.Side // H.map.sideFace s = r},
        CornerAssignment.CornersOn (t.assignedEligibleSide eligible) s.val) :=
  (CornerAssignment.faceCornerPartitionEquiv (t.assignedEligibleSide eligible)
    (fun c => t.faces (F.map.cornerFace c.val)) H.map.sideFace
    (t.assignedEligibleSide_face eligible) r).symm

/-- Eligible side counts sum to the number of eligible original occurrences
on that labelled face, as required for the trace-power constraint. -/
theorem sum_eligibleCornerCount_on_face (eligible : F.map.Corner → Prop)
    (r : H.map.Face) :
    (∑ s : {s : H.map.Side // H.map.sideFace s = r},
      CornerAssignment.cornerCount (t.assignedEligibleSide eligible) s.val) =
      Fintype.card {c : {c : F.map.Corner // eligible c} //
        t.faces (F.map.cornerFace c.val) = r} := by
  have h := CornerAssignment.sum_cornerCount_on_face (t.assignedEligibleSide eligible)
    (fun c => t.faces (F.map.cornerFace c.val)) H.map.sideFace
    (t.assignedEligibleSide_face eligible) r
  simp only [← Nat.card_eq_fintype_card] at h ⊢
  refine Eq.trans ?_ h
  apply Finset.sum_congr
  · ext s
    simp only [Finset.mem_univ]
  · intro s hs
    rfl

/-- Choosing the original eligible face marks multiplies by the actual
eligible ownership-fibre sizes, including zero sizes. -/
theorem card_eligibleMarkChoices {Face : Type*} [Fintype Face]
    (eligible : F.map.Corner → Prop) (markedSide : Face → H.map.Side) :
    Fintype.card (CornerAssignment.MarkChoices
      (t.assignedEligibleSide eligible) markedSide) =
      ∏ r : Face, CornerAssignment.cornerCount
        (t.assignedEligibleSide eligible) (markedSide r) :=
  CornerAssignment.card_markChoices (t.assignedEligibleSide eligible) markedSide

end
end GinibreProducts.Ribbon.RibbonPruningTransport
