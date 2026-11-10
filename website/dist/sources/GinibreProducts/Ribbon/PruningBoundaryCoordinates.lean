import GinibreProducts.Ribbon.PruningCornerInterval
import Mathlib.Logic.Equiv.Sum

/-!
# Global boundary coordinates from actual corner gaps

Every original side start has one reduced corner owner and one literal
position in that owner's gap.  The successor advances inside a gap and,
at its retained last side, enters the first position at the next actual
core side.  These identities provide the boundary half of the global
reconstruction inverse.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.RibbonPruningTransport
noncomputable section

variable {F H : FiniteOrientedRibbon} (t : RibbonPruningTransport F H)

def ownedStart (f : F.orientation.StartFlag) : H.orientation.StartFlag :=
  H.orientation.cornerStartEquiv (t.corners (Quotient.mk F.map.cornerSetoid f.val))

theorem ownedStart_eq_iff (f : F.orientation.StartFlag) (h : H.orientation.StartFlag) :
    t.ownedStart f = h ↔
      t.corners (Quotient.mk F.map.cornerSetoid f.val) =
        Quotient.mk H.map.cornerSetoid h.val := by
  constructor
  · intro heq
    have hc := congrArg H.orientation.cornerStartEquiv.symm heq
    exact (H.orientation.cornerStartEquiv.symm_apply_apply _).symm.trans hc
  · intro hc
    exact (congrArg H.orientation.cornerStartEquiv hc).trans
      (H.orientation.cornerStartEquiv.apply_symm_apply h)

def cornerOwnedFibreEquiv (h : H.orientation.StartFlag) :
    {f : F.orientation.StartFlag //
      t.corners (Quotient.mk F.map.cornerSetoid f.val) =
        Quotient.mk H.map.cornerSetoid h.val} ≃
      {f : F.orientation.StartFlag // t.ownedStart f = h} :=
  Equiv.subtypeEquivRight fun f => (t.ownedStart_eq_iff f h).symm

/-- The actual original boundary slots are partitioned into their ordered
corner gaps, with no quotient by repeated colors or vertices. -/
def startGapEquiv (hSides : t.ContractsDeletedSides) :
    (Σ h : H.orientation.StartFlag, Fin (t.cornerGapLength h)) ≃
      F.orientation.StartFlag :=
  (Equiv.sigmaCongrRight fun h =>
    (t.cornerGapEquiv hSides h).trans (t.cornerOwnedFibreEquiv h)).trans
      (Equiv.sigmaFiberEquiv t.ownedStart)

@[simp] theorem startGapEquiv_apply (hSides : t.ContractsDeletedSides)
    (h : H.orientation.StartFlag) (i : Fin (t.cornerGapLength h)) :
    t.startGapEquiv hSides ⟨h, i⟩ = (t.cornerGapEquiv hSides h i).val := rfl

@[simp] theorem startGapEquiv_symm_owner (hSides : t.ContractsDeletedSides)
    (f : F.orientation.StartFlag) :
    ((t.startGapEquiv hSides).symm f).fst = t.ownedStart f := rfl

theorem cornerGapLength_pos (h : H.orientation.StartFlag) : 0 < t.cornerGapLength h :=
  (FirstReturn.returnTime_spec F.orientation.boundaryStep
    (Set.range t.startFlagEmbedding)
    (FirstReturn.previousRetained F.orientation.boundaryStep
      (Set.range t.startFlagEmbedding) (t.retainedStart h))).pos

theorem induced_retainedStart (hreturn : t.FirstReturnCompatible)
    (h : H.orientation.StartFlag) :
    FirstReturn.induced F.orientation.boundaryStep (Set.range t.startFlagEmbedding)
        (t.retainedStart h) =
      t.retainedStart (H.orientation.boundaryStep h) := by
  apply Subtype.ext
  exact (FirstReturn.induced_nextHit F.orientation.boundaryStep
    (Set.range t.startFlagEmbedding) (t.retainedStart h)).unique (hreturn h)

theorem previousRetained_retainedStart (hreturn : t.FirstReturnCompatible)
    (h : H.orientation.StartFlag) :
    FirstReturn.previousRetained F.orientation.boundaryStep (Set.range t.startFlagEmbedding)
      (t.retainedStart (H.orientation.boundaryStep h)) = t.retainedStart h := by
  apply (FirstReturn.induced F.orientation.boundaryStep
    (Set.range t.startFlagEmbedding)).injective
  change FirstReturn.induced F.orientation.boundaryStep (Set.range t.startFlagEmbedding)
      ((FirstReturn.induced F.orientation.boundaryStep
        (Set.range t.startFlagEmbedding)).symm
          (t.retainedStart (H.orientation.boundaryStep h))) = _
  rw [Equiv.apply_symm_apply, t.induced_retainedStart hreturn]


end
end GinibreProducts.Ribbon.RibbonPruningTransport
