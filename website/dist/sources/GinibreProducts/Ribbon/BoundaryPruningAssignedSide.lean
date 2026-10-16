import GinibreProducts.Ribbon.BoundaryPruningBlocks
import GinibreProducts.Ribbon.SuppressionSideNaturality

/-!
# Actual ownership of every expanded boundary corner

The certified first-arrival corner contraction already fixes the literal
block label. These statements express that fact as actual side ownership,
then compose it with a suppression of the same core. Last positions,
zero-length interiors and singleton blocks are included in the common type.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SignedPairing.BoundaryPruningDatum
noncomputable section

variable {α : Type} [Fintype α] {P : SignedPairing α} {next : Equiv.Perm α}
    {ℓ : α → ℕ} {R : SignedPairing (BoundarySlots ℓ)}
    (D : BoundaryPruningDatum P next ℓ R)

/-- The actual terminal side bearing the original core label. -/
def coreSide (a : α) : D.terminal.map.Side :=
  Quotient.mk D.terminal.map.sideSetoid (D.startIso.symm a).val

@[simp] theorem coreSide_iso (a : α) :
    D.iso.sideEquiv (D.coreSide a) =
      Quotient.mk (P.flagMap next).sideSetoid (a, false) := by
  change Quotient.mk (P.flagMap next).sideSetoid
    (D.iso.equiv (D.startIso.symm a).val) = _
  rw [D.startIso_symm_flag]

theorem corner_slot_iso (x : BoundarySlots ℓ) :
    D.iso.cornerEquiv (D.transport.corners
      (Quotient.mk (boundaryRibbon ℓ R next).map.cornerSetoid (x, false))) =
      Quotient.mk (P.flagMap next).cornerSetoid (x.1, false) := by
  rw [D.corner_slot, FlagIso.cornerEquiv_mk, D.startIso_symm_flag]

/-- No owner constraint is assumed: the actual contraction assigns the
corner at every original slot to the side labelled by its own block. -/
theorem assignedSide_slot_terminal (x : BoundarySlots ℓ) :
    D.transport.assignedSide
        (Quotient.mk (boundaryRibbon ℓ R next).map.cornerSetoid (x, false)) =
      D.coreSide x.1 := by
  unfold RibbonPruningTransport.assignedSide
  rw [D.corner_slot, D.terminal.orientation.cornerFollowingSideEquiv_start]
  rfl

theorem assignedSide_slot (x : BoundarySlots ℓ) :
    D.iso.sideEquiv (D.transport.assignedSide
      (Quotient.mk (boundaryRibbon ℓ R next).map.cornerSetoid (x, false))) =
      Quotient.mk (P.flagMap next).sideSetoid (x.1, false) := by
  rw [D.assignedSide_slot_terminal, D.coreSide_iso]

/-- Any actual suppression from this same terminal core inherits the
computed original-slot owner. -/
theorem assignedReducedSide_slot {H : FiniteOrientedRibbon}
    (u : RibbonSuppressionTransport D.terminal H) (x : BoundarySlots ℓ) :
    D.transport.assignedReducedSide u
        (Quotient.mk (boundaryRibbon ℓ R next).map.cornerSetoid (x, false)) =
      u.sides (D.coreSide x.1) := by
  change u.sides (D.transport.assignedSide _) = _
  rw [D.assignedSide_slot_terminal]

/-- In the prescribed core chart, the same original slot has the computed
owner after any compared actual suppression histories. -/
theorem assignedReducedSide_slot_comparison {H J : FiniteOrientedRibbon}
    (u : RibbonSuppressionTransport D.terminal H)
    (v : RibbonSuppressionTransport
      (FiniteOrientedRibbon.ofMap (P.flagMap next) (P.faceOrientation next)) J)
    (hu : u.IsSuppression) (hv : v.IsSuppression) (e : FlagIso H.map J.map)
    (hinc : ∀ f, D.iso.equiv (u.inclusion f) = v.inclusion (e.equiv f))
    (x : BoundarySlots ℓ) :
    e.sideEquiv (D.transport.assignedReducedSide u
        (Quotient.mk (boundaryRibbon ℓ R next).map.cornerSetoid (x, false))) =
      v.sides (Quotient.mk (P.flagMap next).sideSetoid (x.1, false)) := by
  change e.sideEquiv (u.sides (D.transport.assignedSide _)) = _
  rw [hu.sides_naturality hv D.iso e (fun f => D.endpoint f) hinc]
  exact congrArg v.sides (D.assignedSide_slot x)

end
end GinibreProducts.Ribbon.SignedPairing.BoundaryPruningDatum
