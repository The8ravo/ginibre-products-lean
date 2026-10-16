import GinibreProducts.Ribbon.OrientedPresentation
import GinibreProducts.Ribbon.SignedRelabel

/-!
# Signed presentation on the actual oriented side starts

Using start flags as side labels makes the prescribed boundary permutation
literally `boundaryStep`.  The inverse still preserves all three flag moves.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FaceOrientation
noncomputable section

variable {α : Type*} {M : FlagMap α} (O : FaceOrientation M)

def startPairing (R : RawEndpointColoring M) : SignedPairing O.StartFlag :=
  (O.signedPairing R).relabel O.sideStartEquiv

theorem sideStart_permCongr_boundaryNext :
    O.sideStartEquiv.permCongr O.boundaryNext = O.boundaryStep := by
  ext f
  simp only [Equiv.permCongr_apply, boundaryNext, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- The prescribed role is the second coordinate and the first coordinate
is the original side start; the literal boundary step is retained. -/
def startPairingFlagIso (R : RawEndpointColoring M) :
    FlagIso M ((O.startPairing R).flagMap O.boundaryStep) := by
  have e := (O.signedPairingFlagIso R).trans
    ((O.signedPairing R).relabelFlagIso O.sideStartEquiv O.boundaryNext)
  rw [O.sideStart_permCongr_boundaryNext] at e
  exact e

@[simp] theorem startPairing_transpose (R : RawEndpointColoring M)
    (f : O.StartFlag) : (O.startPairing R).transpose f = R.raw f.val := by
  change R.raw (O.sideStartEquiv (O.sideStartEquiv.symm f)).val = R.raw f.val
  rw [O.sideStartEquiv.apply_symm_apply]

theorem startPairing_partner_side (R : RawEndpointColoring M) (f : O.StartFlag) :
    O.sideStartEquiv.symm ((O.startPairing R).partner f) =
      M.stripSidePartner (O.sideStartEquiv.symm f) := by
  change O.sideStartEquiv.symm
    (O.sideStartEquiv (M.stripSidePartner (O.sideStartEquiv.symm f))) = _
  rw [O.sideStartEquiv.symm_apply_apply]

@[simp] theorem startPairing_partner_val (R : RawEndpointColoring M)
    (f : O.StartFlag) :
    ((O.startPairing R).partner f).val =
      InvolutionPairColoring.start M.r0 O.endpoint (M.r2 f.val) := rfl

end
end GinibreProducts.Ribbon.FaceOrientation
