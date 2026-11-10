import GinibreProducts.Ribbon.PruningTransport
import GinibreProducts.Ribbon.OrientedCorners
import GinibreProducts.Ribbon.FlagCorners
import GinibreProducts.Ribbon.SignedPairingQuotients
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Quotient
import Mathlib.Logic.Equiv.Basic

/-! # Corner ownership after ribbon pruning

An original corner contracts to the following side of its surviving corner.
The fibres preserve each individual occurrence and partition each face.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon
noncomputable section
attribute [local instance] Classical.propDecidable

namespace CornerAssignment

/-- The corners assigned to one prescribed side. -/
def CornersOn {Corner Side : Type*} (owner : Corner → Side) (s : Side) :=
  {c : Corner // owner c = s}

noncomputable instance cornersOnFintype {Corner Side : Type*} [Fintype Corner]
    (owner : Corner → Side) (s : Side) : Fintype (CornersOn owner s) := by
  classical
  unfold CornersOn
  infer_instance

end CornerAssignment

namespace RibbonPruningTransport

variable {F H : FiniteOrientedRibbon} (t : RibbonPruningTransport F H)

/-- The surviving side following the contracted original corner. -/
def assignedSide (c : F.map.Corner) : H.map.Side :=
  H.orientation.cornerFollowingSideEquiv (t.corners c)

end RibbonPruningTransport
end
end GinibreProducts.Ribbon
