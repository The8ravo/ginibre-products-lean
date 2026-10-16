import GinibreProducts.Ribbon.PruningPartialContour
import GinibreProducts.Ribbon.BoundaryExpansionLetters

/-! # Literal signed reconstruction of an extracted partial contour

The compatible partial contour at an actual pruned corner has exactly the
original restricted signed pairing.  This connects the contour cut/glue
inverse to the original strip involution and the original transpose at
every interval occurrence.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.RibbonPruningTransport
noncomputable section

open GinibreProducts.Series.TreeContour

variable {F H : FiniteOrientedRibbon} (t : RibbonPruningTransport F H)

private theorem contour_pairing_ext {α : Type*} {P Q : SignedPairing α}
    (hp : P.partner = Q.partner) (ht : P.transpose = Q.transpose) : P = Q := by
  cases P
  cases Q
  cases hp
  cases ht
  rfl

/-- This is equality of the signed matchings on their original finite
positions; it retains more information than equality of their cardinalities. -/
theorem intervalPartialGinibreContour_pairing {K : ℕ} [NeZero K]
    (e : FiniteMultigraph.IncidenceEquiv H.graph
      (F.graph.inducedGraph F.graph.twoCoreVertices))
    (hNatural : t.IncidenceNaturality F.graph
      (FiniteMultigraph.IncidenceEquiv.induced_univ F.graph) e)
    (history : t.IsLeafPruning) (hconn : F.graph.Connected)
    (hcore : F.graph.twoCoreVertices.Nonempty)
    (R : RawEndpointColoring F.map) (color : F.map.Side → Fin K)
    (hcolor : ∀ a, color (F.map.stripSidePartner a) = color a)
    (s : H.map.Side) (phase : ZMod (2 * K))
    (hword : ∀ i : Fin (t.cornerGapLength (H.orientation.sideStartEquiv s) - 1),
      t.intervalLetter history R color s i =
        ginibreLetter K (phase + (i.val : ZMod (2 * K)))) :
    SignedPairing.partialContourPairing
        (t.intervalPartialGinibreContour e hNatural history hconn hcore
          R color hcolor s phase hword) =
      t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s := by
  apply contour_pairing_ext
  · apply Equiv.ext
    intro i
    rfl
  · funext i
    exact (congrArg Prod.snd (hword i)).symm

end
end GinibreProducts.Ribbon.RibbonPruningTransport
