import GinibreProducts.Ribbon.PruningCornerNoncrossing
import GinibreProducts.Ribbon.BoundaryExpansionLetters
import GinibreProducts.Series.PartialContour

/-!
# Actual whole-corner fibres as partial Ginibre contours

Noncrossing and opposite signs come from the actual common pruning
history.  The only additional input for the colored contour is the literal
original boundary word on the interval.  In the trace application this is
supplied by the trace slot phase, not by periodicity of an arbitrary map.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.RibbonPruningTransport
noncomputable section

open GinibreProducts.Series.TreeContour

variable {F H : FiniteOrientedRibbon} (t : RibbonPruningTransport F H)

def intervalLinearMatching
    (e : FiniteMultigraph.IncidenceEquiv H.graph
      (F.graph.inducedGraph F.graph.twoCoreVertices))
    (hNatural : t.IncidenceNaturality F.graph
      (FiniteMultigraph.IncidenceEquiv.induced_univ F.graph) e)
    (history : t.IsLeafPruning) (hconn : F.graph.Connected)
    (hcore : F.graph.twoCoreVertices.Nonempty)
    (R : RawEndpointColoring F.map) (s : H.map.Side) :
    LinearMatching (t.cornerGapLength (H.orientation.sideStartEquiv s) - 1) where
  partner := (t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s).partner
  involutive := (t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s).involutive
  no_fixed := (t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s).free
  noncrossing := t.intervalPairing_noncrossing e hNatural history hconn hcore R s

def intervalLetter {K : ℕ} (history : t.IsLeafPruning)
    (R : RawEndpointColoring F.map) (color : F.map.Side → Fin K) (s : H.map.Side)
    (i : Fin (t.cornerGapLength (H.orientation.sideStartEquiv s) - 1)) : Fin K × Bool :=
  (color (t.deletedSideIntervalEquiv history.contractsDeletedSides s i).val,
    (t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s).transpose i)

theorem intervalLetter_reverse {K : ℕ} (history : t.IsLeafPruning)
    (R : RawEndpointColoring F.map) (color : F.map.Side → Fin K)
    (hcolor : ∀ a, color (F.map.stripSidePartner a) = color a) (s : H.map.Side)
    (i : Fin (t.cornerGapLength (H.orientation.sideStartEquiv s) - 1)) :
    t.intervalLetter history R color s i = reverseLetter
      (t.intervalLetter history R color s
        ((t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s).partner i)) := by
  apply Prod.ext
  · change color (t.deletedSideIntervalEquiv history.contractsDeletedSides s i).val =
      color (t.deletedSideIntervalEquiv history.contractsDeletedSides s
        ((t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s).partner i)).val
    rw [t.intervalPairing_partner_original, hcolor]
  · change (t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s).transpose i =
      !((t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s).transpose
        ((t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s).partner i))
    have hsign := t.intervalPairing_opposite history R s i
    cases hi : (t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s).transpose i <;>
      cases hj : (t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s).transpose
        ((t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s).partner i) <;>
      simp_all

/-- The letter at each interval slot is read at its exact original forward
position after the previous retained side start. -/
theorem intervalLetter_old_iterate {K : ℕ} (history : t.IsLeafPruning)
    (R : RawEndpointColoring F.map) (color : F.map.Side → Fin K) (s : H.map.Side)
    (i : Fin (t.cornerGapLength (H.orientation.sideStartEquiv s) - 1)) :
    t.intervalLetter history R color s i =
      (color (Quotient.mk F.map.sideSetoid
        ((F.orientation.boundaryStep^[i.val + 1])
          (FirstReturn.previousRetained F.orientation.boundaryStep
            (Set.range t.startFlagEmbedding)
            (t.retainedStart (H.orientation.sideStartEquiv s))).val).val),
        R.raw ((F.orientation.boundaryStep^[i.val + 1])
          (FirstReturn.previousRetained F.orientation.boundaryStep
            (Set.range t.startFlagEmbedding)
            (t.retainedStart (H.orientation.sideStartEquiv s))).val).val) := by
  apply Prod.ext
  · change color (t.deletedSideIntervalEquiv history.contractsDeletedSides s i).val = _
    have hs := (F.orientation.sideStartEquiv.symm_apply_apply
      (t.deletedSideIntervalEquiv history.contractsDeletedSides s i).val).symm
    change (t.deletedSideIntervalEquiv history.contractsDeletedSides s i).val =
      Quotient.mk F.map.sideSetoid
        (F.orientation.sideStartEquiv
          (t.deletedSideIntervalEquiv history.contractsDeletedSides s i).val).val at hs
    rw [t.deletedSideIntervalEquiv_start] at hs
    exact congrArg color hs
  · exact t.intervalPairing_transpose_original history.contractsDeletedEdges
      history.contractsDeletedSides R s i

def intervalPartialGinibreContour {K : ℕ} [NeZero K]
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
      t.intervalLetter history R color s i = ginibreLetter K (phase + (i.val : ZMod (2 * K)))) :
    PartialGinibreContour K phase
      (t.cornerGapLength (H.orientation.sideStartEquiv s) - 1) := by
  refine ⟨t.intervalLinearMatching e hNatural history hconn hcore R s, ?_⟩
  intro i
  exact (hword i).symm.trans
    ((t.intervalLetter_reverse history R color hcolor s i).trans
      (congrArg reverseLetter (hword
        ((t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s).partner i))))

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
  apply SignedPairing.ext_partner_transpose
  · apply Equiv.ext
    intro i
    rfl
  · funext i
    exact (congrArg Prod.snd (hword i)).symm

end
end GinibreProducts.Ribbon.RibbonPruningTransport
