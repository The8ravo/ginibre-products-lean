import GinibreProducts.Ribbon.SuppressionIntervalChart
import GinibreProducts.Ribbon.SuppressionNaturality

/-! # Extracting and reconstructing every actual ordered suppressed chain

The old raw signs are read at the literal ordered interval positions.
The actual suppression history forces paired widths, strip order, and
paired sign XOR. Insertion then reconstructs the original signed pairing
exactly under that same global interval chart.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.RibbonSuppressionTransport

noncomputable section

open SignedPairing

variable {F H : FiniteOrientedRibbon} (t : RibbonSuppressionTransport F H)
    (history : t.IsSuppression) (R : RawEndpointColoring F.map)
    (S : RawEndpointColoring H.map)

/-- The square equations are proved from the original history, never
supplied as an independent chain-reconstruction assumption. -/
theorem intervalEndpointAlgebra :
    EdgeEndpointAlgebra (H.orientation.startPairing S) t.returnWidth t.returnWidth_pos
      H.orientation.boundaryStep
      (t.intervalPairing history.firstReturnCompatible history.everyStartArrives R) := by
  let hf := history.firstReturnCompatible
  let ha := history.everyStartArrives
  let e := t.intervalFlagIso hf ha R
  let c := H.orientation.literalStartPairingFlagIso S
  refine ⟨?_, ?_⟩
  · intro f
    apply e.equiv.injective
    rw [e.map2, t.intervalFlagIso_endpoints hf ha R S, ← t.strip]
    exact (congrArg t.inclusion (c.symm.map2 f).symm).trans
      (t.intervalFlagIso_endpoints hf ha R S _).symm
  · intro a i hi
    let f : EdgeSubdivisionSlots t.returnWidth × Bool := (⟨a, i⟩, true)
    have hnot : e.equiv f ∉ Set.range t.inclusion := by
      rintro ⟨g, hg⟩
      have hend : e.equiv (edgeSubdivisionFlagEmbedding t.returnWidth t.returnWidth_pos
          (c.equiv g)) = t.inclusion g := by
        simpa only [c, Equiv.symm_apply_apply] using t.intervalFlagIso_endpoints hf ha R S (c.equiv g)
      have hlast : i.val = t.returnWidth a - 1 := by
        simpa using (edgeSubdivision_endpoint_range t.returnWidth t.returnWidth_pos ⟨a, i⟩ true).mp
          ⟨c.equiv g, e.equiv.injective (hend.trans hg)⟩
      omega
    apply e.equiv.injective
    simpa only [e.map1, e.map2] using history.commute12_of_not_range (e.equiv f) hnot

include history R in
/-- Equality of the two extracted path lengths is forced by the original
strip endpoints; it is not assumed of the finite first-return widths. -/
theorem extractedWidth_partner (a : H.orientation.StartFlag) :
    t.returnWidth ((H.orientation.startPairing S).partner a) = t.returnWidth a :=
  (t.intervalEndpointAlgebra history R S).pairLength a

theorem extractedSigns :
    (H.orientation.startPairing S).EdgeSubdivisionSigns t.returnWidth
      (t.extractedWidth_partner history R S)
      (t.intervalPairing history.firstReturnCompatible history.everyStartArrives R).transpose :=
  (t.intervalEndpointAlgebra history R S).signs

/-- Exact original partner and individual transpose at every labelled
finite position, before any quotient by colors or vertices. -/
theorem extractedPairing_eq :
    (H.orientation.startPairing S).edgeSubdivisionPairing t.returnWidth
      (t.extractedWidth_partner history R S)
      (t.intervalPairing history.firstReturnCompatible history.everyStartArrives R).transpose =
      t.intervalPairing history.firstReturnCompatible history.everyStartArrives R :=
  (t.intervalEndpointAlgebra history R S).pairing_eq

end

end GinibreProducts.Ribbon.RibbonSuppressionTransport
