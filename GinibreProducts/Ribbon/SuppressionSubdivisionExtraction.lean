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
    have hs : H.map.r2 (c.equiv.symm f) =
        c.equiv.symm (((H.orientation.startPairing S).flagMap H.orientation.boundaryStep).r2 f) :=
      (c.symm.map2 f).symm
    have he := t.intervalFlagIso_endpoints hf ha R S
      (((H.orientation.startPairing S).flagMap H.orientation.boundaryStep).r2 f)
    exact (congrArg t.inclusion hs).trans he.symm
  · intro a i hi
    let f : EdgeSubdivisionSlots t.returnWidth × Bool := (⟨a, i⟩, true)
    have hnot : e.equiv f ∉ Set.range t.inclusion := by
      rintro ⟨g, hg⟩
      have hend := t.intervalFlagIso_endpoints hf ha R S (c.equiv g)
      change e.equiv (edgeSubdivisionFlagEmbedding t.returnWidth t.returnWidth_pos (c.equiv g)) =
        t.inclusion (c.equiv.symm (c.equiv g)) at hend
      rw [c.equiv.symm_apply_apply] at hend
      have he := e.equiv.injective (hend.trans hg)
      have h := (edgeSubdivision_endpoint_range t.returnWidth t.returnWidth_pos ⟨a, i⟩ true).mp
        ⟨c.equiv g, he⟩
      rcases h with h | h
      · cases h.1
      · have := h.2
        change i.val = t.returnWidth a - 1 at this
        omega
    have hcomm := history.commute12_of_not_range (e.equiv f) hnot
    apply e.equiv.injective
    rw [e.map1, e.map2, e.map2, e.map1]
    exact hcomm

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

theorem extractedPairing_relabel :
    ((H.orientation.startPairing S).edgeSubdivisionPairing t.returnWidth
      (t.extractedWidth_partner history R S)
      (t.intervalPairing history.firstReturnCompatible history.everyStartArrives R).transpose).relabel
      (t.sideIntervalChart history.firstReturnCompatible history.everyStartArrives) =
        F.orientation.startPairing R := by
  rw [t.extractedPairing_eq history R S]
  exact t.intervalPairing_relabel history.firstReturnCompatible history.everyStartArrives R

/-- Insertion of the actual extracted ordered chains recovers all three
original flag moves and the original prescribed boundary order. -/
def extractedSubdivisionFlagIso :
    FlagIso
      (((H.orientation.startPairing S).edgeSubdivisionPairing t.returnWidth
        (t.extractedWidth_partner history R S)
        (t.intervalPairing history.firstReturnCompatible history.everyStartArrives R).transpose).flagMap
          (edgeSubdivisionNext t.returnWidth t.returnWidth_pos H.orientation.boundaryStep))
      F.map := by
  rw [t.extractedPairing_eq history R S]
  exact t.intervalFlagIso history.firstReturnCompatible history.everyStartArrives R

/-- The finite interval chart carries the same actual local incidence
history, with every original retained endpoint still in its exact slot. -/
theorem intervalEndpointDatum (degreeHistory : t.IsDegreeTwoSuppression) :
    Nonempty (EdgeEndpointDatum (H.orientation.startPairing S)
      t.returnWidth t.returnWidth_pos H.orientation.boundaryStep
      (t.intervalPairing degreeHistory.isSuppression.firstReturnCompatible
        degreeHistory.isSuppression.everyStartArrives R)) := by
  let hf := degreeHistory.isSuppression.firstReturnCompatible
  let ha := degreeHistory.isSuppression.everyStartArrives
  let Q := t.intervalPairing hf ha R
  let A := edgePathRibbon t.returnWidth t.returnWidth_pos H.orientation.boundaryStep Q
  let e := t.intervalFlagIso hf ha R
  let c := H.orientation.literalStartPairingFlagIso S
  obtain ⟨C, u, hu, d, _hd, hincl⟩ := degreeHistory.transfer A e
    (t.intervalFlagIso_endpoint hf ha R)
  refine ⟨⟨C, u, hu, d.trans c, ?_⟩⟩
  intro f
  apply e.equiv.injective
  change e.equiv (u.inclusion f) =
    e.equiv (edgeSubdivisionFlagEmbedding t.returnWidth t.returnWidth_pos
      (c.equiv (d.equiv f)))
  have he := t.intervalFlagIso_endpoints hf ha R S (c.equiv (d.equiv f))
  change e.equiv (edgeSubdivisionFlagEmbedding t.returnWidth t.returnWidth_pos
    (c.equiv (d.equiv f))) = t.inclusion (c.equiv.symm (c.equiv (d.equiv f))) at he
  rw [c.equiv.symm_apply_apply] at he
  exact (hincl f).trans he.symm

end

end GinibreProducts.Ribbon.RibbonSuppressionTransport
