import GinibreProducts.Ribbon.SuppressedForestDecoder
import GinibreProducts.Ribbon.EdgeSubdivisionLevels
import GinibreProducts.Ribbon.EdgeSubdivisionRecovery
import GinibreProducts.Ribbon.TraceClassFibrePresentation

/-!
# Actual positive-defect trace packets

Independent positive unit words on the paired core edges construct the
subdivision and its vertex levels. An actual suppression recovers the
prescribed marked core. Independent corner contours and literal owned
peak marks then construct the original trace matching and its powers.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.PositiveTracePacket
noncomputable section

open TraceExpansion SignedPairing ActualMapClass
open Limits.ActualModerateGraphSum

attribute [local instance] Classical.propDecidable

variable {E s V K : ℕ} {q : Classes E s V}

/-- The auxiliary signs choose the two distinct actual dart incidences of
each core edge. The inserted signs are still derived from the unit words. -/
def auxiliaryRaw (D : EdgeSubdivisionColors.Plan (presentation q) K) :
    RawEndpointColoring (presentation q).flagMap where
  raw f := D.endpointBit f.1
  along f := D.endpointBit_partner f.1
  strip _ := rfl

def ribbon (D : EdgeSubdivisionColors.Plan (presentation q) K) : FiniteOrientedRibbon :=
  D.subdivision (markedPresentationOrientation q) (auxiliaryRaw D)

def levels (D : EdgeSubdivisionColors.Plan (presentation q) K) :
    RibbonColoredContours.LevelData (ribbon D) K :=
  D.levelData (markedPresentationOrientation q) (auxiliaryRaw D)

def endpointEmbedding (D : EdgeSubdivisionColors.Plan (presentation q) K) :
    (presentation q).Flag ↪ (ribbon D).Flag :=
  D.endpointEmbedding (markedPresentationOrientation q) (auxiliaryRaw D)

private def actualRepresentative (q : Classes E s V) : MarkedMap E s V :=
  Tails.ActualMapProjection.ofPresentation
    (Tails.ActualMapSurjection.presentationRepresentative q)

theorem canonical_connected (hs : 0 < s) :
    (presentation q).flagMap.toMultigraph.Connected := by
  letI : Nonempty (presentation q).Flag :=
    ⟨markedPresentationMarks q ⟨0, hs⟩⟩
  exact (presentation q).flagMap.toMultigraph_connected (actualRepresentative q).connected

theorem canonical_minDegree :
    ∀ v, 3 ≤ (presentation q).flagMap.toMultigraph.degree v :=
  (actualRepresentative q).minDegree

private theorem presentation_symm_endpoint
    (D : EdgeSubdivisionColors.Plan (presentation q) K)
    (f : (markedPresentationOrientation q).StartFlag × Bool) :
    (markedPresentationOrientation q).endpoint
      (((markedPresentationOrientation q).literalStartPairingFlagIso (auxiliaryRaw D)).equiv.symm f) =
        f.2 := by
  let e := (markedPresentationOrientation q).literalStartPairingFlagIso (auxiliaryRaw D)
  change (e.equiv (e.equiv.symm f)).2 = f.2
  exact congrArg Prod.snd (e.equiv.apply_symm_apply f)

/-- The witness keeps the very same strict degree history, endpoint chart
and literal original endpoint embedding. -/
structure Recovery (D : EdgeSubdivisionColors.Plan (presentation q) K)
    extends SuppressedForestDecoder.Frame q (ribbon D) where
  minDegree : ∀ v, 3 ≤ terminal.graph.degree v
  inclusion_eq : ∀ f, transport.inclusion f = endpointEmbedding D (iso.equiv f)

theorem exists_recovery (hs : 0 < s)
    (D : EdgeSubdivisionColors.Plan (presentation q) K) : Nonempty (Recovery D) := by
  let O := markedPresentationOrientation q
  let S := auxiliaryRaw D
  let P := O.startPairing S
  let e₀ := O.literalStartPairingFlagIso S
  have hc : (P.flagMap O.boundaryStep).toMultigraph.Connected :=
    e₀.incidenceEquiv.connected_map (canonical_connected (q := q) hs)
  have hmin : ∀ v, 3 ≤ (P.flagMap O.boundaryStep).toMultigraph.degree v := by
    exact e₀.minDegreeThree_map (canonical_minDegree (q := q))
  obtain ⟨C, t, ht, _hc, hminC, e, he, hi⟩ :=
    P.edgeSubdivision_exists_recovery (D.sideLength O) (D.pairLength O S)
      (D.sidePositive O) O.boundaryStep (D.sigma O) (D.sigmaSigns O S) hc hmin
  let iso := e.trans e₀.symm
  let A : SuppressedForestDecoder.Frame q (ribbon D) :=
    { terminal := C
      transport := t
      history := ht
      iso := iso
      endpoint := fun f => (presentation_symm_endpoint D (e.equiv f)).trans (he f)
      connected := P.edgeSubdivision_graph_connected (D.sideLength O) (D.pairLength O S)
        (D.sidePositive O) O.boundaryStep (D.sigma O) (D.sigmaSigns O S) hc }
  refine ⟨{ toFrame := A, minDegree := hminC, inclusion_eq := ?_ }⟩
  intro f
  change t.inclusion f = endpointEmbedding D (iso.equiv f)
  rw [hi]
  change edgeSubdivisionFlagEmbedding (D.sideLength O) (D.sidePositive O) (e.equiv f) =
    edgeSubdivisionFlagEmbedding (D.sideLength O) (D.sidePositive O)
      (e₀.equiv (e₀.equiv.symm (e.equiv f)))
  rw [e₀.equiv.apply_symm_apply]

def recovery (hs : 0 < s) (D : EdgeSubdivisionColors.Plan (presentation q) K) : Recovery D :=
  Classical.choice (exists_recovery hs D)

def frame (hs : 0 < s) (D : EdgeSubdivisionColors.Plan (presentation q) K) :
    SuppressedForestDecoder.Frame q (ribbon D) :=
  (recovery hs D).toFrame

theorem minDegree_two (D : EdgeSubdivisionColors.Plan (presentation q) K) :
    ∀ v, 2 ≤ (ribbon D).graph.degree v :=
  ((markedPresentationOrientation q).startPairing (auxiliaryRaw D)).edgeSubdivision_minDegree_two
    (D.sideLength (markedPresentationOrientation q))
    (D.pairLength (markedPresentationOrientation q) (auxiliaryRaw D))
    (D.sidePositive (markedPresentationOrientation q))
    (markedPresentationOrientation q).boundaryStep (D.sigma (markedPresentationOrientation q))
    (D.sigmaSigns (markedPresentationOrientation q) (auxiliaryRaw D))
    (((markedPresentationOrientation q).literalStartPairingFlagIso (auxiliaryRaw D)).minDegreeThree_map
      (canonical_minDegree (q := q)))

variable [NeZero K]

/-- The marked class and its independent edge words determine every
geometric witness. Only the actual corner contours and marks remain. -/
structure Packet (hs : 0 < s) (q : Classes E s V) (K : ℕ) [NeZero K] where
  plan : EdgeSubdivisionColors.Plan (presentation q) K
  forests : SuppressedForestDecoder.Packet (frame hs plan) (levels plan)

namespace Packet

variable {hs : 0 < s} (P : Packet hs q K)

def powers : Fin s → ℕ := P.forests.powers

theorem powers_pos (j : Fin s) : 0 < P.powers j := P.forests.powers_pos j

def matching : Probability.PerfectMatching (MixedTraceSlots K P.powers) := P.forests.matching

theorem matching_compatible : WickQuotient.traceColorCompatible K P.powers P.matching :=
  P.forests.matching_compatible

theorem matching_connected : (traceGraph K P.powers P.matching).Connected :=
  P.forests.matching_connected

theorem matching_defect : (traceGraph K P.powers P.matching).defect =
    (presentation q).flagMap.toMultigraph.defect := P.forests.matching_defect

def decode := P.forests.decode

end Packet

abbrev PacketAt (hs : 0 < s) (q : Classes E s V) (K : ℕ) [NeZero K] (n : Fin s → ℕ) :=
  {P : Packet hs q K // P.powers = n}

end
end GinibreProducts.Ribbon.PositiveTracePacket
