import GinibreProducts.Ribbon.RetainedTracePresentation
import GinibreProducts.Ribbon.EdgeSubdivisionEndpointColors

set_option autoImplicit false

namespace GinibreProducts.Ribbon.RetainedTracePacket
noncomputable section
open TraceExpansion SignedPairing ActualMapClass
attribute [local instance] Classical.propDecidable
variable {s h K : ℕ} (q : RetainedMapIndex s h)

/-- Auxiliary signs distinguish the two literal endpoint incidences. -/
def auxiliaryRaw (D : EdgeSubdivisionColors.Plan (presentation q) K) :
    RawEndpointColoring (presentation q).flagMap where
  raw f := D.endpointBit f.1
  along f := D.endpointBit_partner f.1
  strip _ := rfl

def ribbon (D : EdgeSubdivisionColors.Plan (presentation q) K) : FiniteOrientedRibbon :=
  D.subdivision (markedPresentationOrientation q) (auxiliaryRaw q D)

def levels (D : EdgeSubdivisionColors.Plan (presentation q) K) :
    RibbonColoredContours.LevelData (ribbon q D) K :=
  D.levelData (markedPresentationOrientation q) (auxiliaryRaw q D)

def endpointEmbedding (D : EdgeSubdivisionColors.Plan (presentation q) K) :
    (presentation q).Flag ↪ (ribbon q D).Flag :=
  D.endpointEmbedding (markedPresentationOrientation q) (auxiliaryRaw q D)

end
end GinibreProducts.Ribbon.RetainedTracePacket
