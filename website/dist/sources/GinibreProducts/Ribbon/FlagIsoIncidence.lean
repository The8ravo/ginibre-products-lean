import GinibreProducts.Ribbon.FlagIso
import GinibreProducts.Ribbon.IncidenceEquiv

/-! A literal flag isomorphism induces its actual incidence isomorphism. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FlagIso

variable {α β : Type} [Fintype α] [Fintype β]
    {M : FlagMap α} {N : FlagMap β} (e : FlagIso M N)

def incidenceEquiv : FiniteMultigraph.IncidenceEquiv M.toMultigraph N.toMultigraph where
  vertices := e.vertexEquiv
  darts := e.halfedgeEquiv
  vertex_commutes := e.halfedgeVertex_compat
  flip_commutes := e.halfedgeFlip_compat

end GinibreProducts.Ribbon.FlagIso
