import GinibreProducts.Ribbon.FlagIso
import GinibreProducts.Ribbon.IncidenceEquiv

set_option autoImplicit false

/-! A literal flag isomorphism induces its actual incidence isomorphism. -/


namespace GinibreProducts.Ribbon.FlagIso

variable {α β : Type} [Fintype α] [Fintype β]
    {M : FlagMap α} {N : FlagMap β} (e : FlagIso M N)

def incidenceEquiv : FiniteMultigraph.IncidenceEquiv M.toMultigraph N.toMultigraph where
  vertices := e.vertexEquiv
  darts := e.halfedgeEquiv
  vertex_commutes := e.halfedgeVertex_compat
  flip_commutes := e.halfedgeFlip_compat

end GinibreProducts.Ribbon.FlagIso

/-!
# Degrees are intrinsic to flag-map isomorphism

Incidence degree counts halfedges in one vertex fiber.  An isomorphism of
flag maps bijects both the halfedges and vertices and commutes with the
halfedge-to-vertex map, so it preserves degrees, including the two
incidences of a loop.
-/


namespace GinibreProducts.Ribbon.FlagIso

variable {α β : Type} [Fintype α] [Fintype β]
variable {M : FlagMap α} {N : FlagMap β} (e : FlagIso M N)

include e

/-- Isomorphic flag maps have equal degree at corresponding vertices. -/
theorem degree_eq (v : M.Vertex) :
    M.toMultigraph.degree v =
      N.toMultigraph.degree (e.vertexEquiv v) :=
  e.incidenceEquiv.degree_eq v

end GinibreProducts.Ribbon.FlagIso
