import GinibreProducts.Ribbon.FlagIsoIncidence

/-!
# Degrees are intrinsic to flag-map isomorphism

Incidence degree counts halfedges in one vertex fiber.  An isomorphism of
flag maps bijects both the halfedges and vertices and commutes with the
halfedge-to-vertex map, so it preserves degrees, including the two
incidences of a loop.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FlagIso

variable {α β : Type} [Fintype α] [Fintype β]
variable {M : FlagMap α} {N : FlagMap β} (e : FlagIso M N)

include e

/-- Isomorphic flag maps have equal degree at corresponding vertices. -/
theorem degree_eq (v : M.Vertex) :
    M.toMultigraph.degree v =
      N.toMultigraph.degree (e.vertexEquiv v) :=
  e.incidenceEquiv.degree_eq v

/-- Minimum degree three transports across any flag-map isomorphism. -/
theorem minDegreeThree_map
    (hM : ∀ v, 3 ≤ M.toMultigraph.degree v) :
    ∀ w, 3 ≤ N.toMultigraph.degree w := by
  intro w
  have h := hM (e.vertexEquiv.symm w)
  rw [e.degree_eq] at h
  simpa only [Equiv.apply_symm_apply] using h

end GinibreProducts.Ribbon.FlagIso
