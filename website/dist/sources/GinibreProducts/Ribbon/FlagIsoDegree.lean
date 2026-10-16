import GinibreProducts.Ribbon.FlagIso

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
      N.toMultigraph.degree (e.vertexEquiv v) := by
  classical
  unfold FiniteMultigraph.degree
  apply Finset.card_bij (fun d _ => e.halfedgeEquiv d)
  · intro d hd
    have hv : M.halfedgeVertex d = v := (Finset.mem_filter.mp hd).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change N.halfedgeVertex (e.halfedgeEquiv d) = e.vertexEquiv v
    rw [← e.halfedgeVertex_compat, hv]
  · intro d _ d' _ heq
    exact e.halfedgeEquiv.injective heq
  · intro y hy
    have hy' : N.halfedgeVertex y = e.vertexEquiv v :=
      (Finset.mem_filter.mp hy).2
    have hx : M.halfedgeVertex (e.halfedgeEquiv.symm y) = v := by
      apply e.vertexEquiv.injective
      rw [e.halfedgeVertex_compat]
      simpa only [Equiv.apply_symm_apply] using hy'
    refine ⟨e.halfedgeEquiv.symm y,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, ?_⟩
    exact Equiv.apply_symm_apply _ _

/-- Minimum degree three transports across any flag-map isomorphism. -/
theorem minDegreeThree_map
    (hM : ∀ v, 3 ≤ M.toMultigraph.degree v) :
    ∀ w, 3 ≤ N.toMultigraph.degree w := by
  intro w
  have h := hM (e.vertexEquiv.symm w)
  rw [e.degree_eq] at h
  simpa only [Equiv.apply_symm_apply] using h

end GinibreProducts.Ribbon.FlagIso
