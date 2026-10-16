import GinibreProducts.Decorations.VertexCorners
import GinibreProducts.Ribbon.FlagMultigraph
import Mathlib.Data.Fintype.Card

/-! Incidence-fiber cardinalities are the degrees of the actual flag graph. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.VertexPresentation.Data
noncomputable section
attribute [local instance] Classical.propDecidable

variable {Dart : Type} [Fintype Dart] (P : VertexPresentation.Data Dart)

/-- Normalizing an actual half-edge preserves its incident retained vertex.
This includes each of the two separate incidences of a loop. -/
def vertexIncidenceEquiv (v : P.RotationOrbit) :
    {h : (P.flagMap).toMultigraph.Dart //
      (P.flagMap).toMultigraph.vertex h = P.vertexEquiv.symm v} ≃ P.DartsAt v where
  toFun h := ⟨P.halfedgeEquiv h.val, by
    change Quotient.mk P.rotationSetoid (P.halfedgeEquiv h.val) = v
    rw [← P.vertexEquiv_halfedgeVertex]
    change P.vertexEquiv ((P.flagMap).toMultigraph.vertex h.val) = v
    rw [h.property, Equiv.apply_symm_apply]⟩
  invFun d := ⟨P.halfedgeEquiv.symm d.val, by
    apply P.vertexEquiv.injective
    change P.vertexEquiv ((P.flagMap).halfedgeVertex
      (P.halfedgeEquiv.symm d.val)) = _
    rw [P.vertexEquiv_halfedgeVertex, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact d.property⟩
  left_inv h := by apply Subtype.ext; exact P.halfedgeEquiv.symm_apply_apply h.val
  right_inv d := by apply Subtype.ext; exact P.halfedgeEquiv.apply_symm_apply d.val

/-- The degree in the actual multigraph equals the cardinality of the
corresponding inherited cyclic incidence fiber. -/
theorem card_dartsAt_eq_degree (v : P.RotationOrbit) :
    Fintype.card (P.DartsAt v) =
      (P.flagMap).toMultigraph.degree (P.vertexEquiv.symm v) := by
  classical
  rw [← Fintype.card_congr (P.vertexIncidenceEquiv v)]
  change Fintype.card {h : (P.flagMap).toMultigraph.Dart //
      (P.flagMap).toMultigraph.vertex h = P.vertexEquiv.symm v} = _
  rw [Fintype.card_subtype]
  rfl

theorem minDegreeThree_dartsAt
    (hdeg : ∀ v, 3 ≤ (P.flagMap).toMultigraph.degree v) :
    ∀ v : P.RotationOrbit, 3 ≤ Fintype.card (P.DartsAt v) := by
  intro v
  rw [P.card_dartsAt_eq_degree]
  exact hdeg _

theorem trivalent_dartsAt
    (hdeg : ∀ v, (P.flagMap).toMultigraph.degree v = 3) :
    ∀ v : P.RotationOrbit, Fintype.card (P.DartsAt v) = 3 := by
  intro v
  rw [P.card_dartsAt_eq_degree]
  exact hdeg _

end
end GinibreProducts.Ribbon.VertexPresentation.Data
