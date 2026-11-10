import GinibreProducts.Ribbon.ActualMarkedVertexRange

/-! The leading edge count detects distinct marked bivalent vertices. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

namespace ActualMapClass.RetainedMarkedMap

variable {E s V h : ℕ} (A : RetainedMarkedMap E s V)

/-- Saturating the edge bound forces one distinct bivalent vertex for
each face mark and degree three at every other vertex, and conversely. -/
theorem edge_eq_leading_iff (hdefect : V + h = E) :
    E = 3 * h + s ↔
      (∀ j, A.map.toMultigraph.degree (A.markVertex j) = 2) ∧
        Function.Injective A.markVertex ∧
        (∀ v, 3 ≤ A.map.toMultigraph.degree v → A.map.toMultigraph.degree v = 3) := by
  rw [← and_assoc, ← A.bivalentCount_eq_marks_iff, A.trivalent_higher_iff hdefect]
  have := A.bivalentCount_le_marks
  have := A.edge_le_three_defect_add_bivalent
  omega

theorem vertex_eq_leading_of_edge_eq (hdefect : V + h = E)
    (hlead : E = 3 * h + s) : V = 2 * h + s := by
  omega

end ActualMapClass.RetainedMarkedMap
end GinibreProducts.Ribbon
