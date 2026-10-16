import GinibreProducts.Decorations.VertexDegrees
import GinibreProducts.Decorations.GraphCounts

/-! Natural defect coordinates for the actual reduced incidence graph. -/

set_option autoImplicit false

namespace GinibreProducts.Limits
noncomputable section

variable {Dart : Type} [Fintype Dart]
  (P : Ribbon.VertexPresentation.Data Dart) [Fintype P.RotationOrbit]

local instance reducedGraphDartsAtFintype (v : P.RotationOrbit) :
    Fintype (P.DartsAt v) := by classical exact Subtype.fintype _
omit [Fintype P.RotationOrbit] in

theorem reducedGraph_edgeCount_eq :
    (P.flagMap).toMultigraph.edgeCount = Nat.card P.Pair :=
  (P.flagMap).natCard_edge_eq_edgeCount.symm.trans P.card_edge

theorem reducedGraph_vertexCard_eq :
    Fintype.card (P.flagMap).toMultigraph.Vertex = Fintype.card P.RotationOrbit := by
  calc
    Fintype.card (P.flagMap).toMultigraph.Vertex =
        Nat.card (P.flagMap).toMultigraph.Vertex := Nat.card_eq_fintype_card.symm
    _ = Nat.card P.RotationOrbit := P.card_vertex
    _ = Fintype.card P.RotationOrbit := Nat.card_eq_fintype_card

/-- Minimum degree three makes the natural edge-minus-vertex difference
agree exactly with the signed defect of the actual multigraph. -/
theorem reducedGraph_defect_cast_eq
    (hMin : ∀ v, 3 ≤ (P.flagMap).toMultigraph.degree v) :
    ((P.flagMap).toMultigraph.reducedDegreeData hMin).defect =
      ((Nat.card P.Pair - Fintype.card P.RotationOrbit : ℕ) : ℤ) := by
  have hVle : Fintype.card P.RotationOrbit ≤ Nat.card P.Pair :=
    Decorations.rotationOrbit_card_le_pair_card P (P.minDegreeThree_dartsAt hMin)
  change ((P.flagMap).toMultigraph.edgeCount : ℤ) -
    (Fintype.card (P.flagMap).toMultigraph.Vertex : ℤ) = _
  rw [reducedGraph_edgeCount_eq P, reducedGraph_vertexCard_eq P, Nat.cast_sub hVle]

theorem reducedGraph_edge_le_three_defect
    (hMin : ∀ v, 3 ≤ (P.flagMap).toMultigraph.degree v) :
    Nat.card P.Pair ≤ 3 * (Nat.card P.Pair - Fintype.card P.RotationOrbit) := by
  have h := ((P.flagMap).toMultigraph.reducedDegreeData hMin).edge_le_three_defect
  rw [reducedGraph_defect_cast_eq P hMin] at h
  change ((P.flagMap).toMultigraph.edgeCount : ℤ) ≤ _ at h
  rw [reducedGraph_edgeCount_eq P] at h
  exact_mod_cast h

/-- Equality in the natural reduced edge bound is equivalent to actual
trivalence, including every loop incidence separately. -/
theorem reducedGraph_trivalent_iff
    (hMin : ∀ v, 3 ≤ (P.flagMap).toMultigraph.degree v) :
    (∀ v, (P.flagMap).toMultigraph.degree v = 3) ↔
      Nat.card P.Pair = 3 * (Nat.card P.Pair - Fintype.card P.RotationOrbit) := by
  have h := ((P.flagMap).toMultigraph.reducedDegreeData hMin).edge_eq_three_defect_iff
  rw [reducedGraph_defect_cast_eq P hMin] at h
  change (((P.flagMap).toMultigraph.edgeCount : ℤ) =
    3 * ((Nat.card P.Pair - Fintype.card P.RotationOrbit : ℕ) : ℤ) ↔ _) at h
  rw [reducedGraph_edgeCount_eq P] at h
  constructor
  · intro htri
    exact_mod_cast h.mpr htri
  · intro hEq
    apply h.mp
    exact_mod_cast hEq

theorem reducedGraph_trivalent_vertex_card
    (hMin : ∀ v, 3 ≤ (P.flagMap).toMultigraph.degree v)
    (htri : ∀ v, (P.flagMap).toMultigraph.degree v = 3) :
    Fintype.card P.RotationOrbit =
      2 * (Nat.card P.Pair - Fintype.card P.RotationOrbit) := by
  have h := ((P.flagMap).toMultigraph.reducedDegreeData hMin).vertex_eq_two_defect_of_trivalent htri
  rw [reducedGraph_defect_cast_eq P hMin] at h
  change (Fintype.card (P.flagMap).toMultigraph.Vertex : ℤ) = _ at h
  rw [reducedGraph_vertexCard_eq P] at h
  exact_mod_cast h

end
end GinibreProducts.Limits
