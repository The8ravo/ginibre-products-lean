import GinibreProducts.Tails.RelabelAction
import GinibreProducts.Ribbon.FlagMultigraph
import Lean.Elab.Tactic.Omega

/-!
# Edge range for reduced vertex presentations

The handshaking argument is applied to the actual incidence multigraph of a
vertex presentation.  The edge count is derived from the halfedge quotient,
and the vertex count from rotation orbits.  Thus the arithmetic defect used in
the map count agrees with the graph's edge-minus-vertex defect.
-/

set_option autoImplicit false

namespace GinibreProducts.Tails.PresentationEdgeRange

open Ribbon
open Ribbon.VertexPresentation
open RelabelAction

variable {E V h s : ℕ}

/-- The `2 E` dart labels form exactly `E` paired graph edges. -/
theorem edgeCount_eq (P : Data (Fin (2 * E))) :
    (P.flagMap.toMultigraph).edgeCount = E := by
  classical
  let G := P.flagMap.toMultigraph
  change G.edgeCount = E
  have hDart : Fintype.card G.Dart = 2 * E := by
    have hNat : Nat.card G.Dart = 2 * E := by
      calc
        Nat.card G.Dart = Nat.card (P.flagMap).Halfedge := rfl
        _ = Nat.card (Fin (2 * E)) := Nat.card_congr P.halfedgeEquiv
        _ = 2 * E := by simp
    rwa [Nat.card_eq_fintype_card] at hNat
  have hHandshake := G.card_dart_eq_two_mul_edgeCount
  omega

/-- Vertex-rotation orbits are precisely the vertices of the incidence graph. -/
theorem vertexCount_eq (P : Data (Fin (2 * E)))
    (hV : Nat.card P.RotationOrbit = V) :
    Fintype.card (P.flagMap.toMultigraph).Vertex = V := by
  classical
  have h : Nat.card (P.flagMap.toMultigraph).Vertex = V :=
    P.card_vertex.trans hV
  rwa [Nat.card_eq_fintype_card] at h

/-- The degree-three handshaking bound in the presentation's defect
coordinates `V + h = E`. -/
theorem edge_le_three_defect (P : Data (Fin (2 * E)))
    (hmin : ∀ v, 3 ≤ (P.flagMap.toMultigraph).degree v)
    (hV : Nat.card P.RotationOrbit = V) (hdefect : V + h = E) :
    E ≤ 3 * h := by
  let G := P.flagMap.toMultigraph
  have hEdge : G.edgeCount = E := edgeCount_eq P
  have hVertex : Fintype.card G.Vertex = V := vertexCount_eq P hV
  have hDegree := (G.reducedDegreeData hmin).edge_le_three_defect
  change (G.edgeCount : ℤ) ≤
    3 * ((G.edgeCount : ℤ) - (Fintype.card G.Vertex : ℤ)) at hDegree
  omega

/-- A positive defect also supplies the lower edge bound: at least one
vertex is represented by the nonempty dart set. -/
theorem edge_range (P : Data (Fin (2 * E)))
    (hmin : ∀ v, 3 ≤ (P.flagMap.toMultigraph).degree v)
    (hV : Nat.card P.RotationOrbit = V)
    (hdefect : V + h = E) (hpos : 0 < h) :
    h + 1 ≤ E ∧ E ≤ 3 * h := by
  have hEpos : 0 < E := by omega
  haveI : Nonempty (P.flagMap.toMultigraph).Vertex :=
    ⟨Quotient.mk P.flagMap.vertexSetoid
      ((⟨0, by omega⟩ : Fin (2 * E)), false)⟩
  have hVcount : Fintype.card (P.flagMap.toMultigraph).Vertex = V :=
    vertexCount_eq P hV
  have hVpos : 0 < V := by
    have hc := Fintype.card_pos (α := (P.flagMap.toMultigraph).Vertex)
    omega
  exact ⟨by omega, edge_le_three_defect P hmin hV hdefect⟩

/-- The relabel-invariant reduced marked class has the same edge range. -/
theorem reducedMarkedClass_edge_range
    (M : RestrictedData
      (reducedMarkedClass (Dart := Fin (2 * E)) (s := s) V))
    (hdefect : V + h = E) (hpos : 0 < h) :
    h + 1 ≤ E ∧ E ≤ 3 * h := by
  have hmin : ∀ v,
      3 ≤ (M.1.presentation.flagMap.toMultigraph).degree v :=
    M.1.presentation.minDegreeThree_of_rotationMinThree M.2.2.2.1
  exact edge_range M.1.presentation hmin M.2.2.1 hdefect hpos

end GinibreProducts.Tails.PresentationEdgeRange
