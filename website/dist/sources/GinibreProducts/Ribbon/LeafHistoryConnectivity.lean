import GinibreProducts.Ribbon.PruningHistory
import GinibreProducts.Ribbon.FlagLeafConsequences

/-!
# Connectivity in both directions along actual leaf histories

The erased ribbon leaf is attached by its original edge to a surviving
vertex.  Paths in the retained induced graph project to original incidence
paths, so a connected leaf-deleted map forces the original map to be connected.
Together with the forward leaf theorem this gives connectivity equivalence
for the same literal pruning history.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

namespace FlagMap.LocalLeafData

variable {α : Type} {M : FlagMap α} [Fintype α] (D : M.LocalLeafData)

local instance leafHistoryVertexFintype : Fintype M.Vertex :=
  M.toMultigraph.vertexFintype

local instance leafHistoryVertexDecidableEq : DecidableEq M.Vertex :=
  M.toMultigraph.vertexDecidableEq

/-- A connected actual leaf-deleted ribbon has a connected original graph.
The removed leaf reaches the surviving old corner through its actual edge. -/
theorem graph_connected_of_map_graph_connected
    (hconn : D.map.toMultigraph.Connected) : M.toMultigraph.Connected := by
  classical
  let G := M.toMultigraph
  let leaf : G.Vertex := Quotient.mk M.vertexSetoid D.c
  let anchor : G.Vertex := Quotient.mk M.vertexSetoid D.x
  have hanchor : anchor ≠ leaf := D.vertex_ne_leaf_of_alive D.x_alive
  have hretained : D.graph.Connected := D.graphEquiv.connected_map hconn
  have hbetween : ∀ u v : G.Vertex, u ≠ leaf → v ≠ leaf → G.Reachable u v := by
    intro u v hu hv
    let u' : D.graph.Vertex :=
      ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩⟩
    let v' : D.graph.Vertex :=
      ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩⟩
    have hp := hretained.2 u' v'
    change Relation.ReflTransGen D.graph.Adjacent u' v' at hp
    change Relation.ReflTransGen G.Adjacent u v
    exact Relation.ReflTransGen.lift
      (fun w : D.graph.Vertex => w.val)
      (fun (a b : D.graph.Vertex) (hab : D.graph.Adjacent a b) =>
        (show G.Adjacent a.val b.val from by
          obtain ⟨d, hd, hd'⟩ := hab
          exact ⟨d.val, congrArg Subtype.val hd, congrArg Subtype.val hd'⟩))
      u' v' hp
  have hleafAnchor : G.Adjacent leaf anchor := by
    refine ⟨Quotient.mk M.halfedgeSetoid D.c, rfl, ?_⟩
    change (Quotient.mk M.vertexSetoid D.a : M.Vertex) =
      Quotient.mk M.vertexSetoid D.x
    exact Quotient.sound (M.vertex_r1 D.a)
  have hanchorLeaf : G.Adjacent anchor leaf := by
    obtain ⟨d, hd, hd'⟩ := hleafAnchor
    refine ⟨G.edgeFlip d, hd', ?_⟩
    simpa only [G.involutive d] using hd
  refine ⟨⟨leaf⟩, ?_⟩
  intro u v
  have hu : G.Reachable u anchor := by
    by_cases hu : u = leaf
    · subst u
      exact Relation.ReflTransGen.single hleafAnchor
    · exact hbetween u anchor hu hanchor
  have hv : G.Reachable anchor v := by
    by_cases hv : v = leaf
    · subst v
      exact Relation.ReflTransGen.single hanchorLeaf
    · exact hbetween anchor v hanchor hv
  exact hu.trans hv

/-- An actual nonisolated leaf deletion preserves graph connectivity in both
directions, with the original incidences as path witnesses. -/
theorem map_graph_connected_iff :
    D.map.toMultigraph.Connected ↔ M.toMultigraph.Connected :=
  ⟨D.graph_connected_of_map_graph_connected, D.map_graph_connected⟩

end FlagMap.LocalLeafData

namespace RibbonPruningTransport

variable {F H : FiniteOrientedRibbon} {t : RibbonPruningTransport F H}

/-- Every given actual leaf history preserves and reflects connectivity. -/
theorem IsLeafPruning.graph_connected_iff (history : t.IsLeafPruning) :
    F.graph.Connected ↔ H.graph.Connected := by
  induction history with
  | refl F => exact Iff.rfl
  | leaf F D tail _ ih => exact (D.map_graph_connected_iff).symm.trans ih

/-- A connected terminal ribbon supplies connectivity of the original ribbon
through its actual leaf history. -/
theorem IsLeafPruning.graph_connected_of_terminal (history : t.IsLeafPruning)
    (hconn : H.graph.Connected) : F.graph.Connected :=
  history.graph_connected_iff.mpr hconn

end RibbonPruningTransport
end
end GinibreProducts.Ribbon
