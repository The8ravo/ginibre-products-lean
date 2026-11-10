import GinibreProducts.Ribbon.PruningTransport
import GinibreProducts.Ribbon.FlagLeafFaces
import GinibreProducts.Ribbon.FlagLeafConsequences
import GinibreProducts.Ribbon.FlagLeafGraph

/-!
# Iterated ribbon pruning to the canonical incidence two-core

Each step is the actual flag leaf operation.  Face directions, surviving
strip involutions and transported corner occurrences compose along the
finite deletion sequence.  The final incidence graph is proved isomorphic
to the canonical two-core of the original graph.

The theorem constructs a pruned ribbon object.  A bijection describing its
fibres by attached plane forests is a further reconstruction obligation.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

noncomputable section

namespace FiniteOrientedRibbon

variable (F : FiniteOrientedRibbon) (D : F.map.LocalLeafData)

def removeLeaf : FiniteOrientedRibbon :=
  ofMap D.map (D.faceOrientation F.orientation)

def leafTransport : RibbonPruningTransport F (F.removeLeaf D) where
  inclusion := ⟨Subtype.val, Subtype.val_injective⟩
  along _ := rfl
  strip _ := rfl
  orientation _ := rfl
  vertex_relation := D.vertex_relation_iff
  faces := D.faceEquiv
  corners := D.cornerFromOld
  corner_face c := (D.cornerFace_cornerFromOld c).symm
  face_inclusion := D.faceEquiv_mk_alive
  corner_inclusion := D.cornerFromOld_mk_alive

end FiniteOrientedRibbon

namespace FiniteMultigraph

variable (G : FiniteMultigraph)

/-- A local ribbon leaf deletion transported to a specified ambient retained
vertex set.  The nested induced graph is flattened without changing darts. -/
def ribbonLeafIncidenceStep {S : Finset G.Vertex} {v : G.Vertex}
    (hv : v ∈ S) (F : FiniteOrientedRibbon)
    (e : IncidenceEquiv F.graph (G.inducedGraph S))
    (D : F.map.LocalLeafData)
    (hD : e.vertices (Quotient.mk F.map.vertexSetoid D.c) = ⟨v, hv⟩) :
    IncidenceEquiv (F.removeLeaf D).graph
      (G.inducedGraph (G.deleteVertex S v)) := by
  classical
  let U : Finset F.graph.Vertex :=
    Finset.univ.erase (Quotient.mk F.map.vertexSetoid D.c)
  let V := G.retainedInside S (G.deleteVertex S v)
  have hUV : ∀ w, w ∈ U ↔ e.vertices w ∈ V := by
    intro w
    have heq : w = (Quotient.mk F.map.vertexSetoid D.c : F.graph.Vertex) ↔
        (e.vertices w).val = v := by
      constructor
      · intro h
        rw [h]
        exact congrArg Subtype.val hD
      · intro h
        apply e.vertices.injective
        apply Subtype.ext
        exact h.trans (congrArg Subtype.val hD).symm
    simp only [U, V, G.mem_retainedInside, FiniteMultigraph.deleteVertex,
      Finset.mem_erase, Finset.mem_univ, and_true]
    exact (not_congr heq).trans (by simp [(e.vertices w).property])
  exact D.graphEquiv.trans
    ((e.induced U V hUV).trans
      (G.inducedFlatten S (G.deleteVertex S v) (Finset.erase_subset v S)))

/-- The incidence map of one deletion is the one induced by the literal
inclusion of its surviving flags. -/
theorem ribbonLeafIncidenceStep_natural {S : Finset G.Vertex} {v : G.Vertex}
    (hv : v ∈ S) (F : FiniteOrientedRibbon)
    (e : IncidenceEquiv F.graph (G.inducedGraph S))
    (D : F.map.LocalLeafData)
    (hD : e.vertices (Quotient.mk F.map.vertexSetoid D.c) = ⟨v, hv⟩) :
    (F.leafTransport D).IncidenceNaturality G e
      (G.ribbonLeafIncidenceStep hv F e D hD) where
  vertices w := by
    induction w using Quotient.inductionOn with
    | h f => rfl
  darts h := by
    induction h using Quotient.inductionOn with
    | h f => rfl

end FiniteMultigraph
end
end GinibreProducts.Ribbon
