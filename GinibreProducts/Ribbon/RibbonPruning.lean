import GinibreProducts.Ribbon.PruningTransport
import GinibreProducts.Ribbon.FlagLeafFaces
import GinibreProducts.Ribbon.FlagLeafConstructors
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

/-- Every legal finite low-degree pruning with a nonempty two-closed target
has an actual ribbon realization with the transported boundary data. -/
theorem exists_ribbon_after_reduction_natural {S T : Finset G.Vertex}
    (red : G.LowDegreeReduction S T) :
    ∀ (_hconn : G.IsInducedConnected S) (_htwo : G.IsTwoClosed T)
      (_hne : T.Nonempty) (F : FiniteOrientedRibbon)
      (e : IncidenceEquiv F.graph (G.inducedGraph S)),
    ∃ H : FiniteOrientedRibbon,
      ∃ eH : IncidenceEquiv H.graph (G.inducedGraph T),
      ∃ t : RibbonPruningTransport F H,
        t.IncidenceNaturality G e eH := by
  induction red with
  | refl S =>
      intro _ _ _ F e
      exact ⟨F, e, RibbonPruningTransport.refl F,
        RibbonPruningTransport.incidenceNaturality_refl F G e⟩
  | @delete S T v hv hlow tail ih =>
      intro hconn htwo hne F e
      have hTnext : T ⊆ G.deleteVertex S v :=
        LowDegreeReduction.result_subset G tail
      have hnext : (G.deleteVertex S v).Nonempty := by
        obtain ⟨w, hw⟩ := hne
        exact ⟨w, hTnext hw⟩
      have hdegree : G.retainedDegree S v = 1 :=
        G.retainedDegree_eq_one_of_isInducedConnected_of_lt_two
          S v hconn hv hlow hnext
      have hcurrent : F.graph.Connected :=
        e.symm.connected_map (G.inducedGraph_connected S hconn)
      let curv : F.graph.Vertex := e.vertices.symm ⟨v, hv⟩
      have hcurdegree : F.graph.degree curv = 1 := by
        rw [e.degree_eq, show e.vertices curv = ⟨v, hv⟩ from
          e.vertices.apply_symm_apply _]
        rw [G.inducedGraph_degree]
        exact hdegree
      have hTS : T ⊆ S := fun w hw =>
        Finset.mem_of_mem_erase (hTnext hw)
      have hhigh : ∃ w : F.graph.Vertex, 2 ≤ F.graph.degree w := by
        obtain ⟨w, hw⟩ := hne
        refine ⟨e.vertices.symm ⟨w, hTS hw⟩, ?_⟩
        rw [e.degree_eq, e.vertices.apply_symm_apply, G.inducedGraph_degree]
        exact (htwo w hw).trans (G.retainedDegree_mono hTS w)
      obtain ⟨D, hD⟩ := F.map.exists_leafData_of_degree_one
        curv hcurdegree hcurrent hhigh
      have hDe : e.vertices (Quotient.mk F.map.vertexSetoid D.c) = ⟨v, hv⟩ := by
        rw [hD]
        exact e.vertices.apply_symm_apply _
      let Fnext := F.removeLeaf D
      let enext : IncidenceEquiv Fnext.graph
          (G.inducedGraph (G.deleteVertex S v)) :=
        G.ribbonLeafIncidenceStep hv F e D hDe
      have hconnNext : G.IsInducedConnected (G.deleteVertex S v) :=
        G.isInducedConnected_delete_of_degree_lt_two S v hconn hv hlow hnext
      obtain ⟨H, eH, tH, hNatural⟩ := ih hconnNext htwo hne Fnext enext
      exact ⟨H, eH, (F.leafTransport D).trans tH,
        (G.ribbonLeafIncidenceStep_natural hv F e D hDe).trans hNatural⟩

theorem exists_ribbon_after_reduction {S T : Finset G.Vertex}
    (red : G.LowDegreeReduction S T)
    (hconn : G.IsInducedConnected S) (htwo : G.IsTwoClosed T)
    (hne : T.Nonempty) (F : FiniteOrientedRibbon)
    (e : IncidenceEquiv F.graph (G.inducedGraph S)) :
    ∃ H : FiniteOrientedRibbon,
      Nonempty (IncidenceEquiv H.graph (G.inducedGraph T)) ∧
      Nonempty (RibbonPruningTransport F H) := by
  obtain ⟨H, eH, t, _⟩ :=
    G.exists_ribbon_after_reduction_natural red hconn htwo hne F e
  exact ⟨H, ⟨eH⟩, ⟨t⟩⟩

end FiniteMultigraph

namespace FiniteOrientedRibbon

/-- The two-core realization keeps the actual old quotient incidences.
The equations determine its graph equivalence from the surviving flags. -/
theorem exists_ribbon_twoCore_natural (F : FiniteOrientedRibbon)
    (hconn : F.graph.Connected) (hne : F.graph.twoCoreVertices.Nonempty) :
    ∃ H : FiniteOrientedRibbon,
      ∃ t : RibbonPruningTransport F H,
      ∃ e : FiniteMultigraph.IncidenceEquiv H.graph
          (F.graph.inducedGraph F.graph.twoCoreVertices),
        (∀ v, (e.vertices v).val = t.vertexEmbedding v) ∧
        (∀ h, (e.darts h).val = t.halfedgeEmbedding h) ∧
        (∀ v, 2 ≤ H.graph.degree v) ∧ H.graph.defect = F.graph.defect := by
  obtain ⟨H, e, t, hNatural⟩ := F.graph.exists_ribbon_after_reduction_natural
    F.graph.exists_reduction_to_twoCore
    ((F.graph.connected_iff_isInducedConnected_univ).mp hconn)
    F.graph.twoCore_isTwoClosed hne F
    (FiniteMultigraph.IncidenceEquiv.induced_univ F.graph)
  refine ⟨H, t, e, hNatural.vertices, hNatural.darts, ?_, ?_⟩
  · intro v
    rw [e.degree_eq]
    exact F.graph.inducedGraph_twoCore_minDegree (e.vertices v)
  · exact e.defect_eq.trans (F.graph.inducedGraph_twoCore_defect
      ((F.graph.connected_iff_isInducedConnected_univ).mp hconn) hne)

/-- The actual pruned ribbon core has exactly the original labelled faces,
their orientations, and a total contraction of original corner occurrences.
Its incidence graph is the canonical, deletion-order-independent two-core. -/
theorem exists_ribbon_twoCore (F : FiniteOrientedRibbon)
    (hconn : F.graph.Connected) (hne : F.graph.twoCoreVertices.Nonempty) :
    ∃ H : FiniteOrientedRibbon,
      Nonempty (RibbonPruningTransport F H) ∧
      ∃ _e : FiniteMultigraph.IncidenceEquiv H.graph
          (F.graph.inducedGraph F.graph.twoCoreVertices),
        (∀ v, 2 ≤ H.graph.degree v) ∧ H.graph.defect = F.graph.defect := by
  obtain ⟨H, t, e, _, _, hdegree, hdefect⟩ :=
    F.exists_ribbon_twoCore_natural hconn hne
  exact ⟨H, ⟨t⟩, e, hdegree, hdefect⟩

end FiniteOrientedRibbon

end
end GinibreProducts.Ribbon
