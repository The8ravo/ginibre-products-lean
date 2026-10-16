import GinibreProducts.Ribbon.FlagLeafFaces
import GinibreProducts.Ribbon.RibbonPruning
import GinibreProducts.Ribbon.CoreForest

/-! Actual pruning contracts the corners of each deleted strip. These local
equations compose with literal flag inclusion. We keep them in the canonical
low-degree pruning fold together with incidence naturality, and then show
that all corners in an outside-core component have the same image. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

noncomputable section

namespace FlagMap.LocalLeafData

variable {α : Type*} {M : FlagMap α} (D : M.LocalLeafData)

theorem cornerFromOld_eq_attachment_of_removed {f : α} (hf : D.removed f) :
    D.cornerFromOld (Quotient.mk M.cornerSetoid f) = D.attachmentCorner := by
  rcases hf with rfl | rfl | rfl | rfl
  · exact D.cornerFromOld_c
  · have h : (Quotient.mk M.cornerSetoid D.tip : M.Corner) =
        Quotient.mk M.cornerSetoid D.c := Quotient.sound (Or.inr D.r1_tip)
    exact (congrArg D.cornerFromOld h).trans D.cornerFromOld_c
  · exact D.cornerFromOld_a
  · exact D.cornerFromOld_b

/-- Both sides of a deleted strip contract to the actual attachment corner. -/
theorem cornerFromOld_r2_of_removed {f : α} (hf : D.removed f) :
    D.cornerFromOld (Quotient.mk M.cornerSetoid f) =
      D.cornerFromOld (Quotient.mk M.cornerSetoid (M.r2 f)) :=
  (D.cornerFromOld_eq_attachment_of_removed hf).trans
    (D.cornerFromOld_eq_attachment_of_removed (D.removed_r2_of_removed hf)).symm

/-- The two endpoint corners of a deleted side contract together as well. -/
theorem cornerFromOld_r0_of_removed {f : α} (hf : D.removed f) :
    D.cornerFromOld (Quotient.mk M.cornerSetoid f) =
      D.cornerFromOld (Quotient.mk M.cornerSetoid (M.r0 f)) :=
  (D.cornerFromOld_eq_attachment_of_removed hf).trans
    (D.cornerFromOld_eq_attachment_of_removed (D.removed_r0_of_removed hf)).symm

end FlagMap.LocalLeafData

namespace RibbonPruningTransport

variable {F H J : FiniteOrientedRibbon}

/-- A deleted strip identifies its two incident original corner occurrences.
This property concerns the actual transported corner map. -/
def ContractsDeletedEdges (t : RibbonPruningTransport F H) : Prop :=
  ∀ f : F.Flag, (¬ ∃ g : H.Flag, t.inclusion g = f) →
    t.corners (Quotient.mk F.map.cornerSetoid f) =
      t.corners (Quotient.mk F.map.cornerSetoid (F.map.r2 f))

/-- A deleted side identifies its endpoint corner occurrences. Together with
`ContractsDeletedEdges`, this permits transport across a deleted edge. -/
def ContractsDeletedSides (t : RibbonPruningTransport F H) : Prop :=
  ∀ f : F.Flag, (¬ ∃ g : H.Flag, t.inclusion g = f) →
    t.corners (Quotient.mk F.map.cornerSetoid f) =
      t.corners (Quotient.mk F.map.cornerSetoid (F.map.r0 f))

theorem contractsDeletedEdges_refl (F : FiniteOrientedRibbon) :
    (refl F).ContractsDeletedEdges := by
  intro f hf
  exact False.elim (hf ⟨f, rfl⟩)

theorem contractsDeletedSides_refl (F : FiniteOrientedRibbon) :
    (refl F).ContractsDeletedSides := by
  intro f hf
  exact False.elim (hf ⟨f, rfl⟩)

theorem ContractsDeletedEdges.trans {a : RibbonPruningTransport F H}
    {b : RibbonPruningTransport H J} (ha : a.ContractsDeletedEdges)
    (hb : b.ContractsDeletedEdges) : (a.trans b).ContractsDeletedEdges := by
  classical
  intro f hf
  by_cases hfa : ∃ g : H.Flag, a.inclusion g = f
  · obtain ⟨g, rfl⟩ := hfa
    have hg : ¬ ∃ h : J.Flag, b.inclusion h = g := by
      rintro ⟨h, hh⟩
      apply hf
      refine ⟨h, ?_⟩
      change a.inclusion (b.inclusion h) = a.inclusion g
      rw [hh]
    change b.corners (a.corners (Quotient.mk F.map.cornerSetoid (a.inclusion g))) =
      b.corners (a.corners
        (Quotient.mk F.map.cornerSetoid (F.map.r2 (a.inclusion g))))
    rw [a.corner_inclusion, ← a.strip g, a.corner_inclusion]
    exact hb g hg
  · change b.corners (a.corners (Quotient.mk F.map.cornerSetoid f)) =
      b.corners (a.corners (Quotient.mk F.map.cornerSetoid (F.map.r2 f)))
    exact congrArg b.corners (ha f hfa)

theorem ContractsDeletedSides.trans {a : RibbonPruningTransport F H}
    {b : RibbonPruningTransport H J} (ha : a.ContractsDeletedSides)
    (hb : b.ContractsDeletedSides) : (a.trans b).ContractsDeletedSides := by
  classical
  intro f hf
  by_cases hfa : ∃ g : H.Flag, a.inclusion g = f
  · obtain ⟨g, rfl⟩ := hfa
    have hg : ¬ ∃ h : J.Flag, b.inclusion h = g := by
      rintro ⟨h, hh⟩
      apply hf
      refine ⟨h, ?_⟩
      change a.inclusion (b.inclusion h) = a.inclusion g
      rw [hh]
    change b.corners (a.corners (Quotient.mk F.map.cornerSetoid (a.inclusion g))) =
      b.corners (a.corners
        (Quotient.mk F.map.cornerSetoid (F.map.r0 (a.inclusion g))))
    rw [a.corner_inclusion, ← a.along g, a.corner_inclusion]
    exact hb g hg
  · change b.corners (a.corners (Quotient.mk F.map.cornerSetoid f)) =
      b.corners (a.corners (Quotient.mk F.map.cornerSetoid (F.map.r0 f)))
    exact congrArg b.corners (ha f hfa)

end RibbonPruningTransport

namespace FiniteOrientedRibbon

variable (F : FiniteOrientedRibbon) (D : F.map.LocalLeafData)

theorem leafTransport_contractsDeletedEdges : (F.leafTransport D).ContractsDeletedEdges := by
  intro f hf
  have hremoved : D.removed f := by
    by_contra halive
    exact hf ⟨⟨f, halive⟩, rfl⟩
  exact D.cornerFromOld_r2_of_removed hremoved

theorem leafTransport_contractsDeletedSides : (F.leafTransport D).ContractsDeletedSides := by
  intro f hf
  have hremoved : D.removed f := by
    by_contra halive
    exact hf ⟨⟨f, halive⟩, rfl⟩
  exact D.cornerFromOld_r0_of_removed hremoved

end FiniteOrientedRibbon

namespace FiniteMultigraph

variable (G : FiniteMultigraph)

/-- The actual ribbon fold keeps both deleted-strip contraction equations
and incidence naturality. They are proved at each deletion, rather than
assumed of an arbitrary pruning transport. -/
theorem exists_ribbon_after_reduction_contracting_natural {S T : Finset G.Vertex}
    (red : G.LowDegreeReduction S T) :
    ∀ (_hconn : G.IsInducedConnected S) (_htwo : G.IsTwoClosed T)
      (_hne : T.Nonempty) (F : FiniteOrientedRibbon)
      (e : IncidenceEquiv F.graph (G.inducedGraph S)),
    ∃ H : FiniteOrientedRibbon,
      ∃ eH : IncidenceEquiv H.graph (G.inducedGraph T),
      ∃ t : RibbonPruningTransport F H,
        t.IncidenceNaturality G e eH ∧ t.ContractsDeletedEdges ∧
          t.ContractsDeletedSides := by
  induction red with
  | refl S =>
      intro _ _ _ F e
      exact ⟨F, e, RibbonPruningTransport.refl F,
        RibbonPruningTransport.incidenceNaturality_refl F G e,
        RibbonPruningTransport.contractsDeletedEdges_refl F,
        RibbonPruningTransport.contractsDeletedSides_refl F⟩
  | @delete S T v hv hlow tail ih =>
      intro hconn htwo hne F e
      have hTnext : T ⊆ G.deleteVertex S v := LowDegreeReduction.result_subset G tail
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
      have hTS : T ⊆ S := fun w hw => Finset.mem_of_mem_erase (hTnext hw)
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
      let enext : IncidenceEquiv Fnext.graph (G.inducedGraph (G.deleteVertex S v)) :=
        G.ribbonLeafIncidenceStep hv F e D hDe
      have hconnNext : G.IsInducedConnected (G.deleteVertex S v) :=
        G.isInducedConnected_delete_of_degree_lt_two S v hconn hv hlow hnext
      obtain ⟨H, eH, tH, hNatural, hEdges, hSides⟩ :=
        ih hconnNext htwo hne Fnext enext
      exact ⟨H, eH, (F.leafTransport D).trans tH,
        (G.ribbonLeafIncidenceStep_natural hv F e D hDe).trans hNatural,
        (F.leafTransport_contractsDeletedEdges D).trans hEdges,
        (F.leafTransport_contractsDeletedSides D).trans hSides⟩

end FiniteMultigraph

namespace FiniteOrientedRibbon

/-- Canonical pruning with its actual surviving incidence maps and deleted
strip contractions, including the integer defect and minimum-degree facts. -/
theorem exists_ribbon_twoCore_contracting_natural (F : FiniteOrientedRibbon)
    (hconn : F.graph.Connected) (hne : F.graph.twoCoreVertices.Nonempty) :
    ∃ H : FiniteOrientedRibbon,
      ∃ t : RibbonPruningTransport F H,
      ∃ e : FiniteMultigraph.IncidenceEquiv H.graph
          (F.graph.inducedGraph F.graph.twoCoreVertices),
        t.IncidenceNaturality F.graph
            (FiniteMultigraph.IncidenceEquiv.induced_univ F.graph) e ∧
          t.ContractsDeletedEdges ∧ t.ContractsDeletedSides ∧
          (∀ v, 2 ≤ H.graph.degree v) ∧ H.graph.defect = F.graph.defect := by
  obtain ⟨H, e, t, hNatural, hEdges, hSides⟩ :=
    F.graph.exists_ribbon_after_reduction_contracting_natural
      F.graph.exists_reduction_to_twoCore
      ((F.graph.connected_iff_isInducedConnected_univ).mp hconn)
      F.graph.twoCore_isTwoClosed hne F
      (FiniteMultigraph.IncidenceEquiv.induced_univ F.graph)
  refine ⟨H, t, e, hNatural, hEdges, hSides, ?_, ?_⟩
  · intro v
    rw [e.degree_eq]
    exact F.graph.inducedGraph_twoCore_minDegree (e.vertices v)
  · exact e.defect_eq.trans (F.graph.inducedGraph_twoCore_defect
      ((F.graph.connected_iff_isInducedConnected_univ).mp hconn) hne)

end FiniteOrientedRibbon

namespace RibbonPruningTransport

variable {F H : FiniteOrientedRibbon} {t : RibbonPruningTransport F H}

/-- Naturality detects a deleted flag from its actual old vertex. -/
theorem IncidenceNaturality.not_inclusion_of_vertex_not_mem
    {G : FiniteMultigraph} {S T : Finset G.Vertex}
    {eF : FiniteMultigraph.IncidenceEquiv F.graph (G.inducedGraph S)}
    {eH : FiniteMultigraph.IncidenceEquiv H.graph (G.inducedGraph T)}
    (hNatural : t.IncidenceNaturality G eF eH) (f : F.Flag)
    (hf : (eF.vertices (Quotient.mk F.map.vertexSetoid f)).val ∉ T) :
    ¬ ∃ g : H.Flag, t.inclusion g = f := by
  rintro ⟨g, hg⟩
  have hv := hNatural.vertices (Quotient.mk H.map.vertexSetoid g)
  change (eH.vertices (Quotient.mk H.map.vertexSetoid g)).val =
    (eF.vertices (Quotient.mk F.map.vertexSetoid (t.inclusion g))).val at hv
  rw [hg] at hv
  exact hf (hv ▸ (eH.vertices (Quotient.mk H.map.vertexSetoid g)).property)

/-- The `r1` and deleted `r2` moves show that the contracted corner is
constant at any vertex all of whose flags have been deleted. -/
theorem ContractsDeletedEdges.corners_eq_of_vertex_relation
    (hEdges : t.ContractsDeletedEdges) {f g : F.Flag}
    (hfg : F.map.vertexSetoid f g)
    (hDeleted : ∀ k : F.Flag, F.map.vertexSetoid f k →
      ¬ ∃ h : H.Flag, t.inclusion h = k) :
    t.corners (Quotient.mk F.map.cornerSetoid f) =
      t.corners (Quotient.mk F.map.cornerSetoid g) := by
  change Relation.EqvGen (fun f g => F.map.r1 f = g ∨ F.map.r2 f = g) f g at hfg
  revert hDeleted
  induction hfg with
  | rel f g h =>
      intro hDeleted
      rcases h with rfl | rfl
      · exact congrArg t.corners (Quotient.sound (Or.inr rfl))
      · exact hEdges f (hDeleted f (F.map.vertexSetoid.refl f))
  | refl f =>
      intro _
      rfl
  | symm f g hfg ih =>
      intro hDeleted
      apply (ih ?_).symm
      intro k hfk
      exact hDeleted k (F.map.vertexSetoid.trans (F.map.vertexSetoid.symm hfg) hfk)
  | trans f g k hfg hgk ihfg ihgk =>
      intro hDeleted
      apply (ihfg hDeleted).trans (ihgk ?_)
      intro q hgq
      exact hDeleted q (F.map.vertexSetoid.trans hfg hgq)

/-- All corners at an original vertex absent from the retained target have
the same image under an actual contracting pruning transport. -/
theorem IncidenceNaturality.corners_eq_of_vertex_not_mem
    {G : FiniteMultigraph} {S T : Finset G.Vertex}
    {eF : FiniteMultigraph.IncidenceEquiv F.graph (G.inducedGraph S)}
    {eH : FiniteMultigraph.IncidenceEquiv H.graph (G.inducedGraph T)}
    (hNatural : t.IncidenceNaturality G eF eH) (hEdges : t.ContractsDeletedEdges)
    {f g : F.Flag}
    (hf : (eF.vertices (Quotient.mk F.map.vertexSetoid f)).val ∉ T)
    (hfg : F.map.vertexSetoid f g) :
    t.corners (Quotient.mk F.map.cornerSetoid f) =
      t.corners (Quotient.mk F.map.cornerSetoid g) := by
  apply hEdges.corners_eq_of_vertex_relation hfg
  intro k hfk
  have hkf : (Quotient.mk F.map.vertexSetoid k : F.map.Vertex) =
      Quotient.mk F.map.vertexSetoid f := (Quotient.sound hfk).symm
  apply hNatural.not_inclusion_of_vertex_not_mem k
  simpa only [hkf] using hf

/-- Moving inside deleted vertices, or across any edge between them, leaves
the transported corner unchanged. The path uses actual multigraph incidences. -/
theorem IncidenceNaturality.corners_eq_of_deleted_vertex_path
    {G : FiniteMultigraph} {S T : Finset G.Vertex}
    {eF : FiniteMultigraph.IncidenceEquiv F.graph (G.inducedGraph S)}
    {eH : FiniteMultigraph.IncidenceEquiv H.graph (G.inducedGraph T)}
    (hNatural : t.IncidenceNaturality G eF eH)
    (hEdges : t.ContractsDeletedEdges) (hSides : t.ContractsDeletedSides)
    {P : Finset F.graph.Vertex}
    (hP : ∀ v ∈ P, (eF.vertices v).val ∉ T) {f g : F.Flag}
    (hf : Quotient.mk F.map.vertexSetoid f ∈ P)
    (hpath : F.graph.InducedReachable P
      (Quotient.mk F.map.vertexSetoid f) (Quotient.mk F.map.vertexSetoid g)) :
    t.corners (Quotient.mk F.map.cornerSetoid f) =
      t.corners (Quotient.mk F.map.cornerSetoid g) := by
  have aux : ∀ {v : F.graph.Vertex},
      F.graph.InducedReachable P (Quotient.mk F.map.vertexSetoid f) v →
      ∀ k : F.Flag, Quotient.mk F.map.vertexSetoid k = v →
        t.corners (Quotient.mk F.map.cornerSetoid f) =
          t.corners (Quotient.mk F.map.cornerSetoid k) := by
    intro v hp
    induction hp with
    | refl =>
        intro k hk
        exact hNatural.corners_eq_of_vertex_not_mem hEdges (hP _ hf)
          (Quotient.exact hk.symm)
    | @tail a b hfa hab ih =>
        intro q hq
        have hb : b ∈ P := F.graph.inducedAdjacent_mem_right hab
        rcases hab with ⟨ha, d, hd, hdb⟩
        obtain ⟨k, rfl⟩ := Quotient.exists_rep d
        have hd' := (Finset.mem_filter.mp hd).2
        have hka : (Quotient.mk F.map.vertexSetoid k : F.graph.Vertex) = a := hd'.1
        have hkb : (Quotient.mk F.map.vertexSetoid (F.map.r0 k) : F.graph.Vertex) = b :=
          hdb
        have hknot : (eF.vertices (Quotient.mk F.map.vertexSetoid k)).val ∉ T := by
          simpa only [hka] using hP a ha
        have hside := hSides k (hNatural.not_inclusion_of_vertex_not_mem k hknot)
        have hotherNot :
            (eF.vertices (Quotient.mk F.map.vertexSetoid (F.map.r0 k))).val ∉ T := by
          simpa only [hkb] using hP b hb
        have hother := hNatural.corners_eq_of_vertex_not_mem hEdges hotherNot
          (Quotient.exact (hkb.trans hq.symm))
        exact (ih k hka).trans (hside.trans hother)
  exact aux hpath g rfl

/-- Each actual complement component contracts to a single surviving corner.
This is a consequence of the fold invariants and its actual incidence maps. -/
theorem IncidenceNaturality.corners_eq_on_outsideCoreComponent
    {e : FiniteMultigraph.IncidenceEquiv H.graph
      (F.graph.inducedGraph F.graph.twoCoreVertices)}
    (hNatural : t.IncidenceNaturality F.graph
      (FiniteMultigraph.IncidenceEquiv.induced_univ F.graph) e)
    (hEdges : t.ContractsDeletedEdges) (hSides : t.ContractsDeletedSides)
    {x : F.graph.Vertex} (hx : x ∉ F.graph.twoCoreVertices) {f g : F.Flag}
    (hf : Quotient.mk F.map.vertexSetoid f ∈ F.graph.outsideCoreComponent x)
    (hg : Quotient.mk F.map.vertexSetoid g ∈ F.graph.outsideCoreComponent x) :
    t.corners (Quotient.mk F.map.cornerSetoid f) =
      t.corners (Quotient.mk F.map.cornerSetoid g) := by
  apply hNatural.corners_eq_of_deleted_vertex_path hEdges hSides
    (P := F.graph.outsideCoreComponent x) (fun _ hv =>
      F.graph.outsideCoreComponent_not_mem_core hv) hf
  exact (F.graph.outsideCoreComponent_isInducedConnected hx).2 _ hf _ hg

/-- The common image is also the transported core-end corner of the unique
actual attachment dart. The representative `r` keeps its original flag data. -/
theorem IncidenceNaturality.corners_eq_root_attachment
    {e : FiniteMultigraph.IncidenceEquiv H.graph
      (F.graph.inducedGraph F.graph.twoCoreVertices)}
    (hNatural : t.IncidenceNaturality F.graph
      (FiniteMultigraph.IncidenceEquiv.induced_univ F.graph) e)
    (hEdges : t.ContractsDeletedEdges) (hSides : t.ContractsDeletedSides)
    (hconn : F.graph.Connected) (hcore : F.graph.twoCoreVertices.Nonempty)
    {x : F.graph.Vertex} (hx : x ∉ F.graph.twoCoreVertices) {f r : F.Flag}
    (hf : Quotient.mk F.map.vertexSetoid f ∈ F.graph.outsideCoreComponent x)
    (hr : (Quotient.mk F.map.halfedgeSetoid r : F.graph.Dart) =
      F.graph.outsideCoreRootDart hconn hcore x hx) :
    t.corners (Quotient.mk F.map.cornerSetoid f) =
      t.corners (Quotient.mk F.map.cornerSetoid (F.map.r0 r)) := by
  have hrS : Quotient.mk F.map.vertexSetoid r ∈ F.graph.outsideCoreComponent x := by
    have hroot := F.graph.outsideCoreRootDart_source hconn hcore x hx
    rw [← hr] at hroot
    exact hroot
  have hfr := hNatural.corners_eq_on_outsideCoreComponent hEdges hSides hx hf hrS
  have hrnot := F.graph.outsideCoreComponent_not_mem_core hrS
  have hdeleted := hNatural.not_inclusion_of_vertex_not_mem r hrnot
  exact hfr.trans (hSides r hdeleted)

end RibbonPruningTransport

end
end GinibreProducts.Ribbon
