import GinibreProducts.Ribbon.PruningCornerComponents
import GinibreProducts.Ribbon.TreeRibbon

/-! Cutting an actual component outside the two-core keeps every flag of
every edge touching that component. Only the corner move at the core end
of its unique attachment is replaced by the strip move. The original face
direction restricts because actual pruning reverses endpoint roles across
each deleted strip. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

noncomputable section

namespace FlagMap.LocalLeafData

variable {α : Type*} {M : FlagMap α} (D : M.LocalLeafData)

theorem endpoint_r2_of_removed (O : FaceOrientation M) {f : α}
    (hf : D.removed f) : O.endpoint (M.r2 f) = !(O.endpoint f) := by
  have hc : O.endpoint D.tip = !(O.endpoint D.c) := by
    simpa only [D.r1_c] using O.corner D.c
  have ha : O.endpoint D.b = !(O.endpoint D.a) := by
    calc
      O.endpoint D.b = O.endpoint (M.r0 D.tip) := congrArg O.endpoint D.r0_tip.symm
      _ = !(O.endpoint D.tip) := O.along D.tip
      _ = !(!(O.endpoint D.c)) := congrArg Bool.not hc
      _ = !(O.endpoint D.a) := congrArg Bool.not (O.along D.c).symm
  rcases hf with rfl | rfl | rfl | rfl
  · exact hc
  · simpa only [D.r1_tip, D.r2_tip] using O.corner D.tip
  · exact ha
  · rw [D.r2_b]
    simpa only [Bool.not_not] using (congrArg Bool.not ha).symm

end FlagMap.LocalLeafData

namespace RibbonPruningTransport

variable {F H J : FiniteOrientedRibbon}

/-- The prescribed old face directions give opposite endpoint roles on
every actual strip removed by this pruning. -/
def DeletedStripOrientation (t : RibbonPruningTransport F H) : Prop :=
  ∀ f : F.Flag, (¬ ∃ g : H.Flag, t.inclusion g = f) →
    F.orientation.endpoint (F.map.r2 f) = !(F.orientation.endpoint f)

theorem deletedStripOrientation_refl (F : FiniteOrientedRibbon) :
    (refl F).DeletedStripOrientation := by
  intro f hf
  exact False.elim (hf ⟨f, rfl⟩)

theorem DeletedStripOrientation.trans {a : RibbonPruningTransport F H}
    {b : RibbonPruningTransport H J} (ha : a.DeletedStripOrientation)
    (hb : b.DeletedStripOrientation) : (a.trans b).DeletedStripOrientation := by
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
    calc
      F.orientation.endpoint (F.map.r2 (a.inclusion g)) =
          F.orientation.endpoint (a.inclusion (H.map.r2 g)) :=
        congrArg F.orientation.endpoint (a.strip g).symm
      _ = H.orientation.endpoint (H.map.r2 g) := (a.orientation _).symm
      _ = !(H.orientation.endpoint g) := hb g hg
      _ = !(F.orientation.endpoint (a.inclusion g)) := congrArg Bool.not (a.orientation g)
  · exact ha f hfa

end RibbonPruningTransport

namespace FiniteOrientedRibbon

theorem leafTransport_deletedStripOrientation (F : FiniteOrientedRibbon)
    (D : F.map.LocalLeafData) : (F.leafTransport D).DeletedStripOrientation := by
  intro f hf
  have hremoved : D.removed f := by
    by_contra halive
    exact hf ⟨⟨f, halive⟩, rfl⟩
  exact D.endpoint_r2_of_removed F.orientation hremoved

end FiniteOrientedRibbon

namespace FiniteMultigraph

variable (G : FiniteMultigraph)

/-- The actual canonical fold carries the corner contractions, original
deleted-strip direction, and literal incidence naturality simultaneously. -/
theorem exists_ribbon_after_reduction_oriented_natural {S T : Finset G.Vertex}
    (red : G.LowDegreeReduction S T) :
    ∀ (_hconn : G.IsInducedConnected S) (_htwo : G.IsTwoClosed T)
      (_hne : T.Nonempty) (F : FiniteOrientedRibbon)
      (e : IncidenceEquiv F.graph (G.inducedGraph S)),
    ∃ H : FiniteOrientedRibbon,
      ∃ eH : IncidenceEquiv H.graph (G.inducedGraph T),
      ∃ t : RibbonPruningTransport F H,
        t.IncidenceNaturality G e eH ∧ t.ContractsDeletedEdges ∧
          t.ContractsDeletedSides ∧ t.DeletedStripOrientation := by
  induction red with
  | refl S =>
      intro _ _ _ F e
      exact ⟨F, e, RibbonPruningTransport.refl F,
        RibbonPruningTransport.incidenceNaturality_refl F G e,
        RibbonPruningTransport.contractsDeletedEdges_refl F,
        RibbonPruningTransport.contractsDeletedSides_refl F,
        RibbonPruningTransport.deletedStripOrientation_refl F⟩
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
      obtain ⟨H, eH, tH, hNatural, hEdges, hSides, hOrientation⟩ :=
        ih hconnNext htwo hne Fnext enext
      exact ⟨H, eH, (F.leafTransport D).trans tH,
        (G.ribbonLeafIncidenceStep_natural hv F e D hDe).trans hNatural,
        (F.leafTransport_contractsDeletedEdges D).trans hEdges,
        (F.leafTransport_contractsDeletedSides D).trans hSides,
        (F.leafTransport_deletedStripOrientation D).trans hOrientation⟩

end FiniteMultigraph

namespace FiniteOrientedRibbon

theorem exists_ribbon_twoCore_oriented_natural (F : FiniteOrientedRibbon)
    (hconn : F.graph.Connected) (hne : F.graph.twoCoreVertices.Nonempty) :
    ∃ H : FiniteOrientedRibbon,
      ∃ t : RibbonPruningTransport F H,
      ∃ e : FiniteMultigraph.IncidenceEquiv H.graph
          (F.graph.inducedGraph F.graph.twoCoreVertices),
        t.IncidenceNaturality F.graph
            (FiniteMultigraph.IncidenceEquiv.induced_univ F.graph) e ∧
          t.ContractsDeletedEdges ∧ t.ContractsDeletedSides ∧
          t.DeletedStripOrientation ∧
          (∀ v, 2 ≤ H.graph.degree v) ∧ H.graph.defect = F.graph.defect := by
  obtain ⟨H, e, t, hNatural, hEdges, hSides, hOrientation⟩ :=
    F.graph.exists_ribbon_after_reduction_oriented_natural
      F.graph.exists_reduction_to_twoCore
      ((F.graph.connected_iff_isInducedConnected_univ).mp hconn)
      F.graph.twoCore_isTwoClosed hne F
      (FiniteMultigraph.IncidenceEquiv.induced_univ F.graph)
  refine ⟨H, t, e, hNatural, hEdges, hSides, hOrientation, ?_, ?_⟩
  · intro v
    rw [e.degree_eq]
    exact F.graph.inducedGraph_twoCore_minDegree (e.vertices v)
  · exact e.defect_eq.trans (F.graph.inducedGraph_twoCore_defect
      ((F.graph.connected_iff_isInducedConnected_univ).mp hconn) hne)

end FiniteOrientedRibbon

end
end GinibreProducts.Ribbon

namespace GinibreProducts.Ribbon.AttachedTreeFlagMap

noncomputable section

abbrev component (F : FiniteOrientedRibbon) (x : F.graph.Vertex) : Finset F.graph.Vertex :=
  F.graph.outsideCoreComponent x

abbrev ownVertex (F : FiniteOrientedRibbon) (f : F.Flag) : F.graph.Vertex :=
  Quotient.mk F.map.vertexSetoid f

abbrev ownDart (F : FiniteOrientedRibbon) (f : F.Flag) : F.graph.Dart :=
  Quotient.mk F.map.halfedgeSetoid f

@[simp] theorem ownVertex_r1 (F : FiniteOrientedRibbon) (f : F.Flag) :
    ownVertex F (F.map.r1 f) = ownVertex F f :=
  (Quotient.sound (F.map.vertex_r1 f)).symm

@[simp] theorem ownVertex_r2 (F : FiniteOrientedRibbon) (f : F.Flag) :
    ownVertex F (F.map.r2 f) = ownVertex F f :=
  (Quotient.sound (F.map.vertex_r2 f)).symm

/-- All original flags of all edges touching the actual component. -/
def AliveS (F : FiniteOrientedRibbon) (x : F.graph.Vertex) (f : F.Flag) : Prop :=
  ownVertex F f ∈ component F x ∨ ownVertex F (F.map.r0 f) ∈ component F x

abbrev Flag (F : FiniteOrientedRibbon) (x : F.graph.Vertex) :=
  {f : F.Flag // AliveS F x f}

instance flagFintype (F : FiniteOrientedRibbon) (x : F.graph.Vertex) :
    Fintype (Flag F x) := Fintype.ofFinite _

theorem alive_r0 (F : FiniteOrientedRibbon) (x : F.graph.Vertex) {f : F.Flag}
    (hf : AliveS F x f) : AliveS F x (F.map.r0 f) := by
  change ownVertex F (F.map.r0 f) ∈ component F x ∨
    ownVertex F (F.map.r0 (F.map.r0 f)) ∈ component F x
  rw [F.map.involutive0 f]
  exact Or.symm hf

theorem alive_r2 (F : FiniteOrientedRibbon) (x : F.graph.Vertex) {f : F.Flag}
    (hf : AliveS F x f) : AliveS F x (F.map.r2 f) := by
  change ownVertex F (F.map.r2 f) ∈ component F x ∨
    ownVertex F (F.map.r0 (F.map.r2 f)) ∈ component F x
  rw [ownVertex_r2, F.map.commute02 f, ownVertex_r2]
  exact hf

def raw1 (F : FiniteOrientedRibbon) (x : F.graph.Vertex) (f : F.Flag) : F.Flag := by
  classical
  exact if ownVertex F f ∈ component F x then F.map.r1 f else F.map.r2 f

theorem raw1_of_mem (F : FiniteOrientedRibbon) (x : F.graph.Vertex) {f : F.Flag}
    (hf : ownVertex F f ∈ component F x) : raw1 F x f = F.map.r1 f := by
  simp only [raw1, if_pos hf]

theorem raw1_of_not_mem (F : FiniteOrientedRibbon) (x : F.graph.Vertex) {f : F.Flag}
    (hf : ownVertex F f ∉ component F x) : raw1 F x f = F.map.r2 f := by
  simp only [raw1, if_neg hf]

@[simp] theorem ownVertex_raw1 (F : FiniteOrientedRibbon) (x : F.graph.Vertex)
    (f : F.Flag) : ownVertex F (raw1 F x f) = ownVertex F f := by
  classical
  by_cases hf : ownVertex F f ∈ component F x
  · rw [raw1_of_mem F x hf, ownVertex_r1]
  · rw [raw1_of_not_mem F x hf, ownVertex_r2]

theorem alive_raw1 (F : FiniteOrientedRibbon) (x : F.graph.Vertex) {f : F.Flag}
    (hf : AliveS F x f) : AliveS F x (raw1 F x f) := by
  classical
  by_cases hmem : ownVertex F f ∈ component F x
  · exact Or.inl (by simpa only [ownVertex_raw1] using hmem)
  · rw [raw1_of_not_mem F x hmem]
    exact alive_r2 F x hf

theorem raw1_involutive (F : FiniteOrientedRibbon) (x : F.graph.Vertex) :
    Function.Involutive (raw1 F x) := by
  classical
  intro f
  by_cases hf : ownVertex F f ∈ component F x
  · have hnext : ownVertex F (F.map.r1 f) ∈ component F x := by
      rw [ownVertex_r1]
      exact hf
    rw [raw1_of_mem F x hf, raw1_of_mem F x hnext]
    exact F.map.involutive1 f
  · have hnext : ownVertex F (F.map.r2 f) ∉ component F x := by
      rw [ownVertex_r2]
      exact hf
    rw [raw1_of_not_mem F x hf, raw1_of_not_mem F x hnext]
    exact F.map.involutive2 f

/-- The component cut changes only the corner pairing at its core root. -/
def map (F : FiniteOrientedRibbon) (x : F.graph.Vertex) : FlagMap (Flag F x) where
  r0 :=
    { toFun := fun f => ⟨F.map.r0 f.val, alive_r0 F x f.property⟩
      invFun := fun f => ⟨F.map.r0 f.val, alive_r0 F x f.property⟩
      left_inv := fun f => Subtype.ext (F.map.involutive0 f.val)
      right_inv := fun f => Subtype.ext (F.map.involutive0 f.val) }
  r1 :=
    { toFun := fun f => ⟨raw1 F x f.val, alive_raw1 F x f.property⟩
      invFun := fun f => ⟨raw1 F x f.val, alive_raw1 F x f.property⟩
      left_inv := fun f => Subtype.ext (raw1_involutive F x f.val)
      right_inv := fun f => Subtype.ext (raw1_involutive F x f.val) }
  r2 :=
    { toFun := fun f => ⟨F.map.r2 f.val, alive_r2 F x f.property⟩
      invFun := fun f => ⟨F.map.r2 f.val, alive_r2 F x f.property⟩
      left_inv := fun f => Subtype.ext (F.map.involutive2 f.val)
      right_inv := fun f => Subtype.ext (F.map.involutive2 f.val) }
  involutive0 := fun f => Subtype.ext (F.map.involutive0 f.val)
  involutive1 := fun f => Subtype.ext (raw1_involutive F x f.val)
  involutive2 := fun f => Subtype.ext (F.map.involutive2 f.val)
  free0 := fun f h => F.map.free0 f.val (congrArg Subtype.val h)
  free1 := by
    intro f h
    have hv := congrArg Subtype.val h
    change raw1 F x f.val = f.val at hv
    classical
    by_cases hf : ownVertex F f.val ∈ component F x
    · rw [raw1_of_mem F x hf] at hv
      exact F.map.free1 f.val hv
    · rw [raw1_of_not_mem F x hf] at hv
      exact F.map.free2 f.val hv
  free2 := fun f h => F.map.free2 f.val (congrArg Subtype.val h)
  commute02 := fun f => Subtype.ext (F.map.commute02 f.val)
  separated02 := fun f h => F.map.separated02 f.val (congrArg Subtype.val h)

@[simp] theorem map_r0_val (F : FiniteOrientedRibbon) (x : F.graph.Vertex)
    (f : Flag F x) : ((map F x).r0 f).val = F.map.r0 f.val := rfl

@[simp] theorem map_r2_val (F : FiniteOrientedRibbon) (x : F.graph.Vertex)
    (f : Flag F x) : ((map F x).r2 f).val = F.map.r2 f.val := rfl

@[simp] theorem map_r1_val (F : FiniteOrientedRibbon) (x : F.graph.Vertex)
    (f : Flag F x) : ((map F x).r1 f).val = raw1 F x f.val := rfl

theorem map_r1_of_mem (F : FiniteOrientedRibbon) (x : F.graph.Vertex)
    (f : Flag F x) (hf : ownVertex F f.val ∈ component F x) :
    ((map F x).r1 f).val = F.map.r1 f.val := raw1_of_mem F x hf

theorem map_r1_of_not_mem (F : FiniteOrientedRibbon) (x : F.graph.Vertex)
    (f : Flag F x) (hf : ownVertex F f.val ∉ component F x) :
    (map F x).r1 f = (map F x).r2 f :=
  Subtype.ext (raw1_of_not_mem F x hf)

/-- Any original flag on an edge touching the component has been deleted
from the actual core pruning, including the flag at the core endpoint. -/
theorem alive_not_inclusion {F H : FiniteOrientedRibbon}
    {t : RibbonPruningTransport F H}
    {e : FiniteMultigraph.IncidenceEquiv H.graph
      (F.graph.inducedGraph F.graph.twoCoreVertices)}
    (hNatural : t.IncidenceNaturality F.graph
      (FiniteMultigraph.IncidenceEquiv.induced_univ F.graph) e)
    (x : F.graph.Vertex) {f : F.Flag} (hf : AliveS F x f) :
    ¬ ∃ g : H.Flag, t.inclusion g = f := by
  rcases hf with hf | hf
  · exact hNatural.not_inclusion_of_vertex_not_mem f
      (F.graph.outsideCoreComponent_not_mem_core hf)
  · have hother := hNatural.not_inclusion_of_vertex_not_mem (F.map.r0 f)
      (F.graph.outsideCoreComponent_not_mem_core hf)
    rintro ⟨g, hg⟩
    apply hother
    refine ⟨H.map.r0 g, ?_⟩
    rw [t.along, hg]

/-- The cut carries the prescribed original face directions. -/
def orientation {F H : FiniteOrientedRibbon} {t : RibbonPruningTransport F H}
    {e : FiniteMultigraph.IncidenceEquiv H.graph
      (F.graph.inducedGraph F.graph.twoCoreVertices)}
    (hNatural : t.IncidenceNaturality F.graph
      (FiniteMultigraph.IncidenceEquiv.induced_univ F.graph) e)
    (hOrientation : t.DeletedStripOrientation) (x : F.graph.Vertex) :
    FaceOrientation (map F x) where
  endpoint f := F.orientation.endpoint f.val
  along f := F.orientation.along f.val
  corner f := by
    change F.orientation.endpoint (raw1 F x f.val) = !(F.orientation.endpoint f.val)
    classical
    by_cases hf : ownVertex F f.val ∈ component F x
    · rw [raw1_of_mem F x hf]
      exact F.orientation.corner f.val
    · rw [raw1_of_not_mem F x hf]
      exact hOrientation f.val (alive_not_inclusion hNatural x f.property)

@[simp] theorem orientation_endpoint {F H : FiniteOrientedRibbon}
    {t : RibbonPruningTransport F H}
    {e : FiniteMultigraph.IncidenceEquiv H.graph
      (F.graph.inducedGraph F.graph.twoCoreVertices)}
    (hNatural : t.IncidenceNaturality F.graph
      (FiniteMultigraph.IncidenceEquiv.induced_univ F.graph) e)
    (hOrientation : t.DeletedStripOrientation) (x : F.graph.Vertex) (f : Flag F x) :
    (orientation hNatural hOrientation x).endpoint f = F.orientation.endpoint f.val := rfl

def ribbon {F H : FiniteOrientedRibbon} {t : RibbonPruningTransport F H}
    {e : FiniteMultigraph.IncidenceEquiv H.graph
      (F.graph.inducedGraph F.graph.twoCoreVertices)}
    (hNatural : t.IncidenceNaturality F.graph
      (FiniteMultigraph.IncidenceEquiv.induced_univ F.graph) e)
    (hOrientation : t.DeletedStripOrientation) (x : F.graph.Vertex) :
    FiniteOrientedRibbon :=
  FiniteOrientedRibbon.ofMap (map F x) (orientation hNatural hOrientation x)

theorem ownVertex_mem_core_of_not_mem (F : FiniteOrientedRibbon) (x : F.graph.Vertex)
    (f : Flag F x) (hf : ownVertex F f.val ∉ component F x) :
    ownVertex F f.val ∈ F.graph.twoCoreVertices := by
  classical
  have hother : ownVertex F (F.map.r0 f.val) ∈ component F x :=
    f.property.resolve_left hf
  by_contra hcore
  have hflip : F.graph.vertex (F.graph.edgeFlip (ownDart F (F.map.r0 f.val))) ∉
      F.graph.twoCoreVertices := by
    change ownVertex F (F.map.r0 (F.map.r0 f.val)) ∉ F.graph.twoCoreVertices
    rw [F.map.involutive0 f.val]
    exact hcore
  have hback := F.graph.outsideCoreComponent_no_crossing
    (ownDart F (F.map.r0 f.val)) hother hflip
  apply hf
  change ownVertex F (F.map.r0 (F.map.r0 f.val)) ∈ component F x at hback
  rw [F.map.involutive0 f.val] at hback
  exact hback

def rootOldFlag (F : FiniteOrientedRibbon) (hconn : F.graph.Connected)
    (hcore : F.graph.twoCoreVertices.Nonempty) (x : F.graph.Vertex)
    (hx : x ∉ F.graph.twoCoreVertices) : F.Flag :=
  Classical.choose (Quotient.exists_rep
    (F.graph.edgeFlip (F.graph.outsideCoreRootDart hconn hcore x hx)))

theorem rootOldFlag_dart (F : FiniteOrientedRibbon) (hconn : F.graph.Connected)
    (hcore : F.graph.twoCoreVertices.Nonempty) (x : F.graph.Vertex)
    (hx : x ∉ F.graph.twoCoreVertices) :
    ownDart F (rootOldFlag F hconn hcore x hx) =
      F.graph.edgeFlip (F.graph.outsideCoreRootDart hconn hcore x hx) :=
  Classical.choose_spec (Quotient.exists_rep
    (F.graph.edgeFlip (F.graph.outsideCoreRootDart hconn hcore x hx)))

theorem rootOldFlag_vertex_mem_core (F : FiniteOrientedRibbon)
    (hconn : F.graph.Connected) (hcore : F.graph.twoCoreVertices.Nonempty)
    (x : F.graph.Vertex) (hx : x ∉ F.graph.twoCoreVertices) :
    ownVertex F (rootOldFlag F hconn hcore x hx) ∈ F.graph.twoCoreVertices := by
  have h := F.graph.outsideCoreRootDart_target hconn hcore x hx
  rw [← rootOldFlag_dart F hconn hcore x hx] at h
  exact h

theorem rootOldFlag_other_mem (F : FiniteOrientedRibbon)
    (hconn : F.graph.Connected) (hcore : F.graph.twoCoreVertices.Nonempty)
    (x : F.graph.Vertex) (hx : x ∉ F.graph.twoCoreVertices) :
    ownVertex F (F.map.r0 (rootOldFlag F hconn hcore x hx)) ∈ component F x := by
  have heq := congrArg F.graph.edgeFlip (rootOldFlag_dart F hconn hcore x hx)
  rw [F.graph.edgeFlip_edgeFlip] at heq
  have h := F.graph.outsideCoreRootDart_source hconn hcore x hx
  rw [← heq] at h
  exact h

/-- The canonical root flag is at the core end of the original attachment. -/
def rootFlag (F : FiniteOrientedRibbon) (hconn : F.graph.Connected)
    (hcore : F.graph.twoCoreVertices.Nonempty) (x : F.graph.Vertex)
    (hx : x ∉ F.graph.twoCoreVertices) : Flag F x :=
  ⟨rootOldFlag F hconn hcore x hx, Or.inr (rootOldFlag_other_mem F hconn hcore x hx)⟩

theorem rootFlag_not_mem (F : FiniteOrientedRibbon) (hconn : F.graph.Connected)
    (hcore : F.graph.twoCoreVertices.Nonempty) (x : F.graph.Vertex)
    (hx : x ∉ F.graph.twoCoreVertices) :
    ownVertex F (rootFlag F hconn hcore x hx).val ∉ component F x := by
  intro h
  exact F.graph.outsideCoreComponent_not_mem_core h
    (rootOldFlag_vertex_mem_core F hconn hcore x hx)

theorem map_r1_rootFlag (F : FiniteOrientedRibbon) (hconn : F.graph.Connected)
    (hcore : F.graph.twoCoreVertices.Nonempty) (x : F.graph.Vertex)
    (hx : x ∉ F.graph.twoCoreVertices) :
    (map F x).r1 (rootFlag F hconn hcore x hx) =
      (map F x).r2 (rootFlag F hconn hcore x hx) :=
  map_r1_of_not_mem F x _ (rootFlag_not_mem F hconn hcore x hx)

private theorem outside_halfedge_eq (F : FiniteOrientedRibbon)
    (hconn : F.graph.Connected) (hcore : F.graph.twoCoreVertices.Nonempty)
    (x : F.graph.Vertex) (hx : x ∉ F.graph.twoCoreVertices)
    (f g : Flag F x) (hf : ownVertex F f.val ∉ component F x)
    (hg : ownVertex F g.val ∉ component F x) : ownDart F f.val = ownDart F g.val := by
  have one : ∀ q : Flag F x, ownVertex F q.val ∉ component F x →
      ownDart F (F.map.r0 q.val) = F.graph.outsideCoreRootDart hconn hcore x hx := by
    intro q hq
    apply F.graph.outsideCoreRootDart_unique hconn hcore x hx
    · exact q.property.resolve_left hq
    · change ownVertex F (F.map.r0 (F.map.r0 q.val)) ∈ F.graph.twoCoreVertices
      rw [F.map.involutive0 q.val]
      exact ownVertex_mem_core_of_not_mem F x q hq
  have heq := congrArg F.graph.edgeFlip ((one f hf).trans (one g hg).symm)
  change ownDart F (F.map.r0 (F.map.r0 f.val)) =
    ownDart F (F.map.r0 (F.map.r0 g.val)) at heq
  rw [F.map.involutive0 f.val, F.map.involutive0 g.val] at heq
  exact heq

private theorem lift_vertex_relation_raw (F : FiniteOrientedRibbon)
    (x : F.graph.Vertex) {f g : F.Flag} (hfg : F.map.vertexSetoid f g) :
    ∀ (hf : ownVertex F f ∈ component F x) (hg : ownVertex F g ∈ component F x),
      (map F x).vertexSetoid (⟨f, Or.inl hf⟩ : Flag F x) ⟨g, Or.inl hg⟩ := by
  change Relation.EqvGen (fun f g => F.map.r1 f = g ∨ F.map.r2 f = g) f g at hfg
  induction hfg with
  | rel f g h =>
      intro hf hg
      rcases h with rfl | rfl
      · exact Relation.EqvGen.rel _ _
          (Or.inl (Subtype.ext (raw1_of_mem F x hf)))
      · exact Relation.EqvGen.rel _ _ (Or.inr (Subtype.ext rfl))
  | refl f =>
      intro hf hg
      exact (map F x).vertexSetoid.refl _
  | symm f g _ ih =>
      intro hf hg
      exact (map F x).vertexSetoid.symm (ih hg hf)
  | trans f g k hfg hgk ihfg ihgk =>
      intro hf hk
      have heq : ownVertex F f = ownVertex F g := Quotient.sound hfg
      have hg : ownVertex F g ∈ component F x := heq ▸ hf
      exact (map F x).vertexSetoid.trans (ihfg hf hg) (ihgk hg hk)

theorem lift_vertex_relation (F : FiniteOrientedRibbon) (x : F.graph.Vertex)
    {f g : Flag F x} (hf : ownVertex F f.val ∈ component F x)
    (hg : ownVertex F g.val ∈ component F x) (hfg : F.map.vertexSetoid f.val g.val) :
    (map F x).vertexSetoid f g := lift_vertex_relation_raw F x hfg hf hg

abbrev VertexLabel (F : FiniteOrientedRibbon) (x : F.graph.Vertex) :=
  {v : F.graph.Vertex // v ∈ component F x} ⊕ PUnit.{1}

def vertexLabel (F : FiniteOrientedRibbon) (x : F.graph.Vertex) (f : Flag F x) :
    VertexLabel F x := by
  classical
  exact if h : ownVertex F f.val ∈ component F x then
    Sum.inl ⟨ownVertex F f.val, h⟩ else Sum.inr PUnit.unit

theorem vertexLabel_eq_of_vertex_eq (F : FiniteOrientedRibbon) (x : F.graph.Vertex)
    (f g : Flag F x) (hfg : ownVertex F f.val = ownVertex F g.val) :
    vertexLabel F x f = vertexLabel F x g := by
  simp only [vertexLabel, hfg]

def vertexToLabel (F : FiniteOrientedRibbon) (x : F.graph.Vertex) :
    (map F x).Vertex → VertexLabel F x :=
  Quotient.lift (vertexLabel F x) (by
    intro f g hfg
    change Relation.EqvGen
      (fun f g : Flag F x => (map F x).r1 f = g ∨ (map F x).r2 f = g) f g at hfg
    induction hfg with
    | rel f g h =>
        rcases h with rfl | rfl
        · apply vertexLabel_eq_of_vertex_eq
          exact (ownVertex_raw1 F x f.val).symm
        · apply vertexLabel_eq_of_vertex_eq
          exact (ownVertex_r2 F f.val).symm
    | refl f => rfl
    | symm f g _ ih => exact ih.symm
    | trans f g k _ _ ihfg ihgk => exact ihfg.trans ihgk)

theorem vertexToLabel_injective (F : FiniteOrientedRibbon)
    (hconn : F.graph.Connected) (hcore : F.graph.twoCoreVertices.Nonempty)
    (x : F.graph.Vertex) (hx : x ∉ F.graph.twoCoreVertices) :
    Function.Injective (vertexToLabel F x) := by
  classical
  intro v w h
  induction v using Quotient.inductionOn with
  | h f =>
      induction w using Quotient.inductionOn with
      | h g =>
          change vertexLabel F x f = vertexLabel F x g at h
          by_cases hf : ownVertex F f.val ∈ component F x
          · by_cases hg : ownVertex F g.val ∈ component F x
            · have hv : ownVertex F f.val = ownVertex F g.val := by
                simpa only [vertexLabel, dif_pos hf, dif_pos hg,
                  Sum.inl.injEq, Subtype.mk.injEq] using h
              exact Quotient.sound (lift_vertex_relation F x hf hg (Quotient.exact hv))
            · simp only [vertexLabel, dif_pos hf, dif_neg hg, Sum.inl_ne_inr] at h
          · by_cases hg : ownVertex F g.val ∈ component F x
            · simp only [vertexLabel, dif_neg hf, dif_pos hg, Sum.inr_ne_inl] at h
            · have heq := Quotient.exact (outside_halfedge_eq F hconn hcore x hx f g hf hg)
              change f.val = g.val ∨ F.map.r2 f.val = g.val at heq
              apply Quotient.sound
              rcases heq with heq | heq
              · have hfg : f = g := Subtype.ext heq
                rw [hfg]
              · have hfg : (map F x).r2 f = g := Subtype.ext heq
                simpa only [hfg] using (map F x).vertex_r2 f

theorem vertexToLabel_surjective (F : FiniteOrientedRibbon)
    (hconn : F.graph.Connected) (hcore : F.graph.twoCoreVertices.Nonempty)
    (x : F.graph.Vertex) (hx : x ∉ F.graph.twoCoreVertices) :
    Function.Surjective (vertexToLabel F x) := by
  classical
  intro v
  rcases v with v | u
  · obtain ⟨f, hf⟩ := Quotient.exists_rep v.val
    have hfV : ownVertex F f = v.val := hf
    have hfS : ownVertex F f ∈ component F x := by
      rw [hfV]
      exact v.property
    let q : Flag F x := ⟨f, Or.inl hfS⟩
    refine ⟨Quotient.mk (map F x).vertexSetoid q, ?_⟩
    change (if h : ownVertex F f ∈ component F x then
      Sum.inl ⟨ownVertex F f, h⟩ else Sum.inr PUnit.unit) = Sum.inl v
    rw [dif_pos hfS]
    exact congrArg Sum.inl (Subtype.ext hfV)
  · cases u
    refine ⟨Quotient.mk (map F x).vertexSetoid (rootFlag F hconn hcore x hx), ?_⟩
    change vertexLabel F x (rootFlag F hconn hcore x hx) = Sum.inr PUnit.unit
    simp only [vertexLabel, dif_neg (rootFlag_not_mem F hconn hcore x hx)]

/-- The cut vertex quotient consists of all original component vertices and
one new root, with no identification of distinct original vertices. -/
def vertexEquiv (F : FiniteOrientedRibbon) (hconn : F.graph.Connected)
    (hcore : F.graph.twoCoreVertices.Nonempty) (x : F.graph.Vertex)
    (hx : x ∉ F.graph.twoCoreVertices) :
    (map F x).Vertex ≃ ({v : F.graph.Vertex // v ∈ component F x} ⊕ PUnit.{1}) :=
  Equiv.ofBijective (vertexToLabel F x)
    ⟨vertexToLabel_injective F hconn hcore x hx,
      vertexToLabel_surjective F hconn hcore x hx⟩

def TouchingDart (F : FiniteOrientedRibbon) (x : F.graph.Vertex) (d : F.graph.Dart) : Prop :=
  F.graph.vertex d ∈ component F x ∨
    F.graph.vertex (F.graph.edgeFlip d) ∈ component F x

abbrev Dart (F : FiniteOrientedRibbon) (x : F.graph.Vertex) :=
  {d : F.graph.Dart // TouchingDart F x d}

instance dartFintype (F : FiniteOrientedRibbon) (x : F.graph.Vertex) :
    Fintype (Dart F x) := Fintype.ofFinite _

theorem touching_flip (F : FiniteOrientedRibbon) (x : F.graph.Vertex) {d : F.graph.Dart}
    (hd : TouchingDart F x d) : TouchingDart F x (F.graph.edgeFlip d) := by
  simpa only [TouchingDart, F.graph.edgeFlip_edgeFlip, or_comm] using hd

/-- The original incidences of the attached component, with the core end
represented by a separate root vertex. -/
def incidenceGraph (F : FiniteOrientedRibbon) (x : F.graph.Vertex) : FiniteMultigraph where
  Vertex := VertexLabel F x
  Dart := Dart F x
  vertexFintype := inferInstance
  dartFintype := inferInstance
  vertexDecidableEq := Classical.decEq _
  dartDecidableEq := Classical.decEq _
  edgeFlip :=
    { toFun := fun d => ⟨F.graph.edgeFlip d.val, touching_flip F x d.property⟩
      invFun := fun d => ⟨F.graph.edgeFlip d.val, touching_flip F x d.property⟩
      left_inv := fun d => Subtype.ext (F.graph.involutive d.val)
      right_inv := fun d => Subtype.ext (F.graph.involutive d.val) }
  involutive := fun d => Subtype.ext (F.graph.involutive d.val)
  fixedpointfree := fun d h => F.graph.fixedpointfree d.val (congrArg Subtype.val h)
  vertex := fun d => if h : F.graph.vertex d.val ∈ component F x then
    Sum.inl ⟨F.graph.vertex d.val, h⟩ else Sum.inr PUnit.unit

theorem incidenceGraph_vertex_of_mem (F : FiniteOrientedRibbon) (x : F.graph.Vertex)
    (d : Dart F x) (hd : F.graph.vertex d.val ∈ component F x) :
    (incidenceGraph F x).vertex d = Sum.inl ⟨F.graph.vertex d.val, hd⟩ := by
  simp only [incidenceGraph, dif_pos hd]

theorem incidenceGraph_vertex_of_not_mem (F : FiniteOrientedRibbon) (x : F.graph.Vertex)
    (d : Dart F x) (hd : F.graph.vertex d.val ∉ component F x) :
    (incidenceGraph F x).vertex d = Sum.inr PUnit.unit := by
  simp only [incidenceGraph, dif_neg hd]

def halfedgeToDart (F : FiniteOrientedRibbon) (x : F.graph.Vertex) :
    (map F x).Halfedge → (incidenceGraph F x).Dart :=
  Quotient.lift (fun f => ⟨ownDart F f.val, f.property⟩) (by
    intro f g h
    apply Subtype.ext
    change f = g ∨ (map F x).r2 f = g at h
    apply Quotient.sound
    change f.val = g.val ∨ F.map.r2 f.val = g.val
    rcases h with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h))

theorem halfedgeToDart_injective (F : FiniteOrientedRibbon) (x : F.graph.Vertex) :
    Function.Injective (halfedgeToDart F x) := by
  intro d e h
  induction d using Quotient.inductionOn with
  | h f =>
      induction e using Quotient.inductionOn with
      | h g =>
          have hv : ownDart F f.val = ownDart F g.val := congrArg Subtype.val h
          have hr := Quotient.exact hv
          change f.val = g.val ∨ F.map.r2 f.val = g.val at hr
          apply Quotient.sound
          change f = g ∨ (map F x).r2 f = g
          rcases hr with hr | hr
          · exact Or.inl (Subtype.ext hr)
          · exact Or.inr (Subtype.ext hr)

theorem halfedgeToDart_surjective (F : FiniteOrientedRibbon) (x : F.graph.Vertex) :
    Function.Surjective (halfedgeToDart F x) := by
  intro d
  obtain ⟨f, hf⟩ := Quotient.exists_rep d.val
  have hAlive : AliveS F x f := by
    have h := d.property
    rw [← hf] at h
    exact h
  refine ⟨Quotient.mk (map F x).halfedgeSetoid (⟨f, hAlive⟩ : Flag F x), ?_⟩
  exact Subtype.ext hf

def halfedgeEquiv (F : FiniteOrientedRibbon) (x : F.graph.Vertex) :
    (map F x).Halfedge ≃ (incidenceGraph F x).Dart :=
  Equiv.ofBijective (halfedgeToDart F x)
    ⟨halfedgeToDart_injective F x, halfedgeToDart_surjective F x⟩

/-- The cut flag graph uses exactly the original retained incidences. -/
def incidenceEquiv (F : FiniteOrientedRibbon) (hconn : F.graph.Connected)
    (hcore : F.graph.twoCoreVertices.Nonempty) (x : F.graph.Vertex)
    (hx : x ∉ F.graph.twoCoreVertices) :
    FiniteMultigraph.IncidenceEquiv (map F x).toMultigraph (incidenceGraph F x) where
  vertices := vertexEquiv F hconn hcore x hx
  darts := halfedgeEquiv F x
  vertex_commutes d := by
    induction d using Quotient.inductionOn with
    | h f =>
        change vertexLabel F x f =
          (incidenceGraph F x).vertex (⟨ownDart F f.val, f.property⟩ : Dart F x)
        classical
        by_cases hf : ownVertex F f.val ∈ component F x
        · rw [incidenceGraph_vertex_of_mem F x
            (⟨ownDart F f.val, f.property⟩ : Dart F x) hf]
          simp only [vertexLabel, dif_pos hf]
          rfl
        · rw [incidenceGraph_vertex_of_not_mem F x
            (⟨ownDart F f.val, f.property⟩ : Dart F x) hf]
          simp only [vertexLabel, dif_neg hf]
  flip_commutes d := by
    induction d using Quotient.inductionOn with
    | h f => exact Subtype.ext rfl

def edgeToOld (F : FiniteOrientedRibbon) (x : F.graph.Vertex) :
    (incidenceGraph F x).Edge → F.graph.Edge :=
  Quotient.lift (fun d => F.graph.edge d.val) (by
    intro d e h
    change d = e ∨ (incidenceGraph F x).edgeFlip d = e at h
    rcases h with rfl | rfl
    · rfl
    · exact (F.graph.edge_flip d.val).symm)

theorem edgeToOld_injective (F : FiniteOrientedRibbon) (x : F.graph.Vertex) :
    Function.Injective (edgeToOld F x) := by
  intro e f
  induction e using Quotient.inductionOn with
  | h d =>
      induction f using Quotient.inductionOn with
      | h q =>
          intro heq
          change F.graph.edge d.val = F.graph.edge q.val at heq
          apply ((incidenceGraph F x).edge_eq_iff d q).mpr
          rcases (F.graph.edge_eq_iff d.val q.val).mp heq with heq | heq
          · exact Or.inl (Subtype.ext heq)
          · exact Or.inr (Subtype.ext heq)

private theorem dart_eq_root_of_outward (F : FiniteOrientedRibbon)
    (hconn : F.graph.Connected) (hcore : F.graph.twoCoreVertices.Nonempty)
    (x : F.graph.Vertex) (hx : x ∉ F.graph.twoCoreVertices) (d : F.graph.Dart)
    (hd : F.graph.vertex d ∈ component F x)
    (hf : F.graph.vertex (F.graph.edgeFlip d) ∉ component F x) :
    d = F.graph.outsideCoreRootDart hconn hcore x hx := by
  apply F.graph.outsideCoreRootDart_unique hconn hcore x hx d hd
  classical
  by_contra hn
  exact hf (F.graph.outsideCoreComponent_no_crossing d hd hn)

theorem edgeToOld_mem_or_root (F : FiniteOrientedRibbon)
    (hconn : F.graph.Connected) (hcore : F.graph.twoCoreVertices.Nonempty)
    (x : F.graph.Vertex) (hx : x ∉ F.graph.twoCoreVertices)
    (e : (incidenceGraph F x).Edge) :
    edgeToOld F x e ∈ F.graph.inducedRetainedEdges (component F x) ∨
      edgeToOld F x e = F.graph.edge (F.graph.outsideCoreRootDart hconn hcore x hx) := by
  classical
  induction e using Quotient.inductionOn with
  | h d =>
      change F.graph.edge d.val ∈ F.graph.inducedRetainedEdges (component F x) ∨ _
      by_cases hs : F.graph.vertex d.val ∈ component F x
      · by_cases ht : F.graph.vertex (F.graph.edgeFlip d.val) ∈ component F x
        · exact Or.inl ((F.graph.mem_inducedRetainedEdges_edge _ _).mpr ⟨hs, ht⟩)
        · exact Or.inr (congrArg F.graph.edge
            (dart_eq_root_of_outward F hconn hcore x hx d.val hs ht))
      · have ht : F.graph.vertex (F.graph.edgeFlip d.val) ∈ component F x :=
          d.property.resolve_left hs
        have hr := dart_eq_root_of_outward F hconn hcore x hx (F.graph.edgeFlip d.val) ht
          (by simpa only [F.graph.edgeFlip_edgeFlip] using hs)
        exact Or.inr ((F.graph.edge_flip d.val).symm.trans (congrArg F.graph.edge hr))

theorem root_edge_not_internal (F : FiniteOrientedRibbon)
    (hconn : F.graph.Connected) (hcore : F.graph.twoCoreVertices.Nonempty)
    (x : F.graph.Vertex) (hx : x ∉ F.graph.twoCoreVertices) :
    F.graph.edge (F.graph.outsideCoreRootDart hconn hcore x hx) ∉
      F.graph.inducedRetainedEdges (component F x) := by
  intro he
  have hends := (F.graph.mem_inducedRetainedEdges_edge _ _).mp he
  exact F.graph.outsideCoreComponent_not_mem_core hends.2
    (F.graph.outsideCoreRootDart_target hconn hcore x hx)

def oldEdgeSet (F : FiniteOrientedRibbon) (hconn : F.graph.Connected)
    (hcore : F.graph.twoCoreVertices.Nonempty) (x : F.graph.Vertex)
    (hx : x ∉ F.graph.twoCoreVertices) : Finset F.graph.Edge :=
  insert (F.graph.edge (F.graph.outsideCoreRootDart hconn hcore x hx))
    (F.graph.inducedRetainedEdges (component F x))

def edgeToOldEquiv (F : FiniteOrientedRibbon) (hconn : F.graph.Connected)
    (hcore : F.graph.twoCoreVertices.Nonempty) (x : F.graph.Vertex)
    (hx : x ∉ F.graph.twoCoreVertices) :
    (incidenceGraph F x).Edge ≃ {e : F.graph.Edge // e ∈ oldEdgeSet F hconn hcore x hx} :=
  Equiv.ofBijective (fun e => ⟨edgeToOld F x e, by
    rcases edgeToOld_mem_or_root F hconn hcore x hx e with h | h
    · exact Finset.mem_insert_of_mem h
    · exact Finset.mem_insert.mpr (Or.inl h)⟩) (by
    constructor
    · intro e f h
      exact edgeToOld_injective F x (congrArg Subtype.val h)
    · intro e
      rcases Finset.mem_insert.mp e.property with hroot | hinternal
      · let d : (incidenceGraph F x).Dart :=
          ⟨F.graph.outsideCoreRootDart hconn hcore x hx,
            Or.inl (F.graph.outsideCoreRootDart_source hconn hcore x hx)⟩
        refine ⟨(incidenceGraph F x).edge d, ?_⟩
        apply Subtype.ext
        exact hroot.symm
      · obtain ⟨d, hd⟩ := Quotient.exists_rep e.val
        have hends := hinternal
        rw [← hd] at hends
        have hsource := ((F.graph.mem_inducedRetainedEdges_edge _ d).mp hends).1
        let q : (incidenceGraph F x).Dart := ⟨d, Or.inl hsource⟩
        exact ⟨(incidenceGraph F x).edge q, Subtype.ext hd⟩)

def insertedEdgeSumEquiv (F : FiniteOrientedRibbon) (hconn : F.graph.Connected)
    (hcore : F.graph.twoCoreVertices.Nonempty) (x : F.graph.Vertex)
    (hx : x ∉ F.graph.twoCoreVertices) :
    {e : F.graph.Edge // e ∈ oldEdgeSet F hconn hcore x hx} ≃
      ({e : F.graph.Edge // e ∈ F.graph.inducedRetainedEdges (component F x)} ⊕ PUnit.{1}) where
  toFun e := if h : e.val ∈ F.graph.inducedRetainedEdges (component F x) then
    Sum.inl ⟨e.val, h⟩ else Sum.inr PUnit.unit
  invFun v := match v with
    | Sum.inl e => ⟨e.val, Finset.mem_insert_of_mem e.property⟩
    | Sum.inr _ => ⟨F.graph.edge (F.graph.outsideCoreRootDart hconn hcore x hx),
        Finset.mem_insert_self _ _⟩
  left_inv e := by
    classical
    by_cases he : e.val ∈ F.graph.inducedRetainedEdges (component F x)
    · simp only [dif_pos he]
    · simp only [dif_neg he]
      apply Subtype.ext
      exact ((Finset.mem_insert.mp e.property).resolve_right he).symm
  right_inv v := by
    classical
    rcases v with e | u
    · simp only [dif_pos e.property]
    · cases u
      simp only [dif_neg (root_edge_not_internal F hconn hcore x hx)]

private def edgeMapOfIncidence {G H : FiniteMultigraph}
    (e : FiniteMultigraph.IncidenceEquiv G H) : G.Edge → H.Edge :=
  Quotient.lift (fun d => H.edge (e.darts d)) (by
    intro d q h
    change d = q ∨ G.edgeFlip d = q at h
    rcases h with rfl | rfl
    · rfl
    · rw [e.flip_commutes, H.edge_flip])

private def edgeEquivOfIncidence {G H : FiniteMultigraph}
    (e : FiniteMultigraph.IncidenceEquiv G H) : G.Edge ≃ H.Edge :=
  Equiv.ofBijective (edgeMapOfIncidence e) (by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with
      | h d =>
          induction b using Quotient.inductionOn with
          | h q =>
              intro h
              change H.edge (e.darts d) = H.edge (e.darts q) at h
              apply (G.edge_eq_iff d q).mpr
              rcases (H.edge_eq_iff (e.darts d) (e.darts q)).mp h with h | h
              · exact Or.inl (e.darts.injective h)
              · exact Or.inr (e.darts.injective (h.trans (e.flip_commutes q).symm))
    · intro a
      induction a using Quotient.inductionOn with
      | h d =>
          refine ⟨G.edge (e.darts.symm d), ?_⟩
          change H.edge (e.darts (e.darts.symm d)) = H.edge d
          rw [e.darts.apply_symm_apply])

/-- Actual cut edge orbits consist of the original internal edge orbits
and the single original attachment edge. Parallel edges are never collapsed. -/
def edgeEquiv (F : FiniteOrientedRibbon) (hconn : F.graph.Connected)
    (hcore : F.graph.twoCoreVertices.Nonempty) (x : F.graph.Vertex)
    (hx : x ∉ F.graph.twoCoreVertices) :
    (map F x).toMultigraph.Edge ≃ ((F.graph.inducedGraph (component F x)).Edge ⊕ PUnit.{1}) :=
  (edgeEquivOfIncidence (incidenceEquiv F hconn hcore x hx)).trans
    ((edgeToOldEquiv F hconn hcore x hx).trans
      ((insertedEdgeSumEquiv F hconn hcore x hx).trans
        (Equiv.sumCongr (F.graph.inducedEdgeEquiv (component F x)).symm (Equiv.refl PUnit.{1}))))

theorem vertexCard (F : FiniteOrientedRibbon) (hconn : F.graph.Connected)
    (hcore : F.graph.twoCoreVertices.Nonempty) (x : F.graph.Vertex)
    (hx : x ∉ F.graph.twoCoreVertices) :
    Fintype.card (map F x).toMultigraph.Vertex = (component F x).card + 1 := by
  classical
  have hcard := @Fintype.card_congr (map F x).toMultigraph.Vertex (VertexLabel F x)
    (map F x).toMultigraph.vertexFintype inferInstance (vertexEquiv F hconn hcore x hx)
  exact hcard.trans (by
    simp only [VertexLabel, Fintype.card_sum, Fintype.card_punit, Fintype.card_coe])

theorem edgeCount (F : FiniteOrientedRibbon) (hconn : F.graph.Connected)
    (hcore : F.graph.twoCoreVertices.Nonempty) (x : F.graph.Vertex)
    (hx : x ∉ F.graph.twoCoreVertices) :
    (map F x).toMultigraph.edgeCount = (F.graph.inducedGraph (component F x)).edgeCount + 1 := by
  classical
  unfold FiniteMultigraph.edgeCount
  rw [Fintype.card_congr (edgeEquiv F hconn hcore x hx)]
  simp

theorem defect (F : FiniteOrientedRibbon) (hconn : F.graph.Connected)
    (hcore : F.graph.twoCoreVertices.Nonempty) (x : F.graph.Vertex)
    (hx : x ∉ F.graph.twoCoreVertices) : (map F x).toMultigraph.defect = -1 := by
  have htree := F.graph.outsideCoreComponent_edgeCard_add_one hx
  change (F.graph.inducedRetainedEdges (component F x)).card + 1 =
    (component F x).card at htree
  unfold FiniteMultigraph.defect
  rw [edgeCount F hconn hcore x hx, vertexCard F hconn hcore x hx,
    F.graph.inducedGraph_edgeCount]
  omega

private theorem graph_reachable_symm (G : FiniteMultigraph) {u v : G.Vertex}
    (h : G.Reachable u v) : G.Reachable v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      rcases hstep with ⟨d, hdu, hdv⟩
      exact ih.head ⟨G.edgeFlip d, hdv, by simpa only [G.edgeFlip_edgeFlip] using hdu⟩

theorem incidenceGraph_reachable_inside (F : FiniteOrientedRibbon) (x : F.graph.Vertex)
    {u v : F.graph.Vertex} (hu : u ∈ component F x) (hv : v ∈ component F x)
    (hpath : F.graph.InducedReachable (component F x) u v) :
    (incidenceGraph F x).Reachable (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨v, hv⟩) := by
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b hua hab ih =>
      have ha := hab.1
      have hprefix := ih ha
      rcases hab with ⟨ha', d, hd, hdb⟩
      have hd' := (Finset.mem_filter.mp hd).2
      have hsource : F.graph.vertex d ∈ component F x := hd'.1.symm ▸ ha'
      let q : (incidenceGraph F x).Dart := ⟨d, Or.inl hsource⟩
      refine hprefix.tail ⟨q, ?_, ?_⟩
      · rw [incidenceGraph_vertex_of_mem F x q hsource]
        exact congrArg Sum.inl (Subtype.ext hd'.1)
      · rw [incidenceGraph_vertex_of_mem F x ((incidenceGraph F x).edgeFlip q) hd'.2]
        exact congrArg Sum.inl (Subtype.ext hdb)

theorem incidenceGraph_connected (F : FiniteOrientedRibbon) (hconn : F.graph.Connected)
    (hcore : F.graph.twoCoreVertices.Nonempty) (x : F.graph.Vertex)
    (hx : x ∉ F.graph.twoCoreVertices) : (incidenceGraph F x).Connected := by
  let d := F.graph.outsideCoreRootDart hconn hcore x hx
  have hd : F.graph.vertex d ∈ component F x :=
    F.graph.outsideCoreRootDart_source hconn hcore x hx
  have ht : F.graph.vertex (F.graph.edgeFlip d) ∉ component F x := by
    intro h
    exact F.graph.outsideCoreComponent_not_mem_core h
      (F.graph.outsideCoreRootDart_target hconn hcore x hx)
  let q : (incidenceGraph F x).Dart := ⟨d, Or.inl hd⟩
  have hroot : (incidenceGraph F x).Reachable (Sum.inr PUnit.unit) (Sum.inl ⟨_, hd⟩) := by
    apply Relation.ReflTransGen.single
    refine ⟨(incidenceGraph F x).edgeFlip q, ?_, ?_⟩
    · exact incidenceGraph_vertex_of_not_mem F x _ ht
    · rw [(incidenceGraph F x).edgeFlip_edgeFlip]
      exact incidenceGraph_vertex_of_mem F x q hd
  have hfromroot : ∀ v : (incidenceGraph F x).Vertex,
      (incidenceGraph F x).Reachable (Sum.inr PUnit.unit) v := by
    intro v
    rcases v with v | u
    · exact hroot.trans (incidenceGraph_reachable_inside F x hd v.property
        ((F.graph.outsideCoreComponent_isInducedConnected hx).2 _ hd _ v.property))
    · cases u
      exact Relation.ReflTransGen.refl
  refine ⟨⟨Sum.inr PUnit.unit⟩, ?_⟩
  intro u v
  exact (graph_reachable_symm _ (hfromroot u)).trans (hfromroot v)

theorem connected (F : FiniteOrientedRibbon) (hconn : F.graph.Connected)
    (hcore : F.graph.twoCoreVertices.Nonempty) (x : F.graph.Vertex)
    (hx : x ∉ F.graph.twoCoreVertices) : (map F x).toMultigraph.Connected :=
  (incidenceEquiv F hconn hcore x hx).symm.connected_map
    (incidenceGraph_connected F hconn hcore x hx)

theorem ribbon_connected {F H : FiniteOrientedRibbon} {t : RibbonPruningTransport F H}
    {e : FiniteMultigraph.IncidenceEquiv H.graph
      (F.graph.inducedGraph F.graph.twoCoreVertices)}
    (hNatural : t.IncidenceNaturality F.graph
      (FiniteMultigraph.IncidenceEquiv.induced_univ F.graph) e)
    (hOrientation : t.DeletedStripOrientation) (hconn : F.graph.Connected)
    (hcore : F.graph.twoCoreVertices.Nonempty) (x : F.graph.Vertex)
    (hx : x ∉ F.graph.twoCoreVertices) : (ribbon hNatural hOrientation x).graph.Connected :=
  connected F hconn hcore x hx

theorem ribbon_defect {F H : FiniteOrientedRibbon} {t : RibbonPruningTransport F H}
    {e : FiniteMultigraph.IncidenceEquiv H.graph
      (F.graph.inducedGraph F.graph.twoCoreVertices)}
    (hNatural : t.IncidenceNaturality F.graph
      (FiniteMultigraph.IncidenceEquiv.induced_univ F.graph) e)
    (hOrientation : t.DeletedStripOrientation) (hconn : F.graph.Connected)
    (hcore : F.graph.twoCoreVertices.Nonempty) (x : F.graph.Vertex)
    (hx : x ∉ F.graph.twoCoreVertices) : (ribbon hNatural hOrientation x).graph.defect = -1 :=
  defect F hconn hcore x hx

/-- The inherited oriented cut is an actual one-face ribbon tree. -/
theorem ribbon_faceCard {F H : FiniteOrientedRibbon} {t : RibbonPruningTransport F H}
    {e : FiniteMultigraph.IncidenceEquiv H.graph
      (F.graph.inducedGraph F.graph.twoCoreVertices)}
    (hNatural : t.IncidenceNaturality F.graph
      (FiniteMultigraph.IncidenceEquiv.induced_univ F.graph) e)
    (hOrientation : t.DeletedStripOrientation) (hconn : F.graph.Connected)
    (hcore : F.graph.twoCoreVertices.Nonempty) (x : F.graph.Vertex)
    (hx : x ∉ F.graph.twoCoreVertices) : Nat.card (ribbon hNatural hOrientation x).map.Face = 1 :=
  (ribbon hNatural hOrientation x).tree_faceCard
    (ribbon_connected hNatural hOrientation hconn hcore x hx)
    (ribbon_defect hNatural hOrientation hconn hcore x hx)

end
end GinibreProducts.Ribbon.AttachedTreeFlagMap
