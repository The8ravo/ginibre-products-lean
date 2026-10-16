import GinibreProducts.Ribbon.Core

/-! The complement of the canonical two-core is an actual incidence forest.
Its connected components are defined by induced reachability. In a connected
graph with nonempty core each component has one, and only one, dart directed
from that component into the core. Edge orbits and darts are never replaced
by the edges of the underlying simple graph. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FiniteMultigraph

variable (G : FiniteMultigraph)

theorem inducedAdjacent_mem_right {S : Finset G.Vertex} {x y : G.Vertex}
    (hxy : G.InducedAdjacent S x y) : y ∈ S := by
  rcases hxy with ⟨_, d, hd, hdy⟩
  have hd' := (Finset.mem_filter.mp hd).2
  simpa only [hdy] using hd'.2

theorem inducedReachable_mem {S : Finset G.Vertex} {x y : G.Vertex}
    (hx : x ∈ S) (hxy : G.InducedReachable S x y) : y ∈ S := by
  induction hxy with
  | refl => exact hx
  | tail _ hstep _ => exact G.inducedAdjacent_mem_right hstep

theorem inducedReachable_symm {S : Finset G.Vertex} {x y : G.Vertex}
    (hxy : G.InducedReachable S x y) : G.InducedReachable S y x := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.head (G.inducedAdjacent_symm hstep)

/-- A retained adjacency restricts to any set containing its two endpoints. -/
theorem inducedAdjacent_restrict {S T : Finset G.Vertex} {x y : G.Vertex}
    (hxy : G.InducedAdjacent S x y) (hx : x ∈ T) (hy : y ∈ T) :
    G.InducedAdjacent T x y := by
  rcases hxy with ⟨_, d, hd, hdy⟩
  have hd' := (Finset.mem_filter.mp hd).2
  refine ⟨hx, d, ?_, hdy⟩
  simp only [retainedHalfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hd'.1, hdy.symm ▸ hy⟩

/-- The component of `x` in the graph induced by `S`, with its original
vertex carrier. An `x` outside `S` gives the empty component. -/
noncomputable def inducedComponent (S : Finset G.Vertex) (x : G.Vertex) :
    Finset G.Vertex := by
  classical
  exact Finset.univ.filter fun y => y ∈ S ∧ G.InducedReachable S x y

@[simp] theorem mem_inducedComponent_iff (S : Finset G.Vertex) (x y : G.Vertex) :
    y ∈ G.inducedComponent S x ↔ y ∈ S ∧ G.InducedReachable S x y := by
  classical
  simp [inducedComponent]

theorem inducedComponent_subset (S : Finset G.Vertex) (x : G.Vertex) :
    G.inducedComponent S x ⊆ S := by
  intro y hy
  exact ((G.mem_inducedComponent_iff S x y).mp hy).1

theorem mem_inducedComponent_self {S : Finset G.Vertex} {x : G.Vertex}
    (hx : x ∈ S) : x ∈ G.inducedComponent S x := by
  exact (G.mem_inducedComponent_iff S x x).mpr ⟨hx, .refl⟩

theorem inducedReachable_component {S : Finset G.Vertex} {x y : G.Vertex}
    (hx : x ∈ S) (hxy : G.InducedReachable S x y) :
    G.InducedReachable (G.inducedComponent S x) x y := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b hxa hab ih =>
      have ha : a ∈ G.inducedComponent S x :=
        (G.mem_inducedComponent_iff S x a).mpr
          ⟨G.inducedReachable_mem hx hxa, hxa⟩
      have hb : b ∈ G.inducedComponent S x :=
        (G.mem_inducedComponent_iff S x b).mpr
          ⟨G.inducedAdjacent_mem_right hab, hxa.tail hab⟩
      exact ih.tail (G.inducedAdjacent_restrict hab ha hb)

theorem inducedComponent_isInducedConnected {S : Finset G.Vertex} {x : G.Vertex}
    (hx : x ∈ S) : G.IsInducedConnected (G.inducedComponent S x) := by
  refine ⟨⟨x, G.mem_inducedComponent_self hx⟩, ?_⟩
  intro y hy z hz
  have hxy := ((G.mem_inducedComponent_iff S x y).mp hy).2
  have hxz := ((G.mem_inducedComponent_iff S x z).mp hz).2
  exact (G.inducedReachable_symm (G.inducedReachable_component hx hxy)).trans
    (G.inducedReachable_component hx hxz)

/-- An incidence whose two endpoints lie in `S` cannot leave a component
of the graph induced by `S`. -/
theorem inducedComponent_no_crossing {S : Finset G.Vertex} {x : G.Vertex}
    (d : G.Dart) (hd : G.vertex d ∈ G.inducedComponent S x)
    (hf : G.vertex (G.edgeFlip d) ∈ S) :
    G.vertex (G.edgeFlip d) ∈ G.inducedComponent S x := by
  have hsource := (G.mem_inducedComponent_iff S x (G.vertex d)).mp hd
  apply (G.mem_inducedComponent_iff S x (G.vertex (G.edgeFlip d))).mpr
  refine ⟨hf, hsource.2.tail ?_⟩
  refine ⟨hsource.1, d, ?_, rfl⟩
  simp [retainedHalfEdgesAt, hf]

theorem inducedComponent_eq_of_mem {S : Finset G.Vertex} {x y : G.Vertex}
    (hx : x ∈ S) (hy : y ∈ G.inducedComponent S x) :
    G.inducedComponent S y = G.inducedComponent S x := by
  have hxy := (G.mem_inducedComponent_iff S x y).mp hy
  apply Finset.ext
  intro z
  rw [G.mem_inducedComponent_iff, G.mem_inducedComponent_iff]
  constructor
  · rintro ⟨hz, hyz⟩
    exact ⟨hz, hxy.2.trans hyz⟩
  · rintro ⟨hz, hxz⟩
    exact ⟨hz, (G.inducedReachable_symm hxy.2).trans hxz⟩

namespace LowDegreeReduction

/-- Restrict a legal deletion sequence to any induced vertex set. A deletion
outside that set is skipped, and a deletion inside it still has degree below
two because restriction can only decrease the retained degree. -/
theorem inter {S T : Finset G.Vertex} (red : G.LowDegreeReduction S T)
    (U : Finset G.Vertex) : G.LowDegreeReduction (S ∩ U) (T ∩ U) := by
  induction red with
  | refl S => exact .refl (S ∩ U)
  | @delete S T v hv hlow tail ih =>
      by_cases hvU : v ∈ U
      · have hmem : v ∈ S ∩ U := Finset.mem_inter.mpr ⟨hv, hvU⟩
        have hlow' : G.retainedDegree (S ∩ U) v < 2 :=
          lt_of_le_of_lt (G.retainedDegree_mono Finset.inter_subset_left v) hlow
        have heq : G.deleteVertex (S ∩ U) v = G.deleteVertex S v ∩ U := by
          ext w
          simp [deleteVertex, and_assoc]
        exact .delete v hmem hlow' (heq.symm ▸ ih)
      · have heq : G.deleteVertex S v ∩ U = S ∩ U := by
          ext w
          simp only [deleteVertex, Finset.mem_inter, Finset.mem_erase]
          constructor
          · exact fun h => ⟨h.1.2, h.2⟩
          · intro h
            exact ⟨⟨fun hw => hvU (hw ▸ h.2), h.1⟩, h.2⟩
        simpa only [heq] using ih

end LowDegreeReduction

theorem intersect_lowDegreeReduction {S T : Finset G.Vertex}
    (red : G.LowDegreeReduction S T) (U : Finset G.Vertex) :
    G.LowDegreeReduction (S ∩ U) (T ∩ U) := LowDegreeReduction.inter G red U

/-- The actual reachability component of a vertex in the complement of the
canonical two-core. -/
noncomputable def outsideCoreComponent (x : G.Vertex) : Finset G.Vertex :=
  G.inducedComponent (Finset.univ \ G.twoCoreVertices) x

@[simp] theorem mem_outsideCoreComponent_iff (x y : G.Vertex) :
    y ∈ G.outsideCoreComponent x ↔ y ∉ G.twoCoreVertices ∧
      G.InducedReachable (Finset.univ \ G.twoCoreVertices) x y := by
  classical
  simp [outsideCoreComponent]

theorem outsideCoreComponent_mem_self {x : G.Vertex}
    (hx : x ∉ G.twoCoreVertices) : x ∈ G.outsideCoreComponent x := by
  exact (G.mem_outsideCoreComponent_iff x x).mpr ⟨hx, .refl⟩

theorem outsideCoreComponent_not_mem_core {x y : G.Vertex}
    (hy : y ∈ G.outsideCoreComponent x) : y ∉ G.twoCoreVertices :=
  ((G.mem_outsideCoreComponent_iff x y).mp hy).1

theorem outsideCoreComponent_disjoint_core (x : G.Vertex) :
    Disjoint (G.outsideCoreComponent x) G.twoCoreVertices := by
  exact Finset.disjoint_left.mpr fun _ hy hc =>
    G.outsideCoreComponent_not_mem_core hy hc

theorem outsideCoreComponent_isInducedConnected {x : G.Vertex}
    (hx : x ∉ G.twoCoreVertices) :
    G.IsInducedConnected (G.outsideCoreComponent x) := by
  apply G.inducedComponent_isInducedConnected
  simp [hx]

theorem outsideCoreComponent_no_crossing {x : G.Vertex} (d : G.Dart)
    (hd : G.vertex d ∈ G.outsideCoreComponent x)
    (hf : G.vertex (G.edgeFlip d) ∉ G.twoCoreVertices) :
    G.vertex (G.edgeFlip d) ∈ G.outsideCoreComponent x := by
  exact G.inducedComponent_no_crossing d hd (by simp [hf])

theorem outsideCoreComponent_eq_of_mem {x y : G.Vertex}
    (hx : x ∉ G.twoCoreVertices) (hy : y ∈ G.outsideCoreComponent x) :
    G.outsideCoreComponent y = G.outsideCoreComponent x := by
  apply G.inducedComponent_eq_of_mem (by simp [hx]) hy

/-- Restricting the canonical pruning sequence removes the whole component
outside the core. No acyclicity assumption is supplied. -/
theorem outsideCoreComponent_reduction (x : G.Vertex) :
    G.LowDegreeReduction (G.outsideCoreComponent x) ∅ := by
  have hred := LowDegreeReduction.inter G G.exists_reduction_to_twoCore
    (G.outsideCoreComponent x)
  have heq : G.twoCoreVertices ∩ G.outsideCoreComponent x = ∅ := by
    exact Finset.disjoint_iff_inter_eq_empty.mp
      (G.outsideCoreComponent_disjoint_core x).symm
  simpa only [Finset.univ_inter, heq] using hred

/-- Every nonempty complement component has exactly one fewer actual edge
orbit than vertices. This includes the exclusion of loops and parallel cycles. -/
theorem outsideCoreComponent_edgeCard_add_one {x : G.Vertex}
    (hx : x ∉ G.twoCoreVertices) :
    (G.inducedRetainedEdges (G.outsideCoreComponent x)).card + 1 =
      (G.outsideCoreComponent x).card := by
  have hc := G.outsideCoreComponent_isInducedConnected hx
  have hlt := LowDegreeReduction.edges_lt_vertices_of_connected_empty G
    (G.outsideCoreComponent_reduction x) hc rfl
  have hle := (G.inducedGraph (G.outsideCoreComponent x)).vertexCard_le_edgeCount_add_one
    (G.inducedGraph_connected _ hc)
  rw [G.inducedGraph_vertexCard, G.inducedGraph_edgeCount] at hle
  omega

theorem outsideCoreComponent_defect {x : G.Vertex}
    (hx : x ∉ G.twoCoreVertices) :
    (G.inducedGraph (G.outsideCoreComponent x)).defect = -1 := by
  have h := G.outsideCoreComponent_edgeCard_add_one hx
  unfold defect
  rw [G.inducedGraph_edgeCount, G.inducedGraph_vertexCard]
  omega

/-- Original darts directed from `S` to `T`. Distinct parallel crossings
remain different members of this finset. -/
noncomputable def crossingDarts (S T : Finset G.Vertex) : Finset G.Dart := by
  classical
  exact Finset.univ.filter fun d => G.vertex d ∈ S ∧ G.vertex (G.edgeFlip d) ∈ T

@[simp] theorem mem_crossingDarts_iff (S T : Finset G.Vertex) (d : G.Dart) :
    d ∈ G.crossingDarts S T ↔ G.vertex d ∈ S ∧ G.vertex (G.edgeFlip d) ∈ T := by
  classical
  simp [crossingDarts]

/-- For disjoint endpoint sets an edge has at most one dart directed from
the first set to the second. -/
theorem edge_injOn_crossingDarts {S T : Finset G.Vertex} (hst : Disjoint S T) :
    Set.InjOn G.edge (G.crossingDarts S T : Set G.Dart) := by
  intro d hd e he hde
  have hd' := (G.mem_crossingDarts_iff S T d).mp hd
  have he' := (G.mem_crossingDarts_iff S T e).mp he
  rcases (G.edge_eq_iff d e).mp hde with h | h
  · exact h
  · have hdT : G.vertex d ∈ T := by simpa only [h] using he'.2
    exact False.elim (Finset.disjoint_left.mp hst hd'.1 hdT)

theorem disjoint_inducedRetainedEdges {S T : Finset G.Vertex}
    (hst : Disjoint S T) :
    Disjoint (G.inducedRetainedEdges S) (G.inducedRetainedEdges T) := by
  classical
  apply Finset.disjoint_left.mpr
  intro e heS heT
  induction e using Quotient.inductionOn with
  | h d =>
      have hdS := (G.mem_inducedRetainedEdges_edge S d).mp heS
      have hdT := (G.mem_inducedRetainedEdges_edge T d).mp heT
      exact Finset.disjoint_left.mp hst hdS.1 hdT.1

/-- Internal edge orbits in two disjoint sets, together with all actual
crossing darts, inject into the edge orbits of their union. -/
theorem crossingDarts_card_add_edges_le {S T : Finset G.Vertex}
    (hst : Disjoint S T) :
    (G.crossingDarts S T).card + (G.inducedRetainedEdges S).card +
      (G.inducedRetainedEdges T).card ≤
        (G.inducedRetainedEdges (S ∪ T)).card := by
  classical
  let E := (G.crossingDarts S T).image G.edge
  have hdisA := G.disjoint_inducedRetainedEdges hst
  have hdisB : Disjoint (G.inducedRetainedEdges S ∪ G.inducedRetainedEdges T) E := by
    apply Finset.disjoint_left.mpr
    intro e he heE
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp heE
    have hd' := (G.mem_crossingDarts_iff S T d).mp hd
    rcases Finset.mem_union.mp he with heS | heT
    · have hs := (G.mem_inducedRetainedEdges_edge S d).mp heS
      exact Finset.disjoint_left.mp hst hs.2 hd'.2
    · have ht := (G.mem_inducedRetainedEdges_edge T d).mp heT
      exact Finset.disjoint_left.mp hst hd'.1 ht.1
  have hsub : (G.inducedRetainedEdges S ∪ G.inducedRetainedEdges T) ∪ E ⊆
      G.inducedRetainedEdges (S ∪ T) := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with heS | heT
      · exact G.inducedRetainedEdges_mono Finset.subset_union_left heS
      · exact G.inducedRetainedEdges_mono Finset.subset_union_right heT
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      have hd' := (G.mem_crossingDarts_iff S T d).mp hd
      exact (G.mem_inducedRetainedEdges_edge (S ∪ T) d).mpr
        ⟨Finset.mem_union_left T hd'.1, Finset.mem_union_right S hd'.2⟩
  have hcount := Finset.card_le_card hsub
  have hE : E.card = (G.crossingDarts S T).card :=
    Finset.card_image_of_injOn (G.edge_injOn_crossingDarts hst)
  rw [Finset.card_union_of_disjoint hdisB,
    Finset.card_union_of_disjoint hdisA, hE] at hcount
  omega

/-- The boundary of a complement component consists of actual darts directed
into the core, with no quotient by parallel edges. -/
noncomputable def outsideCoreAttachmentDarts (x : G.Vertex) : Finset G.Dart :=
  G.crossingDarts (G.outsideCoreComponent x) G.twoCoreVertices

@[simp] theorem mem_outsideCoreAttachmentDarts_iff (x : G.Vertex) (d : G.Dart) :
    d ∈ G.outsideCoreAttachmentDarts x ↔
      G.vertex d ∈ G.outsideCoreComponent x ∧
        G.vertex (G.edgeFlip d) ∈ G.twoCoreVertices := by
  exact G.mem_crossingDarts_iff _ _ _

/-- Maximality of the core and canonical pruning force each outside component
to have at most one incidence attachment to the core. -/
theorem outsideCoreComponent_attachment_card_le_one {x : G.Vertex}
    (hx : x ∉ G.twoCoreVertices) : (G.outsideCoreAttachmentDarts x).card ≤ 1 := by
  classical
  let S := G.outsideCoreComponent x
  let C := G.twoCoreVertices
  have hdis : Disjoint S C := G.outsideCoreComponent_disjoint_core x
  have hred := LowDegreeReduction.inter G G.exists_reduction_to_twoCore (S ∪ C)
  have hinter : G.twoCoreVertices ∩ (S ∪ C) = C :=
    Finset.inter_eq_left.mpr Finset.subset_union_right
  have hred' : G.LowDegreeReduction (S ∪ C) C := by
    simpa only [Finset.univ_inter, hinter] using hred
  have hupper := LowDegreeReduction.inducedRetainedEdges_card_add_result_le G hred'
  have hlower := G.crossingDarts_card_add_edges_le hdis
  have hvertices := Finset.card_union_of_disjoint hdis
  have htree := G.outsideCoreComponent_edgeCard_add_one hx
  change (G.crossingDarts S C).card ≤ 1
  change (G.inducedRetainedEdges S).card + 1 = S.card at htree
  omega

/-- Connectivity supplies an actual first incidence crossing from the chosen
outside component into the nonempty core. -/
theorem outsideCoreComponent_exists_attachment (hconn : G.Connected)
    (hcore : G.twoCoreVertices.Nonempty) {x : G.Vertex}
    (hx : x ∉ G.twoCoreVertices) :
    ∃ d : G.Dart, G.vertex d ∈ G.outsideCoreComponent x ∧
      G.vertex (G.edgeFlip d) ∈ G.twoCoreVertices := by
  obtain ⟨z, hz⟩ := hcore
  have hp := hconn.2 x z
  change Relation.ReflTransGen G.Adjacent x z at hp
  have htravel : z ∈ G.outsideCoreComponent x ∨
      ∃ d : G.Dart, G.vertex d ∈ G.outsideCoreComponent x ∧
        G.vertex (G.edgeFlip d) ∈ G.twoCoreVertices := by
    clear hz
    induction hp with
    | refl => exact Or.inl (G.outsideCoreComponent_mem_self hx)
    | @tail a b hxa hab ih =>
        rcases ih with ha | hfound
        · rcases hab with ⟨d, hda, hdb⟩
          have hd : G.vertex d ∈ G.outsideCoreComponent x := hda.symm ▸ ha
          by_cases hb : b ∈ G.twoCoreVertices
          · exact Or.inr ⟨d, hd, hdb.symm ▸ hb⟩
          · apply Or.inl
            have hf : G.vertex (G.edgeFlip d) ∉ G.twoCoreVertices := by
              simpa only [hdb] using hb
            simpa only [hdb] using G.outsideCoreComponent_no_crossing d hd hf
        · exact Or.inr hfound
  rcases htravel with hbad | hfound
  · exact False.elim (G.outsideCoreComponent_not_mem_core hbad hz)
  · exact hfound

theorem outsideCoreComponent_attachment_card_eq_one (hconn : G.Connected)
    (hcore : G.twoCoreVertices.Nonempty) {x : G.Vertex}
    (hx : x ∉ G.twoCoreVertices) : (G.outsideCoreAttachmentDarts x).card = 1 := by
  have hle := G.outsideCoreComponent_attachment_card_le_one hx
  obtain ⟨d, hd⟩ := G.outsideCoreComponent_exists_attachment hconn hcore hx
  have hpos : 0 < (G.outsideCoreAttachmentDarts x).card := by
    exact Finset.card_pos.mpr ⟨d, (G.mem_outsideCoreAttachmentDarts_iff x d).mpr hd⟩
  omega

/-- Every component outside a nonempty core of a connected multigraph has
exactly one actual dart directed into that core. -/
theorem outsideCoreComponent_unique_attachment (hconn : G.Connected)
    (hcore : G.twoCoreVertices.Nonempty) {x : G.Vertex}
    (hx : x ∉ G.twoCoreVertices) :
    ∃! d : G.Dart, G.vertex d ∈ G.outsideCoreComponent x ∧
      G.vertex (G.edgeFlip d) ∈ G.twoCoreVertices := by
  have hcard := G.outsideCoreComponent_attachment_card_eq_one hconn hcore hx
  have hu := Finset.card_eq_one_iff_existsUnique.mp hcard
  simpa only [G.mem_outsideCoreAttachmentDarts_iff] using hu

/-- The unique original incidence rooting a complement component at the core. -/
noncomputable def outsideCoreRootDart (hconn : G.Connected)
    (hcore : G.twoCoreVertices.Nonempty) (x : G.Vertex)
    (hx : x ∉ G.twoCoreVertices) : G.Dart :=
  Classical.choose (G.outsideCoreComponent_unique_attachment hconn hcore hx)

theorem outsideCoreRootDart_source (hconn : G.Connected)
    (hcore : G.twoCoreVertices.Nonempty) (x : G.Vertex)
    (hx : x ∉ G.twoCoreVertices) :
    G.vertex (G.outsideCoreRootDart hconn hcore x hx) ∈ G.outsideCoreComponent x :=
  (Classical.choose_spec
    (G.outsideCoreComponent_unique_attachment hconn hcore hx)).1.1

theorem outsideCoreRootDart_target (hconn : G.Connected)
    (hcore : G.twoCoreVertices.Nonempty) (x : G.Vertex)
    (hx : x ∉ G.twoCoreVertices) :
    G.vertex (G.edgeFlip (G.outsideCoreRootDart hconn hcore x hx)) ∈
      G.twoCoreVertices :=
  (Classical.choose_spec
    (G.outsideCoreComponent_unique_attachment hconn hcore hx)).1.2

theorem outsideCoreRootDart_unique (hconn : G.Connected)
    (hcore : G.twoCoreVertices.Nonempty) (x : G.Vertex)
    (hx : x ∉ G.twoCoreVertices) (d : G.Dart)
    (hd : G.vertex d ∈ G.outsideCoreComponent x)
    (hf : G.vertex (G.edgeFlip d) ∈ G.twoCoreVertices) :
    d = G.outsideCoreRootDart hconn hcore x hx :=
  (Classical.choose_spec
    (G.outsideCoreComponent_unique_attachment hconn hcore hx)).2 d ⟨hd, hf⟩

end GinibreProducts.Ribbon.FiniteMultigraph
