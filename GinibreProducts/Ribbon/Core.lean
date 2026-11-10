import GinibreProducts.Ribbon.Multigraph
import Mathlib.Tactic.Push

/-! The canonical two-core of an incidence multigraph is the greatest induced
vertex set of minimum degree two. Legal pruning terminates at it, independently
of deletion order. These assertions require no orientation or ribbon data. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
namespace FiniteMultigraph
variable (G : FiniteMultigraph)

/-- Half-edges incident to `v` whose opposite endpoint also lies in `S`. -/
def retainedHalfEdgesAt (S : Finset G.Vertex) (v : G.Vertex) :
    Finset G.Dart :=
  Finset.univ.filter fun h =>
    G.vertex h = v ∧ G.vertex (G.edgeFlip h) ∈ S

/-- Degree of `v` inside the vertex-induced multigraph on `S`. -/
def retainedDegree (S : Finset G.Vertex) (v : G.Vertex) : ℕ :=
  (G.retainedHalfEdgesAt S v).card

theorem retainedDegree_mono {S T : Finset G.Vertex} (hST : S ⊆ T)
    (v : G.Vertex) :
    G.retainedDegree S v ≤ G.retainedDegree T v := by
  unfold retainedDegree
  apply Finset.card_le_card
  intro h hh
  simp only [retainedHalfEdgesAt, Finset.mem_filter, Finset.mem_univ,
    true_and] at hh ⊢
  exact ⟨hh.1, hST hh.2⟩

/-- Every retained vertex has internal degree at least two. -/
def IsTwoClosed (S : Finset G.Vertex) : Prop :=
  ∀ v ∈ S, 2 ≤ G.retainedDegree S v

/-- The canonical two-core: the union of all two-closed vertex sets. -/
noncomputable def twoCoreVertices : Finset G.Vertex :=
  by
    classical
    exact Finset.univ.filter fun v =>
      ∃ S : Finset G.Vertex, G.IsTwoClosed S ∧ v ∈ S

theorem subset_twoCoreVertices {S : Finset G.Vertex}
    (hS : G.IsTwoClosed S) : S ⊆ G.twoCoreVertices := by
  intro v hv
  simpa [twoCoreVertices] using (show ∃ T : Finset G.Vertex, G.IsTwoClosed T ∧ v ∈ T from
    ⟨S, hS, hv⟩)

theorem mem_twoCoreVertices_iff (v : G.Vertex) :
    v ∈ G.twoCoreVertices ↔
      ∃ S : Finset G.Vertex, G.IsTwoClosed S ∧ v ∈ S := by
  simp [twoCoreVertices]

/-- The union of all two-closed sets is itself two-closed. -/
theorem twoCore_isTwoClosed : G.IsTwoClosed G.twoCoreVertices := by
  intro v hv
  rcases (G.mem_twoCoreVertices_iff v).mp hv with ⟨S, hS, hvS⟩
  exact (hS v hvS).trans
    (G.retainedDegree_mono (G.subset_twoCoreVertices hS) v)

/-- Delete one chosen vertex.  The degree hypothesis is stored by the
multi-step relation below. -/
def deleteVertex (S : Finset G.Vertex) (v : G.Vertex) : Finset G.Vertex :=
  S.erase v

/-- A finite sequence of deletions of vertices of current degree less than
two.  For the connected positive-cycle-rank graphs used in the manuscript,
the deleted vertices are leaves; the more general relation also removes an
isolated vertex if one occurs. -/
inductive LowDegreeReduction :
    Finset G.Vertex → Finset G.Vertex → Prop
  | refl (S : Finset G.Vertex) : LowDegreeReduction S S
  | delete {S T : Finset G.Vertex} (v : G.Vertex)
      (mem : v ∈ S) (low : G.retainedDegree S v < 2)
      (tail : LowDegreeReduction (G.deleteVertex S v) T) :
      LowDegreeReduction S T

namespace LowDegreeReduction

theorem result_subset {S T : Finset G.Vertex}
    (red : G.LowDegreeReduction S T) : T ⊆ S := by
  induction red with
  | refl S => exact Finset.Subset.rfl
  | delete v hv hlow tail ih => exact ih.trans (Finset.erase_subset _ _)

/-- Deleting a low-degree vertex never removes a vertex belonging to a
two-closed subset of the current graph. -/
theorem closed_subset_result {S T U : Finset G.Vertex}
    (red : G.LowDegreeReduction S T) (hU : G.IsTwoClosed U)
    (hUS : U ⊆ S) : U ⊆ T := by
  induction red generalizing U with
  | refl S => exact hUS
  | @delete S T v hv hlow tail ih =>
      apply ih hU
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, hUS hx⟩
      intro hxv
      exact (not_le_of_gt hlow) ((hU v (hxv ▸ hx)).trans (G.retainedDegree_mono hUS v))

end LowDegreeReduction

/-- Every complete low-degree deletion sequence ends at the canonical
two-core, independently of deletion order. -/
theorem terminal_reduction_eq_twoCore
    {T : Finset G.Vertex}
    (red : G.LowDegreeReduction Finset.univ T)
    (terminal : G.IsTwoClosed T) :
    T = G.twoCoreVertices := by
  exact Finset.Subset.antisymm (G.subset_twoCoreVertices terminal)
    (red.closed_subset_result G G.twoCore_isTwoClosed (Finset.subset_univ _))

/-- Starting from any retained vertex set, repeatedly deleting a vertex of
current retained degree below two terminates at a two-closed set. -/
theorem exists_terminal_reduction_from (S : Finset G.Vertex) :
    ∃ T : Finset G.Vertex,
      G.LowDegreeReduction S T ∧ G.IsTwoClosed T := by
  classical
  by_cases hclosed : G.IsTwoClosed S
  · exact ⟨S, .refl S, hclosed⟩
  · unfold IsTwoClosed at hclosed
    push Not at hclosed
    obtain ⟨v, hv, hlow⟩ := hclosed
    obtain ⟨T, hred, hterminal⟩ :=
      exists_terminal_reduction_from (G.deleteVertex S v)
    exact ⟨T, .delete v hv hlow hred, hterminal⟩
termination_by S.card
decreasing_by
  simpa [FiniteMultigraph.deleteVertex] using
    Finset.card_erase_lt_of_mem hv

/-- In particular, there exists a legal deletion sequence from the full
vertex set to the canonical two-core. -/
theorem exists_reduction_to_twoCore :
    G.LowDegreeReduction Finset.univ G.twoCoreVertices := by
  obtain ⟨T, hred, hterminal⟩ := G.exists_terminal_reduction_from Finset.univ
  exact G.terminal_reduction_eq_twoCore hred hterminal ▸ hred

end FiniteMultigraph
namespace PruningPath

/-- If every two-step passage through `v` immediately returns to the same
vertex, a reflexive-transitive path whose endpoints avoid `v` can be normalized
to avoid `v` at every step. -/
theorem reflTransGen_avoid_vertex
    {α : Type*} {r : α → α → Prop} {v a b : α}
    (hunique : ∀ x y, r x v → r v y → x = y)
    (hab : Relation.ReflTransGen r a b) (ha : a ≠ v) (hb : b ≠ v) :
    Relation.ReflTransGen (fun x y => r x y ∧ x ≠ v ∧ y ≠ v) a b := by
  let r' : α → α → Prop := fun x y => r x y ∧ x ≠ v ∧ y ≠ v
  suffices h : (b ≠ v ∧ Relation.ReflTransGen r' a b) ∨
      (b = v ∧ ∃ z, Relation.ReflTransGen r' a z ∧ r z v ∧ z ≠ v) by
    exact h.resolve_right (fun h => hb h.1) |>.2
  clear hb
  induction hab with
  | refl => exact .inl ⟨ha, .refl⟩
  | @tail x y _ hxy ih =>
      rcases ih with ⟨hx, hpath⟩ | ⟨hx, z, hpath, hzv, hz⟩
      · by_cases hy : y = v
        · exact .inr ⟨hy, x, hpath, hy ▸ hxy, hx⟩
        · exact .inl ⟨hy, hpath.tail ⟨hxy, hx, hy⟩⟩
      · subst x
        by_cases hy : y = v
        · exact .inr ⟨hy, z, hpath, hzv, hz⟩
        · exact .inl ⟨hy, hunique z y hzv hxy ▸ hpath⟩

end PruningPath

namespace FiniteMultigraph

variable (G : FiniteMultigraph)

/-- Incidence-based adjacency in the subgraph induced by `S`.

The witness is a half-edge, so parallel edges remain distinct witnesses. A loop
uses its two opposite ports and hence contributes two incidences to degree. -/
def InducedAdjacent (S : Finset G.Vertex) (x y : G.Vertex) : Prop :=
  x ∈ S ∧ ∃ h : G.Dart,
    h ∈ G.retainedHalfEdgesAt S x ∧ G.vertex (G.edgeFlip h) = y

/-- Reachability generated by incidence-based adjacency inside `S`. -/
def InducedReachable (S : Finset G.Vertex) (x y : G.Vertex) : Prop :=
  Relation.ReflTransGen (G.InducedAdjacent S) x y

/-- A nonempty induced vertex set in which every ordered pair is reachable. -/
def IsInducedConnected (S : Finset G.Vertex) : Prop :=
  S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, G.InducedReachable S x y

/-- Induced adjacency is symmetric, including for loops and parallel edges. -/
theorem inducedAdjacent_symm {S : Finset G.Vertex} {x y : G.Vertex}
    (hxy : G.InducedAdjacent S x y) : G.InducedAdjacent S y x := by
  simp only [InducedAdjacent, retainedHalfEdgesAt, Finset.mem_filter, Finset.mem_univ,
    true_and] at hxy ⊢
  rcases hxy with ⟨hx, d, ⟨rfl, hy⟩, rfl⟩
  exact ⟨hy, G.edgeFlip d, ⟨rfl, by simpa using hx⟩, by simp⟩

/-- An adjacency survives deletion exactly when both of its vertices do. -/
theorem inducedAdjacent_erase_iff
    (S : Finset G.Vertex) (v x y : G.Vertex) :
    G.InducedAdjacent (G.deleteVertex S v) x y ↔
      G.InducedAdjacent S x y ∧ x ≠ v ∧ y ≠ v := by
  simp [InducedAdjacent, retainedHalfEdgesAt, deleteVertex]
  aesop

/-- At degree less than two, there is at most one retained incidence at `v`. -/
theorem retainedHalfEdge_eq_of_degree_lt_two
    (S : Finset G.Vertex) (v : G.Vertex)
    (hlow : G.retainedDegree S v < 2)
    {h k : G.Dart}
    (hh : h ∈ G.retainedHalfEdgesAt S v)
    (hk : k ∈ G.retainedHalfEdgesAt S v) : h = k := by
  exact Finset.card_le_one_iff.mp (Nat.le_of_lt_succ hlow) hh hk

/-- Any path entering and then leaving a degree-less-than-two vertex returns to
the vertex from which it entered. -/
theorem inducedAdjacent_unique_through_of_degree_lt_two
    (S : Finset G.Vertex) (v x y : G.Vertex)
    (hlow : G.retainedDegree S v < 2)
    (hxv : G.InducedAdjacent S x v)
    (hvy : G.InducedAdjacent S v y) : x = y := by
  obtain ⟨_, h, hh, rfl⟩ := G.inducedAdjacent_symm hxv
  obtain ⟨_, k, hk, rfl⟩ := hvy
  rw [G.retainedHalfEdge_eq_of_degree_lt_two S v hlow hh hk]

/-- Deleting a vertex of retained degree less than two preserves induced
connectivity whenever the remaining vertex set is nonempty. -/
theorem isInducedConnected_delete_of_degree_lt_two
    (S : Finset G.Vertex) (v : G.Vertex)
    (hconn : G.IsInducedConnected S) (_hv : v ∈ S)
    (hlow : G.retainedDegree S v < 2)
    (hnonempty : (G.deleteVertex S v).Nonempty) :
    G.IsInducedConnected (G.deleteVertex S v) := by
  refine ⟨hnonempty, ?_⟩
  intro x hx y hy
  obtain ⟨hxv, hxS⟩ := Finset.mem_erase.mp hx
  obtain ⟨hyv, hyS⟩ := Finset.mem_erase.mp hy
  exact Relation.ReflTransGen.mono (fun a b => (G.inducedAdjacent_erase_iff S v a b).mpr)
    x y (PruningPath.reflTransGen_avoid_vertex
      (G.inducedAdjacent_unique_through_of_degree_lt_two S v · · hlow)
      (hconn.2 x hxS y hyS) hxv hyv)

namespace LowDegreeReduction

/-- A nonempty result of iterated low-degree deletion remains connected. -/
theorem isInducedConnected_result
    {S T : Finset G.Vertex} (red : G.LowDegreeReduction S T)
    (hconn : G.IsInducedConnected S) (hnonempty : T.Nonempty) :
    G.IsInducedConnected T := by
  induction red with
  | refl S => exact hconn
  | @delete S T v hv hlow tail ih =>
      exact ih (G.isInducedConnected_delete_of_degree_lt_two S v hconn hv hlow
        (hnonempty.mono (tail.result_subset G))) hnonempty

end LowDegreeReduction

/-- If the full multigraph is connected and its canonical two-core is nonempty,
then that canonical two-core is connected. -/
theorem twoCore_isInducedConnected
    (hconn : G.IsInducedConnected (Finset.univ : Finset G.Vertex))
    (hnonempty : G.twoCoreVertices.Nonempty) :
    G.IsInducedConnected G.twoCoreVertices :=
  LowDegreeReduction.isInducedConnected_result G
    G.exists_reduction_to_twoCore hconn hnonempty

end FiniteMultigraph

namespace FiniteMultigraph

variable (G : FiniteMultigraph)

/-- Edges whose two incidence vertices lie in the retained vertex set. -/
noncomputable def inducedRetainedEdges (S : Finset G.Vertex) : Finset G.Edge := by
  classical
  exact Finset.univ.filter fun e => ∀ d : G.Dart, G.edge d = e → G.vertex d ∈ S

theorem mem_inducedRetainedEdges_edge (S : Finset G.Vertex) (d : G.Dart) :
    G.edge d ∈ G.inducedRetainedEdges S ↔
      G.vertex d ∈ S ∧ G.vertex (G.edgeFlip d) ∈ S := by
  classical
  simp only [inducedRetainedEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact ⟨h d rfl, h (G.edgeFlip d) (G.edge_flip d)⟩
  · rintro ⟨hd, hf⟩ e he
    rcases (G.edge_eq_iff e d).mp he with rfl | rfl
    · exact hd
    · exact hf

theorem inducedRetainedEdges_mono {S T : Finset G.Vertex} (hST : S ⊆ T) :
    G.inducedRetainedEdges S ⊆ G.inducedRetainedEdges T := by
  classical
  intro e he
  simp only [inducedRetainedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact fun d hd => hST (he d hd)

@[simp] theorem inducedRetainedEdges_univ :
    G.inducedRetainedEdges Finset.univ = Finset.univ := by
  classical
  simp [inducedRetainedEdges]

/-- Every removed edge has a retained incidence at the deleted vertex. -/
theorem removedEdges_subset_image_retainedHalfEdgesAt
    (S : Finset G.Vertex) (v : G.Vertex) :
    G.inducedRetainedEdges S \ G.inducedRetainedEdges (G.deleteVertex S v) ⊆
      (G.retainedHalfEdgesAt S v).image G.edge := by
  classical
  intro e he
  obtain ⟨d, rfl⟩ := Quotient.exists_rep e
  change G.edge d ∈ _ at he ⊢
  simp only [Finset.mem_sdiff, G.mem_inducedRetainedEdges_edge, deleteVertex,
    Finset.mem_erase] at he
  obtain ⟨⟨hd, hf⟩, hn⟩ := he
  by_cases h : G.vertex d = v
  · exact Finset.mem_image.mpr ⟨d, by simp [retainedHalfEdgesAt, h, hf], rfl⟩
  · have he : G.vertex (G.edgeFlip d) = v := by tauto
    exact Finset.mem_image.mpr ⟨G.edgeFlip d, by simp [retainedHalfEdgesAt, he, hd],
      G.edge_flip d⟩

theorem card_removedEdges_le_retainedDegree (S : Finset G.Vertex) (v : G.Vertex) :
    (G.inducedRetainedEdges S \
      G.inducedRetainedEdges (G.deleteVertex S v)).card ≤ G.retainedDegree S v := by
  classical
  exact (Finset.card_le_card (G.removedEdges_subset_image_retainedHalfEdgesAt S v)).trans
    (Finset.card_image_le)

theorem retainedDegree_pos_of_isInducedConnected_delete_nonempty
    (S : Finset G.Vertex) (v : G.Vertex)
    (hconn : G.IsInducedConnected S) (hv : v ∈ S)
    (hnonempty : (G.deleteVertex S v).Nonempty) :
    0 < G.retainedDegree S v := by
  obtain ⟨y, hy⟩ := hnonempty
  obtain ⟨hyv, hyS⟩ := Finset.mem_erase.mp hy
  rcases (hconn.2 v hv y hyS).cases_head with h | ⟨_, ⟨_, d, hd, _⟩, _⟩
  · exact (hyv h.symm).elim
  · exact Finset.card_pos.mpr ⟨d, hd⟩

theorem retainedDegree_eq_one_of_isInducedConnected_of_lt_two
    (S : Finset G.Vertex) (v : G.Vertex)
    (hconn : G.IsInducedConnected S) (hv : v ∈ S)
    (hlow : G.retainedDegree S v < 2)
    (hnonempty : (G.deleteVertex S v).Nonempty) :
    G.retainedDegree S v = 1 := by
  have hpos := G.retainedDegree_pos_of_isInducedConnected_delete_nonempty
    S v hconn hv hnonempty
  omega

/-- A legal leaf deletion removes one actual edge orbit. -/
theorem card_removedEdges_eq_one_of_retainedDegree_eq_one
    (S : Finset G.Vertex) (v : G.Vertex) (hv : v ∈ S)
    (hdegree : G.retainedDegree S v = 1) :
    (G.inducedRetainedEdges S \
      G.inducedRetainedEdges (G.deleteVertex S v)).card = 1 := by
  classical
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (show 0 < G.retainedDegree S v by omega)
  simp only [retainedHalfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and] at hd
  have hmem : G.edge d ∈ G.inducedRetainedEdges S \
      G.inducedRetainedEdges (G.deleteVertex S v) := by
    simp [G.mem_inducedRetainedEdges_edge, deleteVertex, hd.1, hd.2, hv]
  have hpos := Finset.card_pos.mpr ⟨G.edge d, hmem⟩
  have hle := G.card_removedEdges_le_retainedDegree S v
  omega

end FiniteMultigraph
namespace FiniteMultigraph
variable (G : FiniteMultigraph)

/-- A connected legal leaf deletion preserves `edges - vertices`, expressed
without truncated subtraction. -/
theorem delete_edgeVertex_balance
    (S : Finset G.Vertex) (v : G.Vertex)
    (hconn : G.IsInducedConnected S) (hv : v ∈ S)
    (hlow : G.retainedDegree S v < 2)
    (hnonempty : (G.deleteVertex S v).Nonempty) :
    (G.inducedRetainedEdges S).card + (G.deleteVertex S v).card =
      (G.inducedRetainedEdges (G.deleteVertex S v)).card + S.card := by
  have hdegree := G.retainedDegree_eq_one_of_isInducedConnected_of_lt_two
    S v hconn hv hlow hnonempty
  have hedge := Finset.card_sdiff_add_card_eq_card
    (G.inducedRetainedEdges_mono (Finset.erase_subset v S))
  have hremoved := G.card_removedEdges_eq_one_of_retainedDegree_eq_one S v hv hdegree
  unfold deleteVertex at hremoved ⊢
  rw [hremoved] at hedge
  have hvertex := Finset.card_erase_add_one hv
  omega

namespace LowDegreeReduction

/-- Along a low-degree reduction with connected start and nonempty result,
the exact edge--vertex balance is invariant. -/
theorem inducedRetainedEdges_card_add_result_eq
    {S T : Finset G.Vertex} (red : G.LowDegreeReduction S T)
    (hconn : G.IsInducedConnected S) (hnonempty : T.Nonempty) :
    (G.inducedRetainedEdges S).card + T.card =
      (G.inducedRetainedEdges T).card + S.card := by
  induction red with
  | refl S => rfl
  | @delete S T v hv hlow tail ih =>
      have hne := hnonempty.mono (tail.result_subset G)
      have hstep := G.delete_edgeVertex_balance S v hconn hv hlow hne
      have htail := ih (G.isInducedConnected_delete_of_degree_lt_two S v hconn hv hlow hne)
        hnonempty
      omega

end LowDegreeReduction

end FiniteMultigraph
namespace FiniteMultigraph
variable (G : FiniteMultigraph)

/- The induced graph retains the original incidences, with their actual
pairing, rather than introducing an abstract replacement graph. -/
noncomputable def inducedGraph (S : Finset G.Vertex) : FiniteMultigraph where
  Vertex := {v : G.Vertex // v ∈ S}
  Dart := {d : G.Dart // G.vertex d ∈ S ∧ G.vertex (G.edgeFlip d) ∈ S}
  vertexFintype := inferInstance
  dartFintype := inferInstance
  vertexDecidableEq := inferInstance
  dartDecidableEq := inferInstance
  edgeFlip :=
    { toFun := fun d => ⟨G.edgeFlip d, d.property.2, by simpa using d.property.1⟩
      invFun := fun d => ⟨G.edgeFlip d, d.property.2, by simpa using d.property.1⟩
      left_inv := fun d => Subtype.ext (G.involutive d)
      right_inv := fun d => Subtype.ext (G.involutive d) }
  involutive := fun d => Subtype.ext (G.involutive d)
  fixedpointfree := fun d h => G.fixedpointfree d (congrArg Subtype.val h)
  vertex := fun d => ⟨G.vertex d, d.property.1⟩

theorem inducedGraph_degree (S : Finset G.Vertex) (v : (G.inducedGraph S).Vertex) :
    (G.inducedGraph S).degree v = G.retainedDegree S v.val := by
  classical
  unfold degree retainedDegree
  refine Finset.card_bij (fun d _ => d.val) ?_ (fun _ _ _ _ => Subtype.ext) ?_
  · intro d hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val
      (Finset.mem_filter.mp hd).2, d.property.2⟩
  · intro d hd
    obtain ⟨h, h'⟩ := (Finset.mem_filter.mp hd).2
    exact ⟨⟨d, h ▸ v.property, h'⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext h⟩, rfl⟩

@[simp] theorem inducedGraph_vertexCard (S : Finset G.Vertex) :
    Fintype.card (G.inducedGraph S).Vertex = S.card := by
  change Fintype.card {v : G.Vertex // v ∈ S} = S.card
  simp

theorem inducedGraph_twoCore_minDegree :
    ∀ v, 2 ≤ (G.inducedGraph G.twoCoreVertices).degree v := by
  intro v
  rw [G.inducedGraph_degree]
  exact G.twoCore_isTwoClosed v.val v.property

/-- Induced edges are precisely the original edge orbits retained by both endpoints. -/
noncomputable def inducedEdgeEquiv (S : Finset G.Vertex) :
    (G.inducedGraph S).Edge ≃ {e : G.Edge // e ∈ G.inducedRetainedEdges S} :=
  (Equiv.subtypeQuotientEquivQuotientSubtype
    (fun d : G.Dart => G.vertex d ∈ S ∧ G.vertex (G.edgeFlip d) ∈ S)
    (fun e : G.Edge => e ∈ G.inducedRetainedEdges S)
    (fun d => (G.mem_inducedRetainedEdges_edge S d).symm)
    (by
      intro d e
      change (d = e ∨ (G.inducedGraph S).edgeFlip d = e) ↔
        d.val = e.val ∨ G.edgeFlip d.val = e.val
      exact or_congr Subtype.ext_iff Subtype.ext_iff)).symm

theorem inducedGraph_edgeCount (S : Finset G.Vertex) :
    (G.inducedGraph S).edgeCount = (G.inducedRetainedEdges S).card := by
  unfold edgeCount
  rw [Fintype.card_congr (G.inducedEdgeEquiv S)]
  simp

@[simp] theorem retainedDegree_univ (v : G.Vertex) :
    G.retainedDegree Finset.univ v = G.degree v := by
  simp [retainedDegree, retainedHalfEdgesAt, degree]

@[simp] theorem inducedRetainedEdges_empty : G.inducedRetainedEdges ∅ = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e
  induction e using Quotient.inductionOn with
  | h d =>
    change G.edge d ∉ G.inducedRetainedEdges ∅
    rw [G.mem_inducedRetainedEdges_edge]
    simp

/-- Pruning preserves the integer edge--vertex defect on a nonempty connected core. -/
theorem inducedTwoCore_defect
    (hconn : G.IsInducedConnected Finset.univ)
    (hnonempty : G.twoCoreVertices.Nonempty) :
    ((G.inducedRetainedEdges G.twoCoreVertices).card : ℤ) - G.twoCoreVertices.card =
      G.defect := by
  have h := LowDegreeReduction.inducedRetainedEdges_card_add_result_eq
    G G.exists_reduction_to_twoCore hconn hnonempty
  simp only [G.inducedRetainedEdges_univ, Finset.card_univ] at h
  unfold defect edgeCount
  omega

theorem inducedGraph_twoCore_defect
    (hconn : G.IsInducedConnected Finset.univ)
    (hnonempty : G.twoCoreVertices.Nonempty) :
    (G.inducedGraph G.twoCoreVertices).defect = G.defect := by
  unfold defect
  rw [G.inducedGraph_edgeCount, G.inducedGraph_vertexCard]
  exact G.inducedTwoCore_defect hconn hnonempty

/-- A loop contributes two different incidences to the retained degree. -/
theorem two_le_retainedDegree_of_loop (S : Finset G.Vertex) (v : G.Vertex)
    (hv : v ∈ S) (d : G.Dart)
    (hd : G.vertex d = v) (hf : G.vertex (G.edgeFlip d) = v) :
    2 ≤ G.retainedDegree S v := by
  change 1 < (G.retainedHalfEdgesAt S v).card
  exact Finset.one_lt_card_iff.mpr ⟨d, G.edgeFlip d,
    by simp [retainedHalfEdgesAt, hd, hf, hv], by simp [retainedHalfEdgesAt, hd, hf, hv],
    (G.fixedpointfree d).symm⟩

theorem inducedRetainedEdges_eq_empty_of_delete_empty_low
    (S : Finset G.Vertex) (v : G.Vertex) (hv : v ∈ S)
    (hempty : G.deleteVertex S v = ∅) (hlow : G.retainedDegree S v < 2) :
    G.inducedRetainedEdges S = ∅ := by
  classical
  have hS : S = {v} := by
    rcases (Finset.erase_eq_empty_iff S v).mp hempty with h | h
    · simp [h] at hv
    · exact h
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨d, rfl⟩ := Quotient.exists_rep e
  have hends := (G.mem_inducedRetainedEdges_edge S d).mp he
  simp only [hS, Finset.mem_singleton] at hends
  exact (not_le_of_gt hlow) (G.two_le_retainedDegree_of_loop S v hv d hends.1 hends.2)

namespace LowDegreeReduction

/-- A nonempty connected graph pruned all the way to the empty graph has
strictly fewer edges than vertices. -/
theorem edges_lt_vertices_of_connected_empty
    {S T : Finset G.Vertex} (red : G.LowDegreeReduction S T)
    (hconn : G.IsInducedConnected S) (hempty : T = ∅) :
    (G.inducedRetainedEdges S).card < S.card := by
  induction red with
  | refl S =>
      subst S
      exact False.elim (Finset.not_nonempty_empty hconn.1)
  | @delete S T v hv hlow tail ih =>
      by_cases hnonempty : (G.deleteVertex S v).Nonempty
      · have hc := G.isInducedConnected_delete_of_degree_lt_two S v hconn hv hlow hnonempty
        have hi := ih hc hempty
        have hstep := G.delete_edgeVertex_balance S v hconn hv hlow hnonempty
        omega
      · have he := Finset.not_nonempty_iff_eq_empty.mp hnonempty
        have hedges := G.inducedRetainedEdges_eq_empty_of_delete_empty_low S v hv he hlow
        have hvcard := Finset.card_pos.mpr hconn.1
        simpa [hedges] using hvcard

end LowDegreeReduction

theorem twoCoreVertices_nonempty_of_connected_edgeCard_ge_vertexCard
    (hconn : G.IsInducedConnected Finset.univ)
    (hmore : Fintype.card G.Vertex ≤ G.edgeCount) : G.twoCoreVertices.Nonempty := by
  by_contra h
  have hlt := G.exists_reduction_to_twoCore.edges_lt_vertices_of_connected_empty G hconn
    (Finset.not_nonempty_iff_eq_empty.mp h)
  exact (not_lt_of_ge hmore) (by simpa [edgeCount] using hlt)

end FiniteMultigraph
namespace FiniteMultigraph
variable (G : FiniteMultigraph)

theorem inducedAdjacent_univ_iff (x y : G.Vertex) :
    G.InducedAdjacent Finset.univ x y ↔ G.Adjacent x y := by
  simp [InducedAdjacent, retainedHalfEdgesAt, Adjacent]

theorem connected_iff_isInducedConnected_univ :
    G.Connected ↔ G.IsInducedConnected Finset.univ := by
  have hrel : G.InducedAdjacent Finset.univ = G.Adjacent :=
    funext₂ fun x y => propext (G.inducedAdjacent_univ_iff x y)
  simp [Connected, IsInducedConnected, InducedReachable, Reachable, hrel,
    Finset.univ_nonempty_iff]

/-- Lift a path in the ambient vertex carrier to the honest induced graph. -/
theorem inducedReachable_lift (S : Finset G.Vertex)
    (x : (G.inducedGraph S).Vertex) {y : G.Vertex} (hy : y ∈ S)
    (h : G.InducedReachable S x.val y) :
    (G.inducedGraph S).Reachable x ⟨y, hy⟩ := by
  induction h with
  | refl => exact .refl
  | @tail z y _ hzy ih =>
      obtain ⟨hz, d, hd, hdy⟩ := hzy
      obtain ⟨h, h'⟩ := (Finset.mem_filter.mp hd).2
      exact (ih hz).tail ⟨⟨d, h ▸ hz, h'⟩, Subtype.ext h, Subtype.ext hdy⟩

/-- Incidence connectivity transports to the actual induced graph. -/
theorem inducedGraph_connected (S : Finset G.Vertex)
    (hconn : G.IsInducedConnected S) : (G.inducedGraph S).Connected := by
  rcases hconn.1 with ⟨root, hroot⟩
  refine ⟨⟨⟨root, hroot⟩⟩, ?_⟩
  intro x y
  exact G.inducedReachable_lift S x y.property
    (hconn.2 x.val x.property y.val y.property)

end FiniteMultigraph
end GinibreProducts.Ribbon
