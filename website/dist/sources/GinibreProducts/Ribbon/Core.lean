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
  simp only [twoCoreVertices, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨S, hS, hv⟩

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

/-- Characterization as the unique greatest induced subgraph of minimum degree
at least two. -/
theorem isGreatest_twoCore :
    IsGreatest {S : Finset G.Vertex | G.IsTwoClosed S} G.twoCoreVertices := by
  constructor
  · exact G.twoCore_isTwoClosed
  · intro S hS
    exact G.subset_twoCoreVertices hS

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
  | refl S => exact fun _ h => h
  | delete v hv hlow tail ih =>
      intro x hx
      have hxErase := ih hx
      exact Finset.mem_of_mem_erase (by
        simpa [deleteVertex] using hxErase)

/-- Deleting a low-degree vertex never removes a vertex belonging to a
two-closed subset of the current graph. -/
theorem closed_subset_result {S T U : Finset G.Vertex}
    (red : G.LowDegreeReduction S T) (hU : G.IsTwoClosed U)
    (hUS : U ⊆ S) : U ⊆ T := by
  induction red generalizing U with
  | refl S => exact hUS
  | @delete S T v hv hlow tail ih =>
      have hvU : v ∉ U := by
        intro hmem
        have htwo := hU v hmem
        have hmono := G.retainedDegree_mono hUS v
        omega
      have hUerase : U ⊆ G.deleteVertex S v := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun h => hvU (h ▸ hx), hUS hx⟩
      exact ih hU hUerase

end LowDegreeReduction

/-- Every complete low-degree deletion sequence ends at the canonical
two-core, independently of deletion order. -/
theorem terminal_reduction_eq_twoCore
    {T : Finset G.Vertex}
    (red : G.LowDegreeReduction Finset.univ T)
    (terminal : G.IsTwoClosed T) :
    T = G.twoCoreVertices := by
  apply Finset.Subset.antisymm
  · exact G.subset_twoCoreVertices terminal
  · exact LowDegreeReduction.closed_subset_result G red
      G.twoCore_isTwoClosed (Finset.subset_univ _)

/-- Two terminal deletion sequences have the same result. -/
theorem terminal_reduction_unique
    {T U : Finset G.Vertex}
    (redT : G.LowDegreeReduction Finset.univ T)
    (redU : G.LowDegreeReduction Finset.univ U)
    (terminalT : G.IsTwoClosed T) (terminalU : G.IsTwoClosed U) :
    T = U := by
  rw [G.terminal_reduction_eq_twoCore redT terminalT,
    G.terminal_reduction_eq_twoCore redU terminalU]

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
  obtain ⟨T, hred, hterminal⟩ :=
    G.exists_terminal_reduction_from (Finset.univ : Finset G.Vertex)
  have hT : T = G.twoCoreVertices :=
    G.terminal_reduction_eq_twoCore hred hterminal
  simpa [hT] using hred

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
  have hstrong :
      (b = v ∧ ∃ z, Relation.ReflTransGen r' a z ∧ r z v ∧ z ≠ v) ∨
        (b ≠ v ∧ Relation.ReflTransGen r' a b) := by
    clear hb
    induction hab with
    | refl =>
        exact Or.inr ⟨ha, Relation.ReflTransGen.refl⟩
    | @tail x y hax hxy ih =>
        by_cases hy : y = v
        · apply Or.inl
          refine ⟨hy, ?_⟩
          by_cases hx : x = v
          · rcases ih with ih | ih
            · exact ih.2
            · exact (ih.1 hx).elim
          · rcases ih with ih | ih
            · exact (hx ih.1).elim
            · refine ⟨x, ih.2, ?_, hx⟩
              simpa [hy] using hxy
        · apply Or.inr
          refine ⟨hy, ?_⟩
          by_cases hx : x = v
          · rcases ih with ih | ih
            · rcases ih.2 with ⟨z, haz, hzv, hz⟩
              have hvy : r v y := by simpa [hx] using hxy
              have hzy : z = y := hunique z y hzv hvy
              simpa [hzy] using haz
            · exact (ih.1 hx).elim
          · rcases ih with ih | ih
            · exact (hx ih.1).elim
            · exact ih.2.tail ⟨hxy, hx, hy⟩
  rcases hstrong with hbad | hgood
  · exact (hb hbad.1).elim
  · exact hgood.2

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
  rcases hxy with ⟨hxS, h, hh, hhy⟩
  have hh' := hh
  simp only [retainedHalfEdgesAt, Finset.mem_filter, Finset.mem_univ,
    true_and] at hh'
  refine ⟨?_, G.edgeFlip h, ?_, ?_⟩
  · simpa [hhy] using hh'.2
  · simp only [retainedHalfEdgesAt, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · exact hhy
    · simpa [hh'.1] using hxS
  · simpa using hh'.1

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
  by_contra hne
  have hsubset : ({h, k} : Finset G.Dart) ⊆
      G.retainedHalfEdgesAt S v := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact hh
    · exact hk
  have hcard := Finset.card_le_card hsubset
  have : 2 ≤ G.retainedDegree S v := by
    simpa [retainedDegree, hne] using hcard
  omega

/-- Any path entering and then leaving a degree-less-than-two vertex returns to
the vertex from which it entered. -/
theorem inducedAdjacent_unique_through_of_degree_lt_two
    (S : Finset G.Vertex) (v x y : G.Vertex)
    (hlow : G.retainedDegree S v < 2)
    (hxv : G.InducedAdjacent S x v)
    (hvy : G.InducedAdjacent S v y) : x = y := by
  rcases hxv with ⟨hxS, h, hh, hhv⟩
  rcases hvy with ⟨_hvS, k, hk, hky⟩
  have hop : G.edgeFlip h ∈ G.retainedHalfEdgesAt S v := by
    simp only [retainedHalfEdgesAt, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · exact hhv
    · have hh' := hh
      simp only [retainedHalfEdgesAt, Finset.mem_filter, Finset.mem_univ,
        true_and] at hh'
      simpa [hh'.1] using hxS
  have heq : G.edgeFlip h = k :=
    G.retainedHalfEdge_eq_of_degree_lt_two S v hlow hop hk
  rw [← heq, G.edgeFlip_edgeFlip] at hky
  have hh' := hh
  simp only [retainedHalfEdgesAt, Finset.mem_filter, Finset.mem_univ,
    true_and] at hh'
  exact hh'.1.symm.trans hky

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
  have hxS : x ∈ S := Finset.mem_of_mem_erase (by simpa [deleteVertex] using hx)
  have hyS : y ∈ S := Finset.mem_of_mem_erase (by simpa [deleteVertex] using hy)
  have hxne : x ≠ v := (Finset.mem_erase.mp (by simpa [deleteVertex] using hx)).1
  have hyne : y ≠ v := (Finset.mem_erase.mp (by simpa [deleteVertex] using hy)).1
  have hpath := hconn.2 x hxS y hyS
  have havoid := PruningPath.reflTransGen_avoid_vertex
    (G.inducedAdjacent_unique_through_of_degree_lt_two S v · · hlow)
    hpath hxne hyne
  exact Relation.ReflTransGen.mono
    (fun a b hab => (G.inducedAdjacent_erase_iff S v a b).2 hab) x y havoid

namespace LowDegreeReduction

/-- A nonempty result of iterated low-degree deletion remains connected. -/
theorem isInducedConnected_result
    {S T : Finset G.Vertex} (red : G.LowDegreeReduction S T)
    (hconn : G.IsInducedConnected S) (hnonempty : T.Nonempty) :
    G.IsInducedConnected T := by
  induction red with
  | refl S => exact hconn
  | @delete S T v hv hlow tail ih =>
      have heraseNonempty : (G.deleteVertex S v).Nonempty := by
        rcases hnonempty with ⟨x, hx⟩
        exact ⟨x, LowDegreeReduction.result_subset G tail hx⟩
      apply ih
      · exact G.isInducedConnected_delete_of_degree_lt_two
          S v hconn hv hlow heraseNonempty
      · exact hnonempty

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
  induction e using Quotient.inductionOn with
  | h d =>
    rcases Finset.mem_sdiff.mp he with ⟨hd, hn⟩
    have hdS := (G.mem_inducedRetainedEdges_edge S d).mp hd
    by_cases hv : G.vertex d = v
    · apply Finset.mem_image.mpr
      exact ⟨d, by simp [retainedHalfEdgesAt, hv, hdS.2], rfl⟩
    · have hfv : G.vertex (G.edgeFlip d) = v := by
        by_contra hf
        apply hn
        apply (G.mem_inducedRetainedEdges_edge (G.deleteVertex S v) d).mpr
        exact ⟨Finset.mem_erase.mpr ⟨hv, hdS.1⟩,
          Finset.mem_erase.mpr ⟨hf, hdS.2⟩⟩
      apply Finset.mem_image.mpr
      refine ⟨G.edgeFlip d, ?_, G.edge_flip d⟩
      simp [retainedHalfEdgesAt, hfv, hdS.1]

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
  rcases hnonempty with ⟨y, hy⟩
  have hyS : y ∈ S := Finset.mem_of_mem_erase (by simpa [deleteVertex] using hy)
  have hyne : y ≠ v :=
    (Finset.mem_erase.mp (by simpa [deleteVertex] using hy)).1
  have hpath := hconn.2 v hv y hyS
  rcases Relation.ReflTransGen.cases_head hpath with heq | ⟨z, hvz, _⟩
  · exact False.elim (hyne heq.symm)
  · rcases hvz with ⟨_, h, hh, _⟩
    exact Finset.card_pos.mpr ⟨h, hh⟩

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
  have hinc : (G.retainedHalfEdgesAt S v).Nonempty := by
    apply Finset.card_pos.mp
    change 0 < G.retainedDegree S v
    omega
  rcases hinc with ⟨d, hd⟩
  have hd' := hd
  simp only [retainedHalfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and] at hd'
  have heS : G.edge d ∈ G.inducedRetainedEdges S :=
    (G.mem_inducedRetainedEdges_edge S d).mpr ⟨hd'.1 ▸ hv, hd'.2⟩
  have heErase : G.edge d ∉ G.inducedRetainedEdges (G.deleteVertex S v) := by
    intro he
    have h := (G.mem_inducedRetainedEdges_edge (G.deleteVertex S v) d).mp he
    exact (Finset.mem_erase.mp h.1).1 hd'.1
  have hpos : 0 < (G.inducedRetainedEdges S \
      G.inducedRetainedEdges (G.deleteVertex S v)).card :=
    Finset.card_pos.mpr ⟨G.edge d, Finset.mem_sdiff.mpr ⟨heS, heErase⟩⟩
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
  have hdegree :=
    G.retainedDegree_eq_one_of_isInducedConnected_of_lt_two
      S v hconn hv hlow hnonempty
  have hremoved :=
    G.card_removedEdges_eq_one_of_retainedDegree_eq_one S v hv hdegree
  have hsub : G.inducedRetainedEdges (G.deleteVertex S v) ⊆
      G.inducedRetainedEdges S :=
    G.inducedRetainedEdges_mono (Finset.erase_subset v S)
  have hedge := Finset.card_sdiff_add_card_eq_card hsub
  have hvertex : (G.deleteVertex S v).card + 1 = S.card := by
    simpa [deleteVertex] using Finset.card_erase_add_one hv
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
  | refl S => omega
  | @delete S T v hv hlow tail ih =>
      have heraseNonempty : (G.deleteVertex S v).Nonempty := by
        rcases hnonempty with ⟨x, hx⟩
        exact ⟨x, LowDegreeReduction.result_subset G tail hx⟩
      have hstep := G.delete_edgeVertex_balance S v hconn hv hlow
        heraseNonempty
      have heraseConn := G.isInducedConnected_delete_of_degree_lt_two
        S v hconn hv hlow heraseNonempty
      have htail := ih heraseConn hnonempty
      omega

end LowDegreeReduction

/-- If the full connected graph has defect `h` and the canonical two-core is
nonempty, then the induced two-core has exactly the same defect. -/
theorem inducedTwoCore_edgeCard_eq_vertexCard_add
    (hconn : G.IsInducedConnected (Finset.univ : Finset G.Vertex))
    (hnonempty : G.twoCoreVertices.Nonempty) (h : ℕ)
    (hdefect : G.edgeCount = Fintype.card G.Vertex + h) :
    (G.inducedRetainedEdges G.twoCoreVertices).card =
      G.twoCoreVertices.card + h := by
  have hinvariant :=
    LowDegreeReduction.inducedRetainedEdges_card_add_result_eq G
      G.exists_reduction_to_twoCore hconn hnonempty
  have hunivEdges :
      (G.inducedRetainedEdges (Finset.univ : Finset G.Vertex)).card =
        G.edgeCount := by
    simp [inducedRetainedEdges, edgeCount]
  have hunivVertices :
      (Finset.univ : Finset G.Vertex).card = Fintype.card G.Vertex := by
    simp
  rw [hunivEdges, hunivVertices, hdefect] at hinvariant
  omega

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
  apply Finset.card_bij (fun d _ => d.val)
  · intro d hd
    have heq : (G.inducedGraph S).vertex d = v := (Finset.mem_filter.mp hd).2
    have hv := congrArg Subtype.val heq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, d.property.2⟩
  · intro d _ e _ hde
    exact Subtype.ext hde
  · intro d hd
    have hd' := (Finset.mem_filter.mp hd).2
    let e : (G.inducedGraph S).Dart := ⟨d, hd'.1 ▸ v.property, hd'.2⟩
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact Subtype.ext hd'.1

@[simp] theorem inducedGraph_vertexCard (S : Finset G.Vertex) :
    Fintype.card (G.inducedGraph S).Vertex = S.card := by
  change Fintype.card {v : G.Vertex // v ∈ S} = S.card
  simp

theorem inducedGraph_twoCore_minDegree :
    ∀ v, 2 ≤ (G.inducedGraph G.twoCoreVertices).degree v := by
  intro v
  rw [G.inducedGraph_degree]
  exact G.twoCore_isTwoClosed v.val v.property

/-- The actual induced edge orbit maps to its original edge orbit. -/
noncomputable def inducedEdge (S : Finset G.Vertex) : (G.inducedGraph S).Edge → G.Edge :=
  Quotient.lift (fun d => G.edge d.val) (by
    intro d e h
    change d = e ∨ (G.inducedGraph S).edgeFlip d = e at h
    rcases h with rfl | rfl
    · rfl
    · exact (G.edge_flip d.val).symm)

theorem inducedEdge_mem (S : Finset G.Vertex) (e : (G.inducedGraph S).Edge) :
    G.inducedEdge S e ∈ G.inducedRetainedEdges S := by
  induction e using Quotient.inductionOn with
  | h d => exact (G.mem_inducedRetainedEdges_edge S d.val).mpr d.property

theorem inducedEdge_injective (S : Finset G.Vertex) :
    Function.Injective (G.inducedEdge S) := by
  intro e f
  induction e using Quotient.inductionOn with
  | h d =>
    induction f using Quotient.inductionOn with
    | h k =>
      intro h
      change G.edge d.val = G.edge k.val at h
      apply ((G.inducedGraph S).edge_eq_iff d k).mpr
      rcases (G.edge_eq_iff d.val k.val).mp h with heq | heq
      · exact Or.inl (Subtype.ext heq)
      · exact Or.inr (Subtype.ext heq)

/-- Induced edges are precisely the original edge orbits retained by both endpoints. -/
noncomputable def inducedEdgeEquiv (S : Finset G.Vertex) :
    (G.inducedGraph S).Edge ≃ {e : G.Edge // e ∈ G.inducedRetainedEdges S} :=
  Equiv.ofBijective (fun e => ⟨G.inducedEdge S e, G.inducedEdge_mem S e⟩) (by
    constructor
    · intro e f h
      exact G.inducedEdge_injective S (congrArg Subtype.val h)
    · intro e
      obtain ⟨d, hd⟩ := Quotient.exists_rep e.val
      have hm := e.property
      rw [← hd] at hm
      have hends := (G.mem_inducedRetainedEdges_edge S d).mp hm
      let q : (G.inducedGraph S).Dart := ⟨d, hends⟩
      exact ⟨(G.inducedGraph S).edge q, Subtype.ext hd⟩)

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

/-- A legal deletion loses at most one edge orbit. -/
theorem inducedRetainedEdges_card_le_delete_add_one
    (S : Finset G.Vertex) (v : G.Vertex) (hlow : G.retainedDegree S v < 2) :
    (G.inducedRetainedEdges S).card ≤
      (G.inducedRetainedEdges (G.deleteVertex S v)).card + 1 := by
  classical
  have hsub : G.inducedRetainedEdges (G.deleteVertex S v) ⊆ G.inducedRetainedEdges S :=
    G.inducedRetainedEdges_mono (Finset.erase_subset v S)
  have hsplit := Finset.card_sdiff_add_card_eq_card hsub
  have hloss := G.card_removedEdges_le_retainedDegree S v
  omega

namespace LowDegreeReduction

theorem inducedRetainedEdges_card_add_result_le
    {S T : Finset G.Vertex} (red : G.LowDegreeReduction S T) :
    (G.inducedRetainedEdges S).card + T.card ≤
      (G.inducedRetainedEdges T).card + S.card := by
  induction red with
  | refl S => exact le_rfl
  | @delete S T v hv hlow tail ih =>
      have hstep := G.inducedRetainedEdges_card_le_delete_add_one S v hlow
      have hcard : (G.deleteVertex S v).card + 1 = S.card := by
        simpa [deleteVertex] using Finset.card_erase_add_one hv
      omega

end LowDegreeReduction

theorem edgeCard_le_vertexCard_of_twoCoreVertices_eq_empty
    (hcore : G.twoCoreVertices = ∅) : G.edgeCount ≤ Fintype.card G.Vertex := by
  have hbound := LowDegreeReduction.inducedRetainedEdges_card_add_result_le
    G G.exists_reduction_to_twoCore
  simpa [hcore, edgeCount] using hbound

theorem twoCoreVertices_nonempty_of_edgeCard_gt_vertexCard
    (hmore : Fintype.card G.Vertex < G.edgeCount) : G.twoCoreVertices.Nonempty := by
  by_contra hempty
  have hcore := Finset.not_nonempty_iff_eq_empty.mp hempty
  have hle := G.edgeCard_le_vertexCard_of_twoCoreVertices_eq_empty hcore
  omega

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
  have hsub : ({d, G.edgeFlip d} : Finset G.Dart) ⊆ G.retainedHalfEdgesAt S v := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · simp [retainedHalfEdgesAt, hd, hf, hv]
    · simp [retainedHalfEdgesAt, hd, hf, hv]
  have hcard := Finset.card_le_card hsub
  simpa [retainedDegree, (G.fixedpointfree d).symm] using hcard

theorem inducedRetainedEdges_eq_empty_of_delete_empty_low
    (S : Finset G.Vertex) (v : G.Vertex) (hv : v ∈ S)
    (hempty : G.deleteVertex S v = ∅) (hlow : G.retainedDegree S v < 2) :
    G.inducedRetainedEdges S = ∅ := by
  classical
  have heq : ∀ w ∈ S, w = v := by
    intro w hw
    by_contra hne
    have hm : w ∈ G.deleteVertex S v := Finset.mem_erase.mpr ⟨hne, hw⟩
    simp [hempty] at hm
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e
  induction e using Quotient.inductionOn with
  | h d =>
    intro hd
    have hends := (G.mem_inducedRetainedEdges_edge S d).mp hd
    have htwo := G.two_le_retainedDegree_of_loop S v hv d
      (heq _ hends.1) (heq _ hends.2)
    omega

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
        have hbound := G.inducedRetainedEdges_card_le_delete_add_one S v hlow
        have hvcard : (G.deleteVertex S v).card + 1 = S.card := by
          simpa [deleteVertex] using Finset.card_erase_add_one hv
        omega
      · have he := Finset.not_nonempty_iff_eq_empty.mp hnonempty
        have hedges := G.inducedRetainedEdges_eq_empty_of_delete_empty_low S v hv he hlow
        have hvcard := Finset.card_pos.mpr hconn.1
        simpa [hedges] using hvcard

end LowDegreeReduction

theorem twoCoreVertices_nonempty_of_connected_edgeCard_ge_vertexCard
    (hconn : G.IsInducedConnected Finset.univ)
    (hmore : Fintype.card G.Vertex ≤ G.edgeCount) : G.twoCoreVertices.Nonempty := by
  by_contra hnonempty
  have he := Finset.not_nonempty_iff_eq_empty.mp hnonempty
  have hlt := LowDegreeReduction.edges_lt_vertices_of_connected_empty
    G G.exists_reduction_to_twoCore hconn he
  simp only [G.inducedRetainedEdges_univ, Finset.card_univ] at hlt
  unfold edgeCount at hmore
  omega

end FiniteMultigraph
namespace FiniteMultigraph
variable (G : FiniteMultigraph)

theorem inducedAdjacent_univ_iff (x y : G.Vertex) :
    G.InducedAdjacent Finset.univ x y ↔ G.Adjacent x y := by
  simp [InducedAdjacent, retainedHalfEdgesAt, Adjacent]

theorem connected_iff_isInducedConnected_univ :
    G.Connected ↔ G.IsInducedConnected Finset.univ := by
  have hrel : G.InducedAdjacent Finset.univ = G.Adjacent := by
    funext x y
    exact propext (G.inducedAdjacent_univ_iff x y)
  constructor
  · rintro ⟨⟨root⟩, hconn⟩
    refine ⟨⟨root, Finset.mem_univ _⟩, ?_⟩
    intro x _hx y _hy
    simpa only [InducedReachable, Reachable, hrel] using hconn x y
  · rintro ⟨⟨root, _hroot⟩, hconn⟩
    refine ⟨⟨root⟩, ?_⟩
    intro x y
    have h := hconn x (Finset.mem_univ _) y (Finset.mem_univ _)
    simpa only [InducedReachable, Reachable, hrel] using h

/-- Lift a path in the ambient vertex carrier to the honest induced graph. -/
theorem inducedReachable_lift (S : Finset G.Vertex)
    (x : (G.inducedGraph S).Vertex) {y : G.Vertex} (hy : y ∈ S)
    (h : G.InducedReachable S x.val y) :
    (G.inducedGraph S).Reachable x ⟨y, hy⟩ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail z y hp hzy ih =>
      have hz : z ∈ S := hzy.1
      have hprefix := ih hz
      rcases hzy with ⟨hzS, d, hd, hdy⟩
      have hd' := (Finset.mem_filter.mp hd).2
      let q : (G.inducedGraph S).Dart := ⟨d, hd'.1 ▸ hz, hd'.2⟩
      refine hprefix.tail ⟨q, ?_, ?_⟩
      · exact Subtype.ext hd'.1
      · exact Subtype.ext hdy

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




