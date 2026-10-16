import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import GinibreProducts.Ribbon.DegreeBounds

/-! Finite multigraphs represented by incidences. The fixed-point-free edge
involution keeps the two incidences of every loop distinct. Parallel edges
remain distinct orbits. No orientation or surface is part of this structure. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon

structure FiniteMultigraph where
  Vertex : Type
  Dart : Type
  [vertexFintype : Fintype Vertex]
  [dartFintype : Fintype Dart]
  [vertexDecidableEq : DecidableEq Vertex]
  [dartDecidableEq : DecidableEq Dart]
  edgeFlip : Equiv.Perm Dart
  involutive : Function.Involutive edgeFlip
  fixedpointfree : ∀ d, edgeFlip d ≠ d
  vertex : Dart → Vertex

namespace FiniteMultigraph

variable (G : FiniteMultigraph)

instance : Fintype G.Vertex := G.vertexFintype
instance : Fintype G.Dart := G.dartFintype
instance : DecidableEq G.Vertex := G.vertexDecidableEq
instance : DecidableEq G.Dart := G.dartDecidableEq

@[simp] theorem edgeFlip_edgeFlip (d : G.Dart) :
    G.edgeFlip (G.edgeFlip d) = d := G.involutive d

/-- The relation identifying precisely the two incidences of each edge. -/
def edgeSetoid : Setoid G.Dart where
  r d e := d = e ∨ G.edgeFlip d = e
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · intro d e h
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (by rw [← h, G.involutive])
    · intro d e f hde hef
      rcases hde with rfl | hde
      · exact hef
      · rcases hef with rfl | hef
        · exact Or.inr hde
        · exact Or.inl (by rw [← hef, ← hde, G.involutive])

abbrev Edge := Quotient G.edgeSetoid

noncomputable instance : Fintype G.Edge := by
  classical
  exact Quotient.fintype _
noncomputable instance : DecidableEq G.Edge := Classical.decEq _

def edge (d : G.Dart) : G.Edge := Quotient.mk _ d

@[simp] theorem edge_flip (d : G.Dart) : G.edge (G.edgeFlip d) = G.edge d := by
  apply Quotient.sound
  exact Or.inr (G.involutive d)

theorem edge_eq_iff (d e : G.Dart) :
    G.edge d = G.edge e ↔ d = e ∨ d = G.edgeFlip e := by
  rw [edge, edge, Quotient.eq_iff_equiv]
  change (d = e ∨ G.edgeFlip d = e) ↔ _
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by rw [← h, G.involutive])
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by rw [h, G.involutive])

def degree (v : G.Vertex) : ℕ :=
  (Finset.univ.filter fun d => G.vertex d = v).card

noncomputable def edgeCount : ℕ := Fintype.card G.Edge

theorem sum_degree_eq_card_dart : ∑ v, G.degree v = Fintype.card G.Dart := by
  symm
  simpa only [degree, ← Finset.card_univ] using
    (Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset G.Dart))
      (t := (Finset.univ : Finset G.Vertex))
      (f := G.vertex) (by simp))

theorem edge_fiber (d : G.Dart) :
    (Finset.univ.filter fun e => G.edge e = G.edge d) = {d, G.edgeFlip d} := by
  classical
  ext e
  simp [G.edge_eq_iff]

theorem edge_fiber_card (e : G.Edge) :
    (Finset.univ.filter fun d => G.edge d = e).card = 2 := by
  classical
  induction e using Quotient.inductionOn with
  | h d =>
    change (Finset.univ.filter fun e => G.edge e = G.edge d).card = 2
    rw [G.edge_fiber, Finset.card_insert_of_notMem, Finset.card_singleton]
    simpa only [Finset.mem_singleton] using (G.fixedpointfree d).symm

theorem card_dart_eq_two_mul_edgeCount :
    Fintype.card G.Dart = 2 * G.edgeCount := by
  classical
  rw [← Finset.card_univ]
  rw [Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset G.Dart))
    (t := (Finset.univ : Finset G.Edge)) (f := G.edge) (by simp)]
  simp [G.edge_fiber_card, edgeCount, Nat.mul_comm]

theorem handshaking : ∑ v, G.degree v = 2 * G.edgeCount :=
  G.sum_degree_eq_card_dart.trans G.card_dart_eq_two_mul_edgeCount

/-- The integer edge--vertex defect, before any assumption on connectivity. -/
noncomputable def defect : ℤ := (G.edgeCount : ℤ) - Fintype.card G.Vertex

/-- The actual incidence degrees supply the earlier reduced-degree interface. -/
noncomputable def reducedDegreeData (h : ∀ v, 3 ≤ G.degree v) :
    ReducedDegreeData G.Vertex where
  degree := G.degree
  edgeCount := G.edgeCount
  minDegree := h
  handshaking := G.handshaking

/-- The unordered endpoints of an edge do not depend on its chosen dart. -/
def edgeEnds : G.Edge → Sym2 G.Vertex :=
  Quotient.lift
    (fun d => s(G.vertex d, G.vertex (G.edgeFlip d)))
    (by
      intro d e h
      change d = e ∨ G.edgeFlip d = e at h
      rcases h with rfl | h
      · rfl
      · subst e
        simp only [G.edgeFlip_edgeFlip]
        exact Sym2.eq_swap)

@[simp] theorem edgeEnds_edge (d : G.Dart) :
    G.edgeEnds (G.edge d) = s(G.vertex d, G.vertex (G.edgeFlip d)) := rfl

/-- Forget loops and the multiplicity of parallel edges. -/
def toSimpleGraph : SimpleGraph G.Vertex :=
  SimpleGraph.fromEdgeSet (Set.range G.edgeEnds)

/-- Forgetting multiplicity and loops cannot increase the number of edges. -/
theorem simple_edgeSet_card_le : Nat.card G.toSimpleGraph.edgeSet ≤ G.edgeCount := by
  classical
  have hfinite : (Set.range G.edgeEnds).Finite := Set.finite_range _
  have hsub : G.toSimpleGraph.edgeSet ⊆ Set.range G.edgeEnds := by
    rw [toSimpleGraph, SimpleGraph.edgeSet_fromEdgeSet]
    exact Set.sdiff_subset
  calc
    Nat.card G.toSimpleGraph.edgeSet ≤ Nat.card (Set.range G.edgeEnds) :=
      Nat.card_mono hfinite hsub
    _ ≤ Nat.card G.Edge := by
      apply Nat.card_le_card_of_surjective
        (fun e => (⟨G.edgeEnds e, ⟨e, rfl⟩⟩ : Set.range G.edgeEnds))
      rintro ⟨p, e, he⟩
      exact ⟨e, Subtype.ext he⟩
    _ = G.edgeCount := by rw [Nat.card_eq_fintype_card]; rfl

/-- A loop becomes a length-zero walk; a nonloop becomes a simple edge. -/
theorem edge_endpoints_reachable (d : G.Dart) :
    G.toSimpleGraph.Reachable (G.vertex d) (G.vertex (G.edgeFlip d)) := by
  by_cases h : G.vertex d = G.vertex (G.edgeFlip d)
  · rw [h]
  · apply SimpleGraph.Adj.reachable
    change s(G.vertex d, G.vertex (G.edgeFlip d)) ∈ Set.range G.edgeEnds ∧
      G.vertex d ≠ G.vertex (G.edgeFlip d)
    exact ⟨⟨G.edge d, rfl⟩, h⟩

/-- Incidence paths descend to ordinary simple-graph reachability. -/
theorem incidencePath_reachable {x y : G.Vertex}
    (h : Relation.ReflTransGen
      (fun a b => ∃ d : G.Dart, G.vertex d = a ∧ G.vertex (G.edgeFlip d) = b) x y) :
    G.toSimpleGraph.Reachable x y := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail a b hab hstep ih =>
      rcases hstep with ⟨d, ha, hb⟩
      have hd := G.edge_endpoints_reachable d
      rw [ha, hb] at hd
      exact ih.trans hd

/-- Every connected incidence multigraph has at least one fewer edge than vertices. -/
theorem vertexCard_le_edgeCount_add_one_of_incidence_paths
    (hnonempty : Nonempty G.Vertex)
    (hconn : ∀ x y : G.Vertex, Relation.ReflTransGen
      (fun a b => ∃ d : G.Dart, G.vertex d = a ∧ G.vertex (G.edgeFlip d) = b) x y) :
    Fintype.card G.Vertex ≤ G.edgeCount + 1 := by
  letI := hnonempty
  have hc : G.toSimpleGraph.Connected :=
    ⟨fun x y => G.incidencePath_reachable (hconn x y)⟩
  have hv := hc.card_vert_le_card_edgeSet_add_one
  have he := G.simple_edgeSet_card_le
  rw [Nat.card_eq_fintype_card] at hv
  omega

def Adjacent (x y : G.Vertex) : Prop :=
  ∃ d : G.Dart, G.vertex d = x ∧ G.vertex (G.edgeFlip d) = y

def Reachable : G.Vertex → G.Vertex → Prop := Relation.ReflTransGen G.Adjacent

/-- Connectivity includes nonemptiness and paths in the actual incidence graph. -/
def Connected : Prop := Nonempty G.Vertex ∧ ∀ x y, G.Reachable x y

theorem vertexCard_le_edgeCount_add_one (h : G.Connected) :
    Fintype.card G.Vertex ≤ G.edgeCount + 1 :=
  G.vertexCard_le_edgeCount_add_one_of_incidence_paths h.1 h.2

theorem defect_ge_neg_one (h : G.Connected) : -1 ≤ G.defect := by
  have hv := G.vertexCard_le_edgeCount_add_one h
  unfold defect
  omega

theorem edgeCount_eq_vertexCard_of_all_degree_two
    (h : ∀ v, G.degree v = 2) : G.edgeCount = Fintype.card G.Vertex := by
  have hs := G.handshaking
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  apply Nat.mul_left_cancel (by decide : 0 < 2)
  simpa [Nat.mul_comm] using hs.symm

/-- A positive-defect graph of minimum degree two has a vertex to survive
degree-two suppression. -/
theorem exists_degree_ge_three_of_minDegree_two_of_defect_pos
    (hmin : ∀ v, 2 ≤ G.degree v) (hpos : 0 < G.defect) :
    ∃ v, 3 ≤ G.degree v := by
  by_contra h
  have htwo : ∀ v, G.degree v = 2 := by
    intro v
    have hn : ¬ 3 ≤ G.degree v := fun hv => h ⟨v, hv⟩
    have hm := hmin v
    omega
  have he := G.edgeCount_eq_vertexCard_of_all_degree_two htwo
  unfold defect at hpos
  omega

end FiniteMultigraph
end GinibreProducts.Ribbon

