import GinibreProducts.Ribbon.Core
import Mathlib.Data.Fintype.Sum

/-! The two darts removed at a degree-two vertex, and the cardinality
identities for the surviving vertices and darts. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
namespace FiniteMultigraph

/-- Data for a legal single degree-two suppression.  The external hypotheses
exclude the connected component consisting of one isolated loop. -/
structure SuppressionData (G : FiniteMultigraph) where
  center : G.Vertex
  left : G.Dart
  right : G.Dart
  distinct : left ≠ right
  incident : ∀ d, G.vertex d = center ↔ d = left ∨ d = right
  left_external : G.vertex (G.edgeFlip left) ≠ center
  right_external : G.vertex (G.edgeFlip right) ≠ center

/-- In a connected graph with another vertex, a degree-two vertex cannot
carry a loop: its two incidences would exhaust its degree and isolate it. -/
theorem external_of_degree_two_connected (G : FiniteMultigraph) (v : G.Vertex)
    (hdegree : G.degree v = 2) (hconn : G.Connected)
    (hother : ∃ w : G.Vertex, w ≠ v) :
    ∀ d : G.Dart, G.vertex d = v → G.vertex (G.edgeFlip d) ≠ v := by
  classical
  intro d hd hfd
  let t : Finset G.Dart := Finset.univ.filter fun e => G.vertex e = v
  have ht : t.card = 2 := hdegree
  have hpair : ({d, G.edgeFlip d} : Finset G.Dart).card = 2 := by
    simp [(G.fixedpointfree d).symm]
  have hsub : ({d, G.edgeFlip d} : Finset G.Dart) ⊆ t := by
    intro e he
    rcases Finset.mem_insert.mp he with he | he
    · subst e
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩
    · have he' := Finset.mem_singleton.mp he
      subst e
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfd⟩
  have heq : ({d, G.edgeFlip d} : Finset G.Dart) = t :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hexhaust : ∀ e : G.Dart, G.vertex e = v → e = d ∨ e = G.edgeFlip d := by
    intro e he
    have hemem : e ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    rw [← heq] at hemem
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hemem
  have hclosed : ∀ x : G.Vertex, G.Adjacent v x → x = v := by
    intro x hx
    rcases hx with ⟨e, he, hfx⟩
    rcases hexhaust e he with he | he
    · subst e
      exact hfx.symm.trans hfd
    · subst e
      rw [G.edgeFlip_edgeFlip] at hfx
      exact hfx.symm.trans hd
  obtain ⟨w, hw⟩ := hother
  have hpath := hconn.2 v w
  change Relation.ReflTransGen G.Adjacent v w at hpath
  apply hw
  clear hw
  induction hpath with
  | refl => rfl
  | @tail x y hvx hxy ih =>
      apply hclosed y
      simpa only [ih] using hxy

/-- The suppression data can be extracted from the actual degree-two fiber. -/
theorem exists_suppressionData_of_degree_two (G : FiniteMultigraph)
    (v : G.Vertex) (hdegree : G.degree v = 2)
    (hexternal : ∀ d : G.Dart, G.vertex d = v →
      G.vertex (G.edgeFlip d) ≠ v) :
    ∃ D : SuppressionData G, D.center = v := by
  classical
  obtain ⟨a, b, hab, hfiber⟩ := Finset.card_eq_two.mp hdegree
  have hi : ∀ d : G.Dart, G.vertex d = v ↔ d = a ∨ d = b := by
    intro d
    have hm := Finset.ext_iff.mp hfiber d
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] using hm
  refine ⟨{
    center := v
    left := a
    right := b
    distinct := hab
    incident := hi
    left_external := hexternal a ((hi a).mpr (Or.inl rfl))
    right_external := hexternal b ((hi b).mpr (Or.inr rfl)) }, rfl⟩

/-- Any degree-two vertex in a connected graph with a vertex of degree at
least three admits the faithful suppression operation above. -/
theorem exists_suppressionData_of_degree_two_connected_high
    (G : FiniteMultigraph) (v : G.Vertex) (hdegree : G.degree v = 2)
    (hconn : G.Connected) (hhigh : ∃ w : G.Vertex, 3 ≤ G.degree w) :
    ∃ D : SuppressionData G, D.center = v := by
  apply G.exists_suppressionData_of_degree_two v hdegree
  apply G.external_of_degree_two_connected v hdegree hconn
  obtain ⟨w, hw⟩ := hhigh
  refine ⟨w, ?_⟩
  intro heq
  rw [heq, hdegree] at hw
  omega

/-- Removing the chosen vertex removes exactly one vertex. -/
theorem card_vertex_ne_add_one (G : FiniteMultigraph) (v : G.Vertex) :
    Fintype.card {w : G.Vertex // w ≠ v} + 1 = Fintype.card G.Vertex := by
  classical
  have hle := Fintype.card_subtype_le (fun w : G.Vertex => w = v)
  have hcard := Fintype.card_subtype_compl (fun w : G.Vertex => w = v)
  rw [Fintype.card_subtype_eq] at hle hcard
  change Fintype.card {w : G.Vertex // w ≠ v} = Fintype.card G.Vertex - 1 at hcard
  omega

/-- The incident fiber of a vertex with two specified, distinct darts has size two. -/
theorem card_incident_eq_two (G : FiniteMultigraph) (v : G.Vertex)
    (a b : G.Dart) (hab : a ≠ b)
    (hincident : ∀ d : G.Dart, G.vertex d = v ↔ d = a ∨ d = b) :
    Fintype.card {d : G.Dart // G.vertex d = v} = 2 := by
  classical
  calc
    Fintype.card {d : G.Dart // G.vertex d = v} =
        Fintype.card {d : G.Dart // d = a ∨ d = b} :=
      Fintype.card_congr (Equiv.subtypeEquivRight hincident)
    _ = 2 := Fintype.card_subtype_eq_or_eq_of_ne hab

/-- Removing all incidences at a degree-two vertex removes exactly two darts. -/
theorem card_dart_vertex_ne_add_two (G : FiniteMultigraph) (v : G.Vertex)
    (a b : G.Dart) (hab : a ≠ b)
    (hincident : ∀ d : G.Dart, G.vertex d = v ↔ d = a ∨ d = b) :
    Fintype.card {d : G.Dart // G.vertex d ≠ v} + 2 = Fintype.card G.Dart := by
  classical
  have hle := Fintype.card_subtype_le (fun d : G.Dart => G.vertex d = v)
  have hcard := Fintype.card_subtype_compl (fun d : G.Dart => G.vertex d = v)
  have hfiber := G.card_incident_eq_two v a b hab hincident
  rw [hfiber] at hle hcard
  change Fintype.card {d : G.Dart // G.vertex d ≠ v} = Fintype.card G.Dart - 2 at hcard
  omega

/-- A fixed-point-free edge involution converts a loss of two darts to one edge. -/
theorem edgeCount_add_one_of_card_dart_add_two (G H : FiniteMultigraph)
    (hD : Fintype.card H.Dart + 2 = Fintype.card G.Dart) :
    H.edgeCount + 1 = G.edgeCount := by
  have hG := G.card_dart_eq_two_mul_edgeCount
  have hH := H.card_dart_eq_two_mul_edgeCount
  omega

/-- Losing one vertex and two darts preserves the edge--vertex defect. -/
theorem defect_eq_of_card_vertex_add_one_of_card_dart_add_two (G H : FiniteMultigraph)
    (hV : Fintype.card H.Vertex + 1 = Fintype.card G.Vertex)
    (hD : Fintype.card H.Dart + 2 = Fintype.card G.Dart) :
    H.defect = G.defect := by
  have hE := G.edgeCount_add_one_of_card_dart_add_two H hD
  unfold defect
  omega

end FiniteMultigraph
end GinibreProducts.Ribbon
