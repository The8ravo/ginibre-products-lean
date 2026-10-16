import GinibreProducts.Ribbon.Core
import Mathlib.Logic.Equiv.Basic

/-! Incidence isomorphisms preserve the actual vertices, darts, supporting-vertex map, and edge involution. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FiniteMultigraph

/-- A bijection on vertices and incidences preserving their two structure
maps.  Distinct loops and parallel edges retain their incidences. -/
structure IncidenceEquiv (G H : FiniteMultigraph) where
  vertices : G.Vertex ≃ H.Vertex
  darts : G.Dart ≃ H.Dart
  vertex_commutes : ∀ d, vertices (G.vertex d) = H.vertex (darts d)
  flip_commutes : ∀ d, darts (G.edgeFlip d) = H.edgeFlip (darts d)

namespace IncidenceEquiv

variable {G H : FiniteMultigraph} (e : IncidenceEquiv G H)

def refl (G : FiniteMultigraph) : IncidenceEquiv G G where
  vertices := Equiv.refl _
  darts := Equiv.refl _
  vertex_commutes _ := rfl
  flip_commutes _ := rfl

def trans {K : FiniteMultigraph} (f : IncidenceEquiv H K) : IncidenceEquiv G K where
  vertices := e.vertices.trans f.vertices
  darts := e.darts.trans f.darts
  vertex_commutes d := by
    change f.vertices (e.vertices (G.vertex d)) = K.vertex (f.darts (e.darts d))
    rw [e.vertex_commutes, f.vertex_commutes]
  flip_commutes d := by
    change f.darts (e.darts (G.edgeFlip d)) = K.edgeFlip (f.darts (e.darts d))
    rw [e.flip_commutes, f.flip_commutes]

def symm : IncidenceEquiv H G where
  vertices := e.vertices.symm
  darts := e.darts.symm
  vertex_commutes d := by
    apply e.vertices.injective
    rw [e.vertices.apply_symm_apply, e.vertex_commutes,
      e.darts.apply_symm_apply]
  flip_commutes d := by
    apply e.darts.injective
    rw [e.darts.apply_symm_apply, e.flip_commutes,
      e.darts.apply_symm_apply]

private theorem induced_dart_pred (S : Finset G.Vertex) (T : Finset H.Vertex)
    (hST : ∀ v, v ∈ S ↔ e.vertices v ∈ T) (d : G.Dart) :
    (G.vertex d ∈ S ∧ G.vertex (G.edgeFlip d) ∈ S) ↔
      (H.vertex (e.darts d) ∈ T ∧ H.vertex (H.edgeFlip (e.darts d)) ∈ T) := by
  rw [← e.flip_commutes d, ← e.vertex_commutes d,
    ← e.vertex_commutes (G.edgeFlip d)]
  exact and_congr (hST _) (hST _)

/-- Restriction preserves the actual vertex and incidence bijections. -/
noncomputable def induced (S : Finset G.Vertex) (T : Finset H.Vertex)
    (hST : ∀ v, v ∈ S ↔ e.vertices v ∈ T) :
    IncidenceEquiv (G.inducedGraph S) (H.inducedGraph T) where
  vertices := e.vertices.subtypeEquiv hST
  darts := e.darts.subtypeEquiv (e.induced_dart_pred S T hST)
  vertex_commutes d := by
    apply Subtype.ext
    exact e.vertex_commutes d.val
  flip_commutes d := by
    apply Subtype.ext
    exact e.flip_commutes d.val

/-- The full induced graph is the original graph with explicit membership proofs. -/
noncomputable def induced_univ (G : FiniteMultigraph) :
    IncidenceEquiv G (G.inducedGraph Finset.univ) where
  vertices :=
    { toFun := fun v => ⟨v, Finset.mem_univ _⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl }
  darts :=
    { toFun := fun d => ⟨d, Finset.mem_univ _, Finset.mem_univ _⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl }
  vertex_commutes _ := Subtype.ext rfl
  flip_commutes _ := Subtype.ext rfl

include e

theorem card_vertex_eq : Fintype.card G.Vertex = Fintype.card H.Vertex :=
  Fintype.card_congr e.vertices

theorem card_dart_eq : Fintype.card G.Dart = Fintype.card H.Dart :=
  Fintype.card_congr e.darts

theorem edgeCount_eq : G.edgeCount = H.edgeCount := by
  have hG := G.card_dart_eq_two_mul_edgeCount
  have hH := H.card_dart_eq_two_mul_edgeCount
  have hd := e.card_dart_eq
  omega

theorem defect_eq : G.defect = H.defect := by
  unfold defect
  rw [e.edgeCount_eq, e.card_vertex_eq]

theorem degree_eq (v : G.Vertex) : G.degree v = H.degree (e.vertices v) := by
  classical
  unfold degree
  apply Finset.card_bij (fun d _ => e.darts d)
  · intro d hd
    have hv : G.vertex d = v := (Finset.mem_filter.mp hd).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← e.vertex_commutes d, hv]
  · intro d _ d' _ h
    exact e.darts.injective h
  · intro d hd
    have hv : H.vertex d = e.vertices v := (Finset.mem_filter.mp hd).2
    refine ⟨e.darts.symm d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      e.darts.apply_symm_apply d⟩
    apply e.vertices.injective
    rw [e.vertex_commutes, e.darts.apply_symm_apply]
    exact hv

theorem adjacent_map {v w : G.Vertex} (h : G.Adjacent v w) :
    H.Adjacent (e.vertices v) (e.vertices w) := by
  rcases h with ⟨d, hd, hfd⟩
  refine ⟨e.darts d, ?_, ?_⟩
  · rw [← e.vertex_commutes d, hd]
  · rw [← e.flip_commutes d, ← e.vertex_commutes, hfd]

theorem connected_map (h : G.Connected) : H.Connected := by
  refine ⟨?_, ?_⟩
  · obtain ⟨v⟩ := h.1
    exact ⟨e.vertices v⟩
  · intro v w
    change Relation.ReflTransGen H.Adjacent v w
    have hp := h.2 (e.vertices.symm v) (e.vertices.symm w)
    change Relation.ReflTransGen G.Adjacent (e.vertices.symm v) (e.vertices.symm w) at hp
    have ht := Relation.ReflTransGen.lift e.vertices
      (fun _ _ ha => e.adjacent_map ha) _ _ hp
    change Relation.ReflTransGen H.Adjacent
      (e.vertices (e.vertices.symm v)) (e.vertices (e.vertices.symm w)) at ht
    simpa only [Equiv.apply_symm_apply] using ht

end IncidenceEquiv
end GinibreProducts.Ribbon.FiniteMultigraph


