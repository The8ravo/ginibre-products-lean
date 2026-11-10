import GinibreProducts.Ribbon.EdgeSubdivisionRecovery
import GinibreProducts.Ribbon.MarkedSuppressionNaturality

/-! # Subdivision recovery with marked degree-two vertices retained

Only unmarked degree-two vertices are suppressed.  The original core may
itself have marked degree-two vertices; all indexed corner flags are
preserved by the recovered three-involution isomorphism.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.SignedPairing
noncomputable section

private theorem defect_pos_of_minDegree_two_of_exists_high (G : FiniteMultigraph)
    (hmin : ∀ v, 2 ≤ G.degree v) (hhigh : ∃ v, 2 < G.degree v) :
    0 < G.defect := by
  obtain ⟨v, hv⟩ := hhigh
  have hs : (∑ _w : G.Vertex, (2 : ℕ)) < ∑ w, G.degree w :=
    Finset.sum_lt_sum (fun w _ => hmin w) ⟨v, Finset.mem_univ v, hv⟩
  have hcard : 2 * Fintype.card G.Vertex < 2 * G.edgeCount := by
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm,
      G.handshaking] using hs
  have hnat : Fintype.card G.Vertex < G.edgeCount := by omega
  unfold FiniteMultigraph.defect
  exact sub_pos.mpr (by exact_mod_cast hnat)

variable {α : Type} [Fintype α] (P : SignedPairing α) (ℓ : α → ℕ)
    (hpairLength : ∀ a, ℓ (P.partner a) = ℓ a)
    (hpos : ∀ a, 0 < ℓ a) (next : Equiv.Perm α)
    (σ : EdgeSubdivisionSlots ℓ → Bool)
    (hσ : P.EdgeSubdivisionSigns ℓ hpairLength σ)

include hσ in
theorem edgeSubdivision_minDegree_two_of_minDegree_two
    (hmin : ∀ v, 2 ≤ (P.flagMap next).toMultigraph.degree v) :
    ∀ v, 2 ≤ (P.edgeSubdivisionRibbon ℓ hpairLength hpos next σ).graph.degree v := by
  change ∀ v, 2 ≤ (P.edgeSubdivisionMap ℓ hpairLength hpos next σ).toMultigraph.degree v
  intro v
  induction v using Quotient.inductionOn with
  | h f =>
    by_cases hf : f ∈ Set.range (edgeSubdivisionFlagEmbedding ℓ hpos)
    · obtain ⟨g, rfl⟩ := hf
      rw [← P.edgeSubdivision_endpoint_degree ℓ hpairLength hpos next σ hσ]
      exact hmin _
    · rw [P.edgeSubdivision_degree_of_not_endpoint ℓ hpairLength hpos next σ hσ f hf]

include hσ in
/-- An endpoint is exactly a high vertex or a vertex carrying an original
marked corner.  This includes every marked bivalent vertex. -/
theorem edgeSubdivision_high_or_marked_iff_endpoint {s : ℕ}
    (marks : Fin s → P.Flag)
    (hmin : ∀ v, 2 ≤ (P.flagMap next).toMultigraph.degree v)
    (htwo : ∀ v, (P.flagMap next).toMultigraph.degree v = 2 →
      ∃ j : Fin s, (Quotient.mk (P.flagMap next).vertexSetoid (marks j) :
        (P.flagMap next).Vertex) = v)
    (f : EdgeSubdivisionSlots ℓ × Bool) :
    (3 ≤ (P.edgeSubdivisionRibbon ℓ hpairLength hpos next σ).graph.degree
        (Quotient.mk (P.edgeSubdivisionMap ℓ hpairLength hpos next σ).vertexSetoid f) ∨
      ∃ j : Fin s, (Quotient.mk
        (P.edgeSubdivisionMap ℓ hpairLength hpos next σ).vertexSetoid
        (edgeSubdivisionFlagEmbedding ℓ hpos (marks j)) :
          (P.edgeSubdivisionMap ℓ hpairLength hpos next σ).Vertex) =
        Quotient.mk (P.edgeSubdivisionMap ℓ hpairLength hpos next σ).vertexSetoid f) ↔
      f ∈ Set.range (edgeSubdivisionFlagEmbedding ℓ hpos) := by
  let e := P.edgeSubdivisionCornerStripEmbedding ℓ hpairLength hpos next σ hσ
  constructor
  · rintro (hhigh | ⟨j, hj⟩)
    · by_contra hf
      change 3 ≤ (P.edgeSubdivisionMap ℓ hpairLength hpos next σ).toMultigraph.degree _
        at hhigh
      rw [P.edgeSubdivision_degree_of_not_endpoint ℓ hpairLength hpos next σ hσ f hf]
        at hhigh
      omega
    · exact (e.vertex_range_iff (Quotient.exact hj)).mp ⟨marks j, rfl⟩
  · rintro ⟨g, rfl⟩
    by_cases hdegree : (P.flagMap next).toMultigraph.degree
        (Quotient.mk (P.flagMap next).vertexSetoid g) = 2
    · right
      obtain ⟨j, hj⟩ := htwo _ hdegree
      exact ⟨j, Quotient.sound (e.vertex_map (Quotient.exact hj))⟩
    · left
      change 3 ≤ (P.edgeSubdivisionMap ℓ hpairLength hpos next σ).toMultigraph.degree _
      rw [← P.edgeSubdivision_endpoint_degree ℓ hpairLength hpos next σ hσ]
      have := hmin (Quotient.mk (P.flagMap next).vertexSetoid g)
      omega

include hσ in
/-- Every completed mark-preserving suppression has the exact original
endpoint carrier; no minimum-degree-three hypothesis is needed. -/
theorem edgeSubdivision_recovered_marked_carrier {s : ℕ}
    (marks : Fin s → P.Flag)
    (hmin : ∀ v, 2 ≤ (P.flagMap next).toMultigraph.degree v)
    (htwo : ∀ v, (P.flagMap next).toMultigraph.degree v = 2 →
      ∃ j : Fin s, (Quotient.mk (P.flagMap next).vertexSetoid (marks j) :
        (P.flagMap next).Vertex) = v)
    {C : FiniteOrientedRibbon}
    (marksC : Fin s → C.Flag)
    (t : RibbonSuppressionTransport
      (P.edgeSubdivisionRibbon ℓ hpairLength hpos next σ) C)
    (ht : t.IsDegreeTwoSuppression)
    (hmarks : ∀ j, t.inclusion (marksC j) =
      edgeSubdivisionFlagEmbedding ℓ hpos (marks j))
    (htwoC : ∀ v : C.graph.Vertex, C.graph.degree v = 2 →
      ∃ j : Fin s, (Quotient.mk C.map.vertexSetoid (marksC j) : C.map.Vertex) = v) :
    Set.range t.inclusion = Set.range (edgeSubdivisionFlagEmbedding ℓ hpos) := by
  ext f
  exact (ht.marked_flag_range_iff
    (fun j => edgeSubdivisionFlagEmbedding ℓ hpos (marks j)) marksC hmarks
    (P.edgeSubdivision_minDegree_two_of_minDegree_two ℓ hpairLength hpos next σ hσ hmin)
    htwoC f).trans
      (P.edgeSubdivision_high_or_marked_iff_endpoint ℓ hpairLength hpos next σ hσ
        marks hmin htwo f)

include hσ in
/-- Actual unmarked bivalent suppression recovers the marked original
core, including its twists, boundary directions and exact corner marks. -/
theorem edgeSubdivision_exists_marked_recovery {s : ℕ}
    (marks : Fin s → P.Flag)
    (hc : (P.flagMap next).toMultigraph.Connected)
    (hmin : ∀ v, 2 ≤ (P.flagMap next).toMultigraph.degree v)
    (hdef : 0 < (P.flagMap next).toMultigraph.defect)
    (htwo : ∀ v, (P.flagMap next).toMultigraph.degree v = 2 →
      ∃ j : Fin s, (Quotient.mk (P.flagMap next).vertexSetoid (marks j) :
        (P.flagMap next).Vertex) = v) :
    ∃ (C : FiniteOrientedRibbon) (marksC : Fin s → C.Flag),
      MarkedFlagSuppressionReduction
        (P.edgeSubdivisionRibbon ℓ hpairLength hpos next σ)
        (fun j => edgeSubdivisionFlagEmbedding ℓ hpos (marks j)) C marksC ∧
      C.graph.Connected ∧ (∀ v, 2 ≤ C.graph.degree v) ∧
      (∀ v : C.graph.Vertex, C.graph.degree v = 2 →
        ∃ j : Fin s, (Quotient.mk C.map.vertexSetoid (marksC j) : C.map.Vertex) = v) ∧
      ∃ (t : RibbonSuppressionTransport
          (P.edgeSubdivisionRibbon ℓ hpairLength hpos next σ) C)
        (e : FlagIso C.map (P.flagMap next)),
        t.IsDegreeTwoSuppression ∧
        (∀ j, e.equiv (marksC j) = marks j) ∧
        (∀ f, (e.equiv f).2 = C.orientation.endpoint f) ∧
        ∀ f, t.inclusion f = edgeSubdivisionFlagEmbedding ℓ hpos (e.equiv f) := by
  let B := P.edgeSubdivisionRibbon ℓ hpairLength hpos next σ
  have hminB := P.edgeSubdivision_minDegree_two_of_minDegree_two
    ℓ hpairLength hpos next σ hσ hmin
  have hconnB := P.edgeSubdivision_graph_connected ℓ hpairLength hpos next σ hσ hc
  have hposB : 0 < B.graph.defect := by
    apply defect_pos_of_minDegree_two_of_exists_high B.graph hminB
    obtain ⟨v, hv⟩ :=
      (P.flagMap next).toMultigraph.exists_degree_ge_three_of_minDegree_two_of_defect_pos
        hmin hdef
    obtain ⟨f, rfl⟩ := Quotient.exists_rep v
    refine ⟨Quotient.mk
      (P.edgeSubdivisionMap ℓ hpairLength hpos next σ).vertexSetoid
      (edgeSubdivisionFlagEmbedding ℓ hpos f), ?_⟩
    change 2 < (P.edgeSubdivisionMap ℓ hpairLength hpos next σ).toMultigraph.degree _
    rw [← P.edgeSubdivision_endpoint_degree ℓ hpairLength hpos next σ hσ]
    omega
  obtain ⟨C, marksC, red, hmarkedC⟩ :=
    B.exists_markPreserving_suppression
      (fun j => edgeSubdivisionFlagEmbedding ℓ hpos (marks j)) hconnB hminB hposB
  obtain ⟨t, ht, hm⟩ := red.transport_with_degree_history
  let hcarrier := P.edgeSubdivision_recovered_marked_carrier
    ℓ hpairLength hpos next σ hσ marks hmin htwo marksC t ht hm hmarkedC
  let e := edgeSubdivisionCoreFlagIso P ℓ hpairLength hpos next σ hσ t hcarrier
    ht.isSuppression.firstReturnCompatible
  refine ⟨C, marksC, red, red.forget.connected_result hconnB,
    red.forget.minDegree_two_result hminB, hmarkedC, t, e, ht, ?_, ?_, ?_⟩
  · intro j
    apply (edgeSubdivisionFlagEmbedding ℓ hpos).injective
    exact (edgeSubdivisionCoreEquiv_inclusion
      P ℓ hpairLength hpos next σ t hcarrier (marksC j)).trans (hm j)
  · exact edgeSubdivisionCoreEquiv_endpoint P ℓ hpairLength hpos next σ t hcarrier
  · intro f
    exact (edgeSubdivisionCoreEquiv_inclusion P ℓ hpairLength hpos next σ t hcarrier f).symm

end
end GinibreProducts.Ribbon.SignedPairing
