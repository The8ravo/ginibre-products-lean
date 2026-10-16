import GinibreProducts.Ribbon.EdgeSubdivisionVertices
import GinibreProducts.Ribbon.EdgeSubdivisionOrder
import GinibreProducts.Ribbon.FlagSuppressionReduction

/-! # The explicit subdivision lies in the actual suppression sector

A connected prescribed core of minimum degree three gives a connected
expanded graph of minimum degree two and positive defect. Consequently
the actual degree-two suppression theorem applies to the constructed map.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon

noncomputable section

namespace FiniteMultigraph

theorem defect_pos_of_minDegree_two_of_exists_high (G : FiniteMultigraph)
    (hmin : ∀ v, 2 ≤ G.degree v) (hhigh : ∃ v, 2 < G.degree v) :
    0 < G.defect := by
  obtain ⟨v, hv⟩ := hhigh
  have hs : (∑ _w : G.Vertex, (2 : ℕ)) < ∑ w, G.degree w :=
    Finset.sum_lt_sum (fun w _ => hmin w) ⟨v, Finset.mem_univ v, hv⟩
  have hcard : 2 * Fintype.card G.Vertex < 2 * G.edgeCount := by
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm,
      G.handshaking] using hs
  have hnat : Fintype.card G.Vertex < G.edgeCount := by omega
  unfold defect
  exact sub_pos.mpr (by exact_mod_cast hnat)

end FiniteMultigraph

namespace SignedPairing

variable {α : Type} [Fintype α] (P : SignedPairing α) (ℓ : α → ℕ)
    (hpairLength : ∀ a, ℓ (P.partner a) = ℓ a)
    (hpos : ∀ a, 0 < ℓ a) (next : Equiv.Perm α)
    (σ : EdgeSubdivisionSlots ℓ → Bool)
    (hσ : P.EdgeSubdivisionSigns ℓ hpairLength σ)

def edgeSubdivisionRibbon : FiniteOrientedRibbon :=
  FiniteOrientedRibbon.ofMap
    (P.edgeSubdivisionMap ℓ hpairLength hpos next σ)
    ((P.edgeSubdivisionPairing ℓ hpairLength σ).faceOrientation
      (edgeSubdivisionNext ℓ hpos next))

include hσ in
theorem edgeSubdivision_defect_pos
    (hc : (P.flagMap next).toMultigraph.Connected)
    (hmin : ∀ v, 3 ≤ (P.flagMap next).toMultigraph.degree v) :
    0 < (P.edgeSubdivisionRibbon ℓ hpairLength hpos next σ).graph.defect := by
  apply FiniteMultigraph.defect_pos_of_minDegree_two_of_exists_high
  · exact P.edgeSubdivision_minDegree_two ℓ hpairLength hpos next σ hσ hmin
  · obtain ⟨v⟩ := hc.1
    obtain ⟨f, rfl⟩ := Quotient.exists_rep v
    refine ⟨Quotient.mk
      (P.edgeSubdivisionMap ℓ hpairLength hpos next σ).vertexSetoid
      (edgeSubdivisionFlagEmbedding ℓ hpos f), ?_⟩
    change 2 < (P.edgeSubdivisionMap ℓ hpairLength hpos next σ).toMultigraph.degree _
    rw [← P.edgeSubdivision_endpoint_degree ℓ hpairLength hpos next σ hσ]
    exact Nat.lt_of_lt_of_le (by decide) (hmin _)

include hσ in
/-- This supplies a strict actual reduction, derived from the explicit
construction rather than assumed as reconstruction data. -/
theorem edgeSubdivision_exists_actual_suppression
    (hc : (P.flagMap next).toMultigraph.Connected)
    (hmin : ∀ v, 3 ≤ (P.flagMap next).toMultigraph.degree v) :
    ∃ C : FiniteOrientedRibbon,
      FlagSuppressionReduction (P.edgeSubdivisionRibbon ℓ hpairLength hpos next σ) C ∧
      C.graph.Connected ∧ (∀ v, 3 ≤ C.graph.degree v) :=
  (P.edgeSubdivisionRibbon ℓ hpairLength hpos next σ).exists_suppression_to_minDegree_three
    (P.edgeSubdivision_graph_connected ℓ hpairLength hpos next σ hσ hc)
    (P.edgeSubdivision_minDegree_two ℓ hpairLength hpos next σ hσ hmin)
    (P.edgeSubdivision_defect_pos ℓ hpairLength hpos next σ hσ hc hmin)

end SignedPairing

end

end GinibreProducts.Ribbon
