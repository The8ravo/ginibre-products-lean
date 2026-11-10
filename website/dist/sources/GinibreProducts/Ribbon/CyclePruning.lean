import GinibreProducts.Ribbon.PruningHistory
import GinibreProducts.Ribbon.CycleFlagModel

/-! A connected zero-defect ribbon has one or two faces, according to
the flag holonomy of its degree-two core. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon

namespace FiniteMultigraph

/-- A zero-defect graph of minimum degree two has exact degree two at
every vertex, by its actual incidence handshaking identity. -/
theorem degree_eq_two_of_minDegree_two_of_defect_eq_zero
    (G : FiniteMultigraph) (hmin : ∀ v : G.Vertex, 2 ≤ G.degree v)
    (hdefect : G.defect = 0) (v : G.Vertex) : G.degree v = 2 := by
  have he : G.edgeCount = Fintype.card G.Vertex := by
    unfold defect at hdefect
    omega
  have hle : ∀ w ∈ (Finset.univ : Finset G.Vertex), (2 : ℕ) ≤ G.degree w :=
    fun w _ => hmin w
  have hsum : (∑ _ : G.Vertex, (2 : ℕ)) = ∑ w, G.degree w := by
    rw [G.handshaking, he]
    simp [Nat.mul_comm]
  exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum v (Finset.mem_univ v)).symm

end FiniteMultigraph

namespace FiniteOrientedRibbon

theorem zeroDefect_faceCard_eq_one_or_two (F : FiniteOrientedRibbon)
    (hconn : F.graph.Connected) (hdefect : F.graph.defect = 0) :
    Nat.card F.map.Face = 1 ∨ Nat.card F.map.Face = 2 := by
  have hfull := (F.graph.connected_iff_isInducedConnected_univ).mp hconn
  have hmore : Fintype.card F.graph.Vertex ≤ F.graph.edgeCount := by
    unfold FiniteMultigraph.defect at hdefect
    omega
  have hne := F.graph.twoCoreVertices_nonempty_of_connected_edgeCard_ge_vertexCard
    hfull hmore
  obtain ⟨H, t, e, _hv, _hd, _history, hmin, hdef⟩ :=
    F.exists_ribbon_twoCore_with_history hconn hne
  have hconnH : H.graph.Connected :=
    e.symm.connected_map (F.graph.inducedGraph_connected _
      (F.graph.twoCore_isInducedConnected hfull hne))
  have hzero : H.graph.defect = 0 := hdef.trans hdefect
  have hdegree := H.graph.degree_eq_two_of_minDegree_two_of_defect_eq_zero hmin hzero
  obtain ⟨v⟩ := hconnH.1
  obtain ⟨root, _⟩ := Quotient.exists_rep (show H.map.Vertex from v)
  rw [Nat.card_congr t.faces, H.map.degreeTwoCycleFace_card hdegree hconnH root]
  cases H.map.degreeTwoCycleHolonomy root <;> simp

end FiniteOrientedRibbon
end GinibreProducts.Ribbon
