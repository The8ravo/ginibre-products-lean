import GinibreProducts.Ribbon.RibbonPruning
import GinibreProducts.Ribbon.FlagLeafConsequences
import GinibreProducts.Ribbon.TreeGraph

/-! A ribbon tree has one face. Deleting a leaf preserves the face quotient.
On the last edge the face and edge quotients agree. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

namespace FlagMap

variable {α : Type} (M : FlagMap α) [Fintype α]

theorem tree_oneEdge_r1_eq_r2
    (hconn : M.toMultigraph.Connected) (hdefect : M.toMultigraph.defect = -1)
    (hedge : M.toMultigraph.edgeCount = 1) (f : α) : M.r1 f = M.r2 f :=
  M.r1_eq_r2_of_degree_one f
    (M.toMultigraph.degree_eq_one_of_connected_of_edgeCount_eq_one_of_defect_eq_neg_one
      hconn hedge hdefect _)

end FlagMap

namespace FiniteOrientedRibbon

theorem edgeCount_pos_of_connected (F : FiniteOrientedRibbon)
    (hconn : F.graph.Connected) : 0 < F.graph.edgeCount := by
  obtain ⟨v⟩ := hconn.1
  obtain ⟨f, _⟩ := Quotient.exists_rep v
  have hd : 0 < Fintype.card F.graph.Dart :=
    Fintype.card_pos_iff.mpr ⟨Quotient.mk F.map.halfedgeSetoid f⟩
  have h := F.graph.card_dart_eq_two_mul_edgeCount
  omega

theorem tree_faceEquiv_punit (F : FiniteOrientedRibbon)
    (hconn : F.graph.Connected) (hdefect : F.graph.defect = -1) :
    Nonempty (F.map.Face ≃ PUnit.{1}) := by
  have hpos := F.edgeCount_pos_of_connected hconn
  by_cases hone : F.graph.edgeCount = 1
  · have hquot : F.map.faceSetoid = F.map.edgeSetoid := by
      have hmoves : F.map.r1 = F.map.r2 := Equiv.ext
        (F.map.tree_oneEdge_r1_eq_r2 hconn hdefect hone)
      unfold FlagMap.faceSetoid FlagMap.edgeSetoid
      rw [hmoves]
    have hcard : Nat.card F.map.Face = 1 := by
      change Nat.card (Quotient F.map.faceSetoid) = 1
      rw [hquot]
      exact F.map.natCard_edge_eq_edgeCount.trans hone
    obtain ⟨hsub, ⟨f⟩⟩ := Nat.card_eq_one_iff_unique.mp hcard
    letI : Subsingleton F.map.Face := hsub
    letI : Unique F.map.Face := uniqueOfSubsingleton f
    exact ⟨Equiv.equivPUnit _⟩
  · have htwo : 2 ≤ F.graph.edgeCount := by omega
    obtain ⟨v, hv⟩ :=
      F.graph.exists_degree_one_of_connected_of_defect_eq_neg_one hconn hdefect hpos
    have hhigh := F.graph.exists_degree_ge_two_of_defect_eq_neg_one hdefect htwo
    obtain ⟨D, _⟩ := F.map.exists_leafData_of_degree_one v hv hconn hhigh
    obtain ⟨e⟩ := (F.removeLeaf D).tree_faceEquiv_punit (D.map_graph_connected hconn)
      ((D.map_defect hconn).trans hdefect)
    exact ⟨D.faceEquiv.trans e⟩
termination_by F.graph.edgeCount
decreasing_by
  exact Nat.lt_of_succ_le (D.map_edgeCount_add_one hconn).le

theorem tree_faceCard (F : FiniteOrientedRibbon)
    (hconn : F.graph.Connected) (hdefect : F.graph.defect = -1) :
    Nat.card F.map.Face = 1 := by
  obtain ⟨e⟩ := F.tree_faceEquiv_punit hconn hdefect
  exact (Nat.card_congr e).trans (by simp)

end FiniteOrientedRibbon
end GinibreProducts.Ribbon
