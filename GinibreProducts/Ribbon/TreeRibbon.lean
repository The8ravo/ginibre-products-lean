import GinibreProducts.Ribbon.RibbonPruning
import GinibreProducts.Ribbon.FlagLeafConsequences
import GinibreProducts.Ribbon.TreeGraph
import GinibreProducts.Ribbon.TreeNormalForm

/-!
# Actual leaf reduction of ribbon trees

A connected incidence tree is reduced by honest ribbon leaf operations to
its last edge.  The last edge is kept: deleting it would discard its rooted
isolated vertex in a flag-only representation.  Composing the actual face
equivalences proves that the original ribbon tree has one face.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

noncomputable section

/-- A finite sequence of actual four-flag leaf deletions. -/
inductive FlagLeafReduction : FiniteOrientedRibbon → FiniteOrientedRibbon → Prop
  | refl (F) : FlagLeafReduction F F
  | leaf (F) (D : F.map.LocalLeafData) {H} :
      FlagLeafReduction (F.removeLeaf D) H → FlagLeafReduction F H

namespace FlagLeafReduction

theorem transport {F H : FiniteOrientedRibbon} (red : FlagLeafReduction F H) :
    Nonempty (RibbonPruningTransport F H) := by
  induction red with
  | refl F => exact ⟨RibbonPruningTransport.refl F⟩
  | leaf F D _ ih =>
      obtain ⟨t⟩ := ih
      exact ⟨(F.leafTransport D).trans t⟩

theorem faceEquiv {F H : FiniteOrientedRibbon} (red : FlagLeafReduction F H) :
    Nonempty (F.map.Face ≃ H.map.Face) := by
  obtain ⟨t⟩ := red.transport
  exact ⟨t.faces⟩

end FlagLeafReduction

namespace FiniteOrientedRibbon

theorem edgeCount_pos_of_connected (F : FiniteOrientedRibbon)
    (hconn : F.graph.Connected) : 0 < F.graph.edgeCount := by
  obtain ⟨v⟩ := hconn.1
  obtain ⟨f, _⟩ := Quotient.exists_rep v
  have hd : 0 < Fintype.card F.graph.Dart :=
    Fintype.card_pos_iff.mpr ⟨Quotient.mk F.map.halfedgeSetoid f⟩
  have h := F.graph.card_dart_eq_two_mul_edgeCount
  omega

/-- A ribbon tree is reduced to one actual edge while retaining its full
boundary, all face directions, and the inclusion of its surviving flags. -/
theorem exists_tree_leaf_reduction (F : FiniteOrientedRibbon)
    (hconn : F.graph.Connected) (hdefect : F.graph.defect = -1) :
    ∃ H : FiniteOrientedRibbon,
      FlagLeafReduction F H ∧ H.graph.Connected ∧ H.graph.defect = -1 ∧
        H.graph.edgeCount = 1 := by
  have main : ∀ n : ℕ, ∀ F : FiniteOrientedRibbon, F.graph.edgeCount = n →
      F.graph.Connected → F.graph.defect = -1 →
      ∃ H : FiniteOrientedRibbon,
        FlagLeafReduction F H ∧ H.graph.Connected ∧ H.graph.defect = -1 ∧
          H.graph.edgeCount = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro F hn hconn hdefect
        have hpos := F.edgeCount_pos_of_connected hconn
        by_cases hone : F.graph.edgeCount = 1
        · exact ⟨F, FlagLeafReduction.refl F, hconn, hdefect, hone⟩
        · have htwo : 2 ≤ F.graph.edgeCount := by omega
          obtain ⟨v, hv⟩ := F.graph.exists_degree_one_of_connected_of_defect_eq_neg_one
            hconn hdefect hpos
          have hhigh := F.graph.exists_degree_ge_two_of_connected_of_defect_eq_neg_one
            hconn hdefect htwo
          obtain ⟨D, _⟩ := F.map.exists_leafData_of_degree_one v hv hconn hhigh
          have hnext : (F.removeLeaf D).graph.Connected := D.map_graph_connected hconn
          have hdefNext : (F.removeLeaf D).graph.defect = -1 :=
            (D.map_defect hconn).trans hdefect
          have hsize := D.map_edgeCount_add_one hconn
          have hlt : (F.removeLeaf D).graph.edgeCount < n := by
            change D.map.toMultigraph.edgeCount + 1 = F.graph.edgeCount at hsize
            change D.map.toMultigraph.edgeCount < n
            omega
          obtain ⟨H, red, hc, hd, he⟩ := ih _ hlt (F.removeLeaf D) rfl hnext hdefNext
          exact ⟨H, FlagLeafReduction.leaf F D red, hc, hd, he⟩
  exact main _ F rfl hconn hdefect

/-- A connected actual ribbon tree has exactly one face, proved by actual
leaf deletion and the isolated-edge flag base. -/
theorem tree_faceEquiv_punit (F : FiniteOrientedRibbon)
    (hconn : F.graph.Connected) (hdefect : F.graph.defect = -1) :
    Nonempty (F.map.Face ≃ PUnit.{1}) := by
  obtain ⟨H, red, hc, hd, he⟩ := F.exists_tree_leaf_reduction hconn hdefect
  obtain ⟨e⟩ := red.faceEquiv
  have hflag : Nonempty H.Flag := H.map.oneEdge_nonempty he
  let c : H.Flag := Classical.choice hflag
  exact ⟨e.trans (H.map.tree_oneEdge_faceEquiv_punit hc hd he c)⟩

theorem tree_faceCard (F : FiniteOrientedRibbon)
    (hconn : F.graph.Connected) (hdefect : F.graph.defect = -1) :
    Nat.card F.map.Face = 1 := by
  obtain ⟨e⟩ := F.tree_faceEquiv_punit hconn hdefect
  exact (Nat.card_congr e).trans (by simp)

end FiniteOrientedRibbon
end
end GinibreProducts.Ribbon
