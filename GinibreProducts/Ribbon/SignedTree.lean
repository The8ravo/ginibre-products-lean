import GinibreProducts.Ribbon.SignedLeaf
import GinibreProducts.Ribbon.FlagIsoIncidence
import GinibreProducts.Ribbon.TreeRibbon

/-!
# Opposite matrix directions in an actual ribbon tree

The proof deletes an actual adjacent paired boundary occurrence and uses
the literal signed-pairing presentation of the surviving ribbon.  It stops
at the last edge.  Neither noncrossing nor opposite transpose directions
are hypotheses of the induction.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

noncomputable section
attribute [local instance] Classical.propDecidable

namespace FlagMap.LocalLeafData

variable {α : Type} [Fintype α] {P : SignedPairing α} {next : Equiv.Perm α}
    (D : (P.flagMap next).LocalLeafData) (a : α) (hc : D.c = (a, true))

/-- The graph of the restricted literal pairing is the graph of the actual
four-flag deletion, through the same surviving occurrence labels. -/
def signedSurvivorIncidence :
    FiniteMultigraph.IncidenceEquiv D.map.toMultigraph
      ((P.survivingPairing a).flagMap (D.survivingNext a hc)).toMultigraph :=
  (D.signedFlagIso a hc).incidenceEquiv

theorem signed_survivor_connected
    (hconn : (P.flagMap next).toMultigraph.Connected) :
    ((P.survivingPairing a).flagMap (D.survivingNext a hc)).toMultigraph.Connected :=
  (D.signedSurvivorIncidence a hc).connected_map (D.map_graph_connected hconn)

theorem signed_survivor_defect
    (hconn : (P.flagMap next).toMultigraph.Connected) :
    ((P.survivingPairing a).flagMap (D.survivingNext a hc)).toMultigraph.defect =
      (P.flagMap next).toMultigraph.defect :=
  (D.signedSurvivorIncidence a hc).defect_eq.symm.trans (D.map_defect hconn)

theorem signed_survivor_edgeCount_add_one
    (hconn : (P.flagMap next).toMultigraph.Connected) :
    ((P.survivingPairing a).flagMap (D.survivingNext a hc)).toMultigraph.edgeCount + 1 =
      (P.flagMap next).toMultigraph.edgeCount := by
  rw [← (D.signedSurvivorIncidence a hc).edgeCount_eq]
  exact D.map_edgeCount_add_one hconn

end FlagMap.LocalLeafData

namespace SignedPairing

variable {α : Type} [Fintype α] (P : SignedPairing α) (next : Equiv.Perm α)

/-- Every tree with at least two edges has an actual boundary leaf,
presented at the ending flag of its first side. -/
theorem exists_tree_end_leaf_data
    (hconn : (P.flagMap next).toMultigraph.Connected)
    (hdefect : (P.flagMap next).toMultigraph.defect = -1)
    (htwo : 2 ≤ (P.flagMap next).toMultigraph.edgeCount) :
    ∃ D : (P.flagMap next).LocalLeafData, ∃ a : α, D.c = (a, true) := by
  have hpos : 0 < (P.flagMap next).toMultigraph.edgeCount := by omega
  obtain ⟨v, hv⟩ :=
    (P.flagMap next).toMultigraph.exists_degree_one_of_connected_of_defect_eq_neg_one
      hconn hdefect hpos
  have hhigh :=
    (P.flagMap next).toMultigraph.exists_degree_ge_two_of_connected_of_defect_eq_neg_one
      hconn hdefect htwo
  obtain ⟨D, _⟩ := (P.flagMap next).exists_leafData_of_degree_one v hv hconn hhigh
  exact D.exists_end_presentation

/-- In a connected signed ribbon tree every glued pair has opposite
transpose directions.  This conclusion is derived from actual leaf
deletion and the isolated-edge normal form. -/
theorem opposite_transpose_of_tree
    (hconn : (P.flagMap next).toMultigraph.Connected)
    (hdefect : (P.flagMap next).toMultigraph.defect = -1) :
    ∀ a : α, P.transpose a ≠ P.transpose (P.partner a) := by
  classical
  have main : ∀ n : ℕ, ∀ (β : Type) [Fintype β]
      (Q : SignedPairing β) (succ : Equiv.Perm β),
      (Q.flagMap succ).toMultigraph.edgeCount = n →
      (Q.flagMap succ).toMultigraph.Connected →
      (Q.flagMap succ).toMultigraph.defect = -1 →
      ∀ b : β, Q.transpose b ≠ Q.transpose (Q.partner b) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro β _ Q succ hn hconn hdefect
        have hpos : 0 < (Q.flagMap succ).toMultigraph.edgeCount :=
          (FiniteOrientedRibbon.ofMap (Q.flagMap succ)
            (Q.faceOrientation succ)).edgeCount_pos_of_connected hconn
        by_cases hone : (Q.flagMap succ).toMultigraph.edgeCount = 1
        · intro b
          exact ((Q.leaf_corner_end_iff succ b).mp
            ((Q.flagMap succ).tree_oneEdge_r1_eq_r2 hconn hdefect hone (b, true))).2
        · have htwo : 2 ≤ (Q.flagMap succ).toMultigraph.edgeCount := by omega
          obtain ⟨D, a, hc⟩ := Q.exists_tree_end_leaf_data succ hconn hdefect htwo
          have hpair := D.signed_end_pair a hc
          have hnext := D.signed_survivor_connected a hc hconn
          have hdefNext :
              ((Q.survivingPairing a).flagMap (D.survivingNext a hc)).toMultigraph.defect = -1 :=
            (D.signed_survivor_defect a hc hconn).trans hdefect
          have hsize := D.signed_survivor_edgeCount_add_one a hc hconn
          have hlt :
              ((Q.survivingPairing a).flagMap (D.survivingNext a hc)).toMultigraph.edgeCount < n := by
            omega
          have hsurvive := ih _ hlt (Q.SurvivingSide a)
            (Q.survivingPairing a) (D.survivingNext a hc) rfl hnext hdefNext
          intro b
          by_cases hba : b = a
          · simpa only [hba] using hpair.2
          · by_cases hbp : b = Q.partner a
            · rw [hbp, Q.involutive a]
              exact fun h => hpair.2 h.symm
            · exact hsurvive ⟨b, hba, hbp⟩
  exact main _ α P next rfl hconn hdefect

/-- The strip involution reverses prescribed boundary endpoint roles on
every flag of a tree. -/
theorem across_endpoint_of_tree
    (hconn : (P.flagMap next).toMultigraph.Connected)
    (hdefect : (P.flagMap next).toMultigraph.defect = -1) (f : P.Flag) :
    (P.across f).2 = !f.2 := by
  rcases f with ⟨a, b⟩
  rw [P.across_of_opposite_sign a b (P.opposite_transpose_of_tree next hconn hdefect a)]

end SignedPairing
end
end GinibreProducts.Ribbon
