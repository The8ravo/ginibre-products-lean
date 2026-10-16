import GinibreProducts.Ribbon.LeafHistoryConnectivity

/-! Exact defect and face-cardinality transport along a strict actual
leaf-pruning history. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.RibbonPruningTransport
noncomputable section

variable {F H : FiniteOrientedRibbon} {t : RibbonPruningTransport F H}

theorem IsLeafPruning.defect_eq (history : t.IsLeafPruning) :
    F.graph.Connected → H.graph.defect = F.graph.defect := by
  induction history with
  | refl F =>
      intro _
      rfl
  | leaf F D tail _ ih =>
      intro hconn
      exact (ih (D.map_graph_connected hconn)).trans (D.map_defect hconn)

theorem IsLeafPruning.defect_eq_of_terminal_connected (history : t.IsLeafPruning)
    (hconn : H.graph.Connected) : H.graph.defect = F.graph.defect :=
  history.defect_eq (history.graph_connected_of_terminal hconn)

theorem IsLeafPruning.face_card (_history : t.IsLeafPruning) :
    Nat.card H.map.Face = Nat.card F.map.Face :=
  (Nat.card_congr t.faces).symm

end
end GinibreProducts.Ribbon.RibbonPruningTransport
