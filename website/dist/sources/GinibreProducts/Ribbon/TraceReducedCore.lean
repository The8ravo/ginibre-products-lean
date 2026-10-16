import GinibreProducts.Ribbon.TraceCorePruning
import GinibreProducts.Ribbon.SuppressionHighCarrier
import GinibreProducts.Ribbon.FlagConnectivity
import GinibreProducts.Ribbon.TracePeakMark
import GinibreProducts.Tails.ActualMapSurjection

/-!
# An actual marked reduced core of a positive-defect Wick matching

The leaf history, the degree-two suppression, and the movement of each
original upper-turn mark belong to one common extraction. The marked raw
flags then give an actual map class with the proved edge and vertex counts.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

open TraceExpansion

structure TraceReducedCore {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) where
  pruning : TraceCorePruning K n M
  reduced : FiniteOrientedRibbon
  reduction : FlagSuppressionReduction pruning.core reduced
  suppression : RibbonSuppressionTransport pruning.core reduced
  history : suppression.IsDegreeTwoSuppression
  connected : reduced.graph.Connected
  min_degree : ∀ v, 3 ≤ reduced.graph.degree v
  defect_eq : reduced.graph.defect = (traceGraph K n M).defect
  vertex_bound : (Fintype.card reduced.graph.Vertex : ℤ) ≤
    2 * (traceGraph K n M).defect
  edge_bound : (reduced.graph.edgeCount : ℤ) ≤ 3 * (traceGraph K n M).defect

namespace TraceReducedCore

theorem nonempty {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (hconn : (traceGraph K n M).Connected)
    (h : WickQuotient.traceColorCompatible K n M)
    (hpos : 0 < (traceGraph K n M).defect) :
    Nonempty (TraceReducedCore K n M) := by
  have hmore : Fintype.card (traceGraph K n M).Vertex <
      (traceGraph K n M).edgeCount := by
    unfold FiniteMultigraph.defect at hpos
    omega
  have hcore := (traceGraph K n M).twoCoreVertices_nonempty_of_edgeCard_gt_vertexCard hmore
  let D := TraceCorePruning.extract K n M hconn hcore h
  have hflags := D.core.map.system_connected_of_toMultigraph_connected D.connected
  have hposD : 0 < D.core.graph.defect := by rw [D.defect_eq]; exact hpos
  obtain ⟨R, red, hR, _, hmin, hdef, _, hv, he⟩ :=
    D.core.exists_suppression_to_minDegree_three_with_faces
      D.connected D.min_degree hposD hflags
  obtain ⟨t, ht⟩ := red.sideTransport_with_degree_history
  exact ⟨{
    pruning := D
    reduced := R
    reduction := red
    suppression := t
    history := ht
    connected := hR
    min_degree := hmin
    defect_eq := hdef.trans D.defect_eq
    vertex_bound := by rwa [D.defect_eq] at hv
    edge_bound := by rwa [D.defect_eq] at he }⟩

def extract {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (hconn : (traceGraph K n M).Connected)
    (h : WickQuotient.traceColorCompatible K n M)
    (hpos : 0 < (traceGraph K n M).defect) : TraceReducedCore K n M :=
  Classical.choice (nonempty K n M hconn h hpos)

variable {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)} (D : TraceReducedCore K n M)

def faces : (traceFlagMap K n M).Face ≃ D.reduced.map.Face :=
  D.pruning.transport.faces.trans D.suppression.faces

def faceLabel (r : D.reduced.map.Face) : Fin s :=
  traceFlagFaceLabel K n M (D.faces.symm r)

theorem faceLabel_injective : Function.Injective D.faceLabel := by
  intro a b hab
  apply D.faces.symm.injective
  apply (traceFlagFaceEquiv K n M).injective
  exact Subtype.ext hab

def peakCorner (_D : TraceReducedCore K n M) (hK : 0 < K)
    (hn : ∀ j, 0 < n j) (j : Fin s) :
    (traceFlagMap K n M).Corner :=
  Quotient.mk (traceFlagMap K n M).cornerSetoid (tracePeakMark K n j hK (hn j))

def markedSide (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin s) : D.reduced.map.Side :=
  D.pruning.transport.assignedReducedSide D.suppression (D.peakCorner hK hn j)

def mark (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin s) : D.reduced.Flag :=
  (D.reduced.orientation.sideStartEquiv (D.markedSide hK hn j)).val

theorem mark_endpoint (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin s) :
    D.reduced.orientation.endpoint (D.mark hK hn j) = false :=
  (D.reduced.orientation.sideStartEquiv (D.markedSide hK hn j)).property

theorem mark_face (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin s) :
    D.faceLabel (Quotient.mk D.reduced.map.faceSetoid (D.mark hK hn j)) = j := by
  have hs := congrArg D.reduced.map.sideFace
    (D.reduced.orientation.sideStartEquiv.symm_apply_apply (D.markedSide hK hn j))
  change (Quotient.mk D.reduced.map.faceSetoid (D.mark hK hn j) :
      D.reduced.map.Face) = D.reduced.map.sideFace (D.markedSide hK hn j) at hs
  rw [hs]
  have hf := D.pruning.transport.assignedReducedSide_face D.suppression
    (D.peakCorner hK hn j)
  change D.reduced.map.sideFace (D.markedSide hK hn j) =
    D.faces ((traceFlagMap K n M).cornerFace (D.peakCorner hK hn j)) at hf
  rw [hf]
  change traceFlagFaceLabel K n M
    (D.faces.symm (D.faces ((traceFlagMap K n M).cornerFace (D.peakCorner hK hn j)))) = j
  rw [D.faces.symm_apply_apply]
  exact tracePeakMark_face K n j hK (hn j)

theorem marks_distinct (hK : 0 < K) (hn : ∀ j, 0 < n j)
    (i j : Fin s) (hij : i ≠ j) :
    ¬ D.reduced.map.faceSetoid (D.mark hK hn i) (D.mark hK hn j) := by
  intro hface
  apply hij
  have hl := congrArg D.faceLabel (Quotient.sound hface)
  simpa only [D.mark_face hK hn] using hl

theorem everyFace_marked (hK : 0 < K) (hn : ∀ j, 0 < n j) (f : D.reduced.Flag) :
    ∃ j : Fin s, D.reduced.map.faceSetoid f (D.mark hK hn j) := by
  let j := D.faceLabel (Quotient.mk D.reduced.map.faceSetoid f)
  refine ⟨j, Quotient.exact (D.faceLabel_injective ?_)⟩
  exact (D.mark_face hK hn j).symm

def edgeCount : ℕ := D.reduced.graph.edgeCount

theorem vertexCard_eq_edgeCount_sub (h : ℕ)
    (hdef : (traceGraph K n M).defect = (h : ℤ)) :
    Nat.card D.reduced.map.Vertex = D.edgeCount - h := by
  have hd := D.defect_eq.trans hdef
  change (D.reduced.graph.edgeCount : ℤ) -
    (Fintype.card D.reduced.graph.Vertex : ℤ) = (h : ℤ) at hd
  letI : Fintype D.reduced.map.Vertex := D.reduced.graph.vertexFintype
  rw [Nat.card_eq_fintype_card]
  change Fintype.card D.reduced.graph.Vertex = D.edgeCount - h
  dsimp only [edgeCount]
  omega

/-- The original moved upper-turn marks define a genuine counted class.
The chart preserves every indexed raw mark. -/
theorem exists_standardMarkedClass (hK : 0 < K) (hn : ∀ j, 0 < n j) (h : ℕ)
    (hdef : (traceGraph K n M).defect = (h : ℤ)) :
    ∃ A : ActualMapClass.MarkedMap D.edgeCount s (D.edgeCount - h),
      ∃ e : FlagIso D.reduced.map A.map,
        ∀ j, e.equiv (D.mark hK hn j) = A.marks j := by
  have hhalf : Nat.card D.reduced.map.Halfedge = 2 * D.edgeCount := by
    letI : Fintype D.reduced.map.Halfedge := D.reduced.graph.dartFintype
    rw [Nat.card_eq_fintype_card]
    exact D.reduced.graph.card_dart_eq_two_mul_edgeCount
  exact Tails.ActualMapSurjection.exists_standardMarkedMap D.reduced.map
    (D.mark hK hn)
    (D.reduced.map.system_connected_of_toMultigraph_connected D.connected)
    (D.vertexCard_eq_edgeCount_sub h hdef) hhalf D.min_degree
    (D.marks_distinct hK hn) (D.everyFace_marked hK hn)

end TraceReducedCore
end
end GinibreProducts.Ribbon
