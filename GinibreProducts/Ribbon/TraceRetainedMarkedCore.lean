import GinibreProducts.Ribbon.MarkedFlagSuppression
import GinibreProducts.Ribbon.MarkedVertexStandardization
import GinibreProducts.Ribbon.TraceCorePruning
import GinibreProducts.Ribbon.TraceReducedCore
import GinibreProducts.Ribbon.TracePeakMark
import GinibreProducts.Ribbon.FlagConnectivity

/-!
# An actual retained-mark core of a Wick gluing

The marks are the original upper-turn corners transported through the
actual leaf pruning.  Partial flag suppression then leaves each of their
supporting vertices in the map, including every marked degree-two vertex.
The standard representative below is isomorphic to this actual map and
preserves every indexed marked corner flag.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section
open TraceExpansion

namespace TraceCorePruning

variable {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)} (D : TraceCorePruning K n M)

/-- The actual image of the original upper-turn corner after tree pruning. -/
def corePeakCorner (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin s) : D.core.map.Corner :=
  D.transport.corners
    (Quotient.mk (traceFlagMap K n M).cornerSetoid (tracePeakMark K n j hK (hn j)))

/-- Its unique start-coloured flag retains the marked corner occurrence. -/
def corePeakMark (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin s) : D.core.Flag :=
  (D.core.orientation.cornerStartEquiv (D.corePeakCorner hK hn j)).val

theorem corePeakMark_endpoint (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin s) :
    D.core.orientation.endpoint (D.corePeakMark hK hn j) = false :=
  (D.core.orientation.cornerStartEquiv (D.corePeakCorner hK hn j)).property

theorem corePeakMark_corner (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin s) :
    (Quotient.mk D.core.map.cornerSetoid (D.corePeakMark hK hn j) : D.core.map.Corner) =
      D.corePeakCorner hK hn j :=
  D.core.orientation.cornerStartEquiv.symm_apply_apply (D.corePeakCorner hK hn j)

def faceLabel (f : D.core.map.Face) : Fin s :=
  traceFlagFaceLabel K n M (D.transport.faces.symm f)

theorem faceLabel_injective : Function.Injective D.faceLabel := by
  intro a b hab
  apply D.transport.faces.symm.injective
  apply (traceFlagFaceEquiv K n M).injective
  exact Subtype.ext hab

theorem corePeakMark_face (hK : 0 < K) (hn : ∀ j, 0 < n j) (j : Fin s) :
    D.faceLabel (Quotient.mk D.core.map.faceSetoid (D.corePeakMark hK hn j)) = j := by
  have hc := congrArg D.core.map.cornerFace (D.corePeakMark_corner hK hn j)
  change (Quotient.mk D.core.map.faceSetoid (D.corePeakMark hK hn j) :
    D.core.map.Face) = D.core.map.cornerFace (D.corePeakCorner hK hn j) at hc
  rw [hc]
  have hf := D.transport.corner_face
    (Quotient.mk (traceFlagMap K n M).cornerSetoid (tracePeakMark K n j hK (hn j)))
  change D.transport.faces
      ((traceFlagMap K n M).cornerFace
        (Quotient.mk (traceFlagMap K n M).cornerSetoid (tracePeakMark K n j hK (hn j)))) =
    D.core.map.cornerFace (D.corePeakCorner hK hn j) at hf
  rw [← hf]
  change traceFlagFaceLabel K n M (D.transport.faces.symm (D.transport.faces
    ((traceFlagMap K n M).cornerFace
      (Quotient.mk (traceFlagMap K n M).cornerSetoid (tracePeakMark K n j hK (hn j)))))) = j
  rw [D.transport.faces.symm_apply_apply]
  exact tracePeakMark_face K n j hK (hn j)

theorem corePeakMarks_distinct (hK : 0 < K) (hn : ∀ j, 0 < n j)
    (i j : Fin s) (hij : i ≠ j) :
    ¬ D.core.map.faceSetoid (D.corePeakMark hK hn i) (D.corePeakMark hK hn j) := by
  intro hface
  apply hij
  have h := congrArg D.faceLabel (Quotient.sound hface)
  simpa only [D.corePeakMark_face hK hn] using h

theorem everyFace_corePeakMarked (hK : 0 < K) (hn : ∀ j, 0 < n j) (f : D.core.Flag) :
    ∃ j : Fin s, D.core.map.faceSetoid f (D.corePeakMark hK hn j) := by
  let j := D.faceLabel (Quotient.mk D.core.map.faceSetoid f)
  refine ⟨j, Quotient.exact (D.faceLabel_injective ?_)⟩
  exact (D.corePeakMark_face hK hn j).symm

end TraceCorePruning

/-- One common tree pruning and partial actual flag suppression. -/
structure TraceRetainedMarkedCore {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (hK : 0 < K) (hn : ∀ j, 0 < n j) where
  pruning : TraceCorePruning K n M
  retained : FiniteOrientedRibbon
  marks : Fin s → retained.Flag
  reduction : MarkedFlagSuppressionReduction pruning.core (pruning.corePeakMark hK hn)
    retained marks
  connected : retained.graph.Connected
  min_degree : ∀ v, 2 ≤ retained.graph.degree v
  degreeTwoMarked : ∀ v, retained.graph.degree v = 2 →
    ∃ j : Fin s, (Quotient.mk retained.map.vertexSetoid (marks j) : retained.map.Vertex) = v
  defect_eq : retained.graph.defect = (traceGraph K n M).defect

namespace TraceRetainedMarkedCore

/-- Partial suppression can start from any prescribed actual tree pruning,
including the pruning already chosen by an old full extraction. -/
def ofPruning {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}
    (P : TraceCorePruning K n M) (hK : 0 < K) (hn : ∀ j, 0 < n j)
    (hposP : 0 < P.core.graph.defect) : TraceRetainedMarkedCore K n M hK hn := by
  classical
  let hex := P.core.exists_markPreserving_suppression (P.corePeakMark hK hn)
    P.connected P.min_degree hposP
  let C := Classical.choose hex
  let marksC := Classical.choose (Classical.choose_spec hex)
  have red := (Classical.choose_spec (Classical.choose_spec hex)).1
  have hmarked := (Classical.choose_spec (Classical.choose_spec hex)).2
  exact {
    pruning := P
    retained := C
    marks := marksC
    reduction := red
    connected := red.forget.connected_result P.connected
    min_degree := red.forget.minDegree_two_result P.min_degree
    degreeTwoMarked := hmarked
    defect_eq := red.forget.defect_eq.trans P.defect_eq }

@[simp] theorem ofPruning_pruning {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}
    (P : TraceCorePruning K n M) (hK : 0 < K) (hn : ∀ j, 0 < n j)
    (hposP : 0 < P.core.graph.defect) :
    (ofPruning P hK hn hposP).pruning = P := rfl

theorem nonempty {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (hK : 0 < K) (hn : ∀ j, 0 < n j)
    (hconn : (traceGraph K n M).Connected)
    (hcompatible : WickQuotient.traceColorCompatible K n M)
    (hpos : 0 < (traceGraph K n M).defect) :
    Nonempty (TraceRetainedMarkedCore K n M hK hn) := by
  have hmore : Fintype.card (traceGraph K n M).Vertex < (traceGraph K n M).edgeCount := by
    unfold FiniteMultigraph.defect at hpos
    omega
  have hcore := (traceGraph K n M).twoCoreVertices_nonempty_of_edgeCard_gt_vertexCard hmore
  let D := TraceCorePruning.extract K n M hconn hcore hcompatible
  have hposD : 0 < D.core.graph.defect := by rw [D.defect_eq]; exact hpos
  obtain ⟨C, marksC, red, hmarked⟩ :=
    D.core.exists_markPreserving_suppression (D.corePeakMark hK hn)
      D.connected D.min_degree hposD
  exact ⟨{
    pruning := D
    retained := C
    marks := marksC
    reduction := red
    connected := red.forget.connected_result D.connected
    min_degree := red.forget.minDegree_two_result D.min_degree
    degreeTwoMarked := hmarked
    defect_eq := red.forget.defect_eq.trans D.defect_eq }⟩

def extract {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (hK : 0 < K) (hn : ∀ j, 0 < n j)
    (hconn : (traceGraph K n M).Connected)
    (hcompatible : WickQuotient.traceColorCompatible K n M)
    (hpos : 0 < (traceGraph K n M).defect) : TraceRetainedMarkedCore K n M hK hn :=
  Classical.choice (nonempty K n M hK hn hconn hcompatible hpos)

variable {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}
    {hK : 0 < K} {hn : ∀ j, 0 < n j} (D : TraceRetainedMarkedCore K n M hK hn)

def partialTransport : RibbonSuppressionTransport D.pruning.core D.retained :=
  Classical.choose D.reduction.transport_with_degree_history

theorem partialHistory : D.partialTransport.IsDegreeTwoSuppression :=
  (Classical.choose_spec D.reduction.transport_with_degree_history).1

theorem partialMarks (j : Fin s) :
    D.partialTransport.inclusion (D.marks j) = D.pruning.corePeakMark hK hn j :=
  (Classical.choose_spec D.reduction.transport_with_degree_history).2 j

/-- Side ownership agrees with the exact retained marked corner. -/
theorem partialAssignedSide (j : Fin s) :
    D.pruning.transport.assignedReducedSide D.partialTransport
        (Quotient.mk (traceFlagMap K n M).cornerSetoid (tracePeakMark K n j hK (hn j))) =
      Quotient.mk D.retained.map.sideSetoid (D.marks j) := by
  change D.partialTransport.sides
    (D.pruning.core.orientation.cornerFollowingSideEquiv
      (D.pruning.corePeakCorner hK hn j)) = _
  rw [← D.pruning.corePeakMark_corner hK hn j]
  rw [D.pruning.core.orientation.cornerFollowingSideEquiv_start
    ⟨D.pruning.corePeakMark hK hn j, D.pruning.corePeakMark_endpoint hK hn j⟩]
  change D.partialTransport.sides
    (Quotient.mk D.pruning.core.map.sideSetoid (D.pruning.corePeakMark hK hn j)) = _
  rw [← D.partialMarks j]
  exact D.partialTransport.side_inclusion (D.marks j)

theorem mark_endpoint (j : Fin s) : D.retained.orientation.endpoint (D.marks j) = false :=
  (D.reduction.mark_endpoint j).trans (D.pruning.corePeakMark_endpoint hK hn j)

theorem marks_distinct (i j : Fin s) (hij : i ≠ j) :
    ¬ D.retained.map.faceSetoid (D.marks i) (D.marks j) :=
  D.reduction.distinctMarks_result (D.pruning.corePeakMarks_distinct hK hn) i j hij

theorem everyFace_marked (f : D.retained.Flag) :
    ∃ j : Fin s, D.retained.map.faceSetoid f (D.marks j) :=
  D.reduction.everyFaceMarked_result (D.pruning.everyFace_corePeakMarked hK hn) f

/-- The retained marked corner is literally the pruned original corner. -/
theorem markedCorner_origin :
    ∃ t : RibbonSuppressionTransport D.pruning.core D.retained,
      (∀ j, t.inclusion (D.marks j) = D.pruning.corePeakMark hK hn j) ∧
      (∀ j, (Quotient.mk D.pruning.core.map.cornerSetoid (t.inclusion (D.marks j)) :
          D.pruning.core.map.Corner) =
        D.pruning.transport.corners
          (Quotient.mk (traceFlagMap K n M).cornerSetoid
            (tracePeakMark K n j hK (hn j)))) := by
  obtain ⟨t, hm⟩ := D.reduction.transport
  refine ⟨t, hm, ?_⟩
  intro j
  rw [hm]
  exact D.pruning.corePeakMark_corner hK hn j

def edgeCount : ℕ := D.retained.graph.edgeCount

theorem vertexCard_eq_edgeCount_sub (h : ℕ)
    (hdef : (traceGraph K n M).defect = (h : ℤ)) :
    Nat.card D.retained.map.Vertex = D.edgeCount - h := by
  have hd := D.defect_eq.trans hdef
  change (D.retained.graph.edgeCount : ℤ) -
    (Fintype.card D.retained.graph.Vertex : ℤ) = (h : ℤ) at hd
  letI : Fintype D.retained.map.Vertex := D.retained.graph.vertexFintype
  rw [Nat.card_eq_fintype_card]
  change Fintype.card D.retained.graph.Vertex = D.edgeCount - h
  dsimp only [edgeCount]
  omega

/-- This is a standard representative of the actual partially suppressed
gluing, with all degree-two marked vertices included in `E` and `V`. -/
theorem exists_standardRetainedMarkedClass (h : ℕ)
    (hdef : (traceGraph K n M).defect = (h : ℤ)) :
    ∃ A : ActualMapClass.RetainedMarkedMap D.edgeCount s (D.edgeCount - h),
      ∃ e : FlagIso D.retained.map A.map,
        ∀ j, e.equiv (D.marks j) = A.marks j := by
  have hhalf : Nat.card D.retained.map.Halfedge = 2 * D.edgeCount := by
    letI : Fintype D.retained.map.Halfedge := D.retained.graph.dartFintype
    rw [Nat.card_eq_fintype_card]
    exact D.retained.graph.card_dart_eq_two_mul_edgeCount
  exact ActualMapClass.exists_standardRetainedMarkedMap D.retained.map D.marks
    (D.retained.map.system_connected_of_toMultigraph_connected D.connected)
    (D.vertexCard_eq_edgeCount_sub h hdef) hhalf D.min_degree
    D.marks_distinct D.everyFace_marked D.degreeTwoMarked

theorem edge_range (h : ℕ) (hdef : (traceGraph K n M).defect = (h : ℤ)) :
    D.edgeCount ∈ Finset.Icc (h + 1) (3 * h + s) := by
  obtain ⟨A, _e, _hm⟩ := D.exists_standardRetainedMarkedClass h hdef
  have he := A.edge_le_three_defect_add_marks
  have hd := D.defect_eq.trans hdef
  change (D.retained.graph.edgeCount : ℤ) -
    (Fintype.card D.retained.graph.Vertex : ℤ) = (h : ℤ) at hd
  have hv := D.vertexCard_eq_edgeCount_sub h hdef
  letI : Fintype D.retained.map.Vertex := D.retained.graph.vertexFintype
  rw [Nat.card_eq_fintype_card] at hv
  change Fintype.card D.retained.graph.Vertex = D.edgeCount - h at hv
  letI : Nonempty D.retained.graph.Vertex := D.connected.1
  have hnonempty : 0 < Fintype.card D.retained.graph.Vertex := Fintype.card_pos
  change (D.edgeCount : ℤ) ≤
    3 * ((D.edgeCount : ℤ) - ((D.edgeCount - h : ℕ) : ℤ)) + (s : ℤ) at he
  change (D.edgeCount : ℤ) -
    (Fintype.card D.retained.graph.Vertex : ℤ) = (h : ℤ) at hd
  rw [Finset.mem_Icc]
  constructor <;> omega

/-- Forgetting the stopping rule gives further suppression to the old
minimum-degree-three map, retaining the actual face equivalence. -/
theorem exists_further_fullSuppression
    (hpos : 0 < (traceGraph K n M).defect) :
    ∃ R : FiniteOrientedRibbon, FlagSuppressionReduction D.retained R ∧
      R.graph.Connected ∧ R.map.system.IsConnected ∧
      (∀ v : R.graph.Vertex, 3 ≤ R.graph.degree v) ∧
      R.graph.defect = D.retained.graph.defect ∧
      Nonempty (D.retained.map.Face ≃ R.map.Face) := by
  have hposD : 0 < D.retained.graph.defect := by rw [D.defect_eq]; exact hpos
  obtain ⟨R, red, hconn, hflags, hmin, hdef, hface, _hv, _he⟩ :=
    D.retained.exists_suppression_to_minDegree_three_with_faces
      D.connected D.min_degree hposD
      (D.retained.map.system_connected_of_toMultigraph_connected D.connected)
  exact ⟨R, red, hconn, hflags, hmin, hdef, hface⟩

/-- Appending a full suppression gives an old reduced core from the same
original pruning and actual suppression history. -/
def toTraceReducedCore (R : FiniteOrientedRibbon)
    (red : FlagSuppressionReduction D.retained R)
    (u : RibbonSuppressionTransport D.retained R) (hu : u.IsDegreeTwoSuppression)
    (hconn : R.graph.Connected) (hmin : ∀ v, 3 ≤ R.graph.degree v) :
    TraceReducedCore K n M where
  pruning := D.pruning
  reduced := R
  reduction := D.reduction.forget.trans red
  suppression := D.partialTransport.trans u
  history := D.partialHistory.trans hu
  connected := hconn
  min_degree := hmin
  defect_eq := red.defect_eq.trans D.defect_eq
  vertex_bound := by
    have hv := (R.graph.reducedDegreeData hmin).vertex_le_two_defect
    change (Fintype.card R.graph.Vertex : ℤ) ≤ 2 * R.graph.defect at hv
    rwa [red.defect_eq, D.defect_eq] at hv
  edge_bound := by
    have he := (R.graph.reducedDegreeData hmin).edge_le_three_defect
    change (R.graph.edgeCount : ℤ) ≤ 3 * R.graph.defect at he
    rwa [red.defect_eq, D.defect_eq] at he

/-- The old convention for the moved mark is the same as suppressing the
side that follows the retained marked corner. -/
theorem toTraceReducedCore_mark (R : FiniteOrientedRibbon)
    (red : FlagSuppressionReduction D.retained R)
    (u : RibbonSuppressionTransport D.retained R) (hu : u.IsDegreeTwoSuppression)
    (hconn : R.graph.Connected) (hmin : ∀ v, 3 ≤ R.graph.degree v) (j : Fin s) :
    (D.toTraceReducedCore R red u hu hconn hmin).mark hK hn j =
      (R.orientation.sideStartEquiv
        (u.sides (Quotient.mk D.retained.map.sideSetoid (D.marks j)))).val := by
  change (R.orientation.sideStartEquiv
      (u.sides (D.pruning.transport.assignedReducedSide D.partialTransport
        (Quotient.mk (traceFlagMap K n M).cornerSetoid
          (tracePeakMark K n j hK (hn j)))))).val = _
  rw [D.partialAssignedSide]

end TraceRetainedMarkedCore
end
end GinibreProducts.Ribbon
