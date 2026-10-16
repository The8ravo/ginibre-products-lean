import GinibreProducts.Ribbon.PruningHistory
import GinibreProducts.Ribbon.TracePruning
import GinibreProducts.Ribbon.TraceGraph

/-!
# One common actual two-core extraction of a trace matching

Every field is obtained from the same finite leaf history.  The original
quotient vertices and darts are the included surviving flags; the face and
corner maps are those of that same transport.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

open TraceExpansion

structure TraceCorePruning {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) where
  core : FiniteOrientedRibbon
  transport : RibbonPruningTransport (traceFiniteOrientedRibbon K n M) core
  incidence : FiniteMultigraph.IncidenceEquiv core.graph
    ((traceFiniteOrientedRibbon K n M).graph.inducedGraph
      (traceFiniteOrientedRibbon K n M).graph.twoCoreVertices)
  natural : transport.IncidenceNaturality (traceFiniteOrientedRibbon K n M).graph
    (FiniteMultigraph.IncidenceEquiv.induced_univ
      (traceFiniteOrientedRibbon K n M).graph) incidence
  history : transport.IsLeafPruning
  original_connected : (traceGraph K n M).Connected
  core_nonempty : (traceGraph K n M).twoCoreVertices.Nonempty
  compatible : WickQuotient.traceColorCompatible K n M
  min_degree : ∀ v, 2 ≤ core.graph.degree v
  defect_eq : core.graph.defect = (traceGraph K n M).defect

namespace TraceCorePruning

theorem nonempty {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (hconn : (traceGraph K n M).Connected)
    (hcore : (traceGraph K n M).twoCoreVertices.Nonempty)
    (h : WickQuotient.traceColorCompatible K n M) :
    Nonempty (TraceCorePruning K n M) := by
  obtain ⟨H, t, e, hv, hd, hHistory, hmin, hdef⟩ :=
    (traceFiniteOrientedRibbon K n M).exists_ribbon_twoCore_with_history hconn hcore
  exact ⟨{
    core := H
    transport := t
    incidence := e
    natural := ⟨hv, hd⟩
    history := hHistory
    original_connected := hconn
    core_nonempty := hcore
    compatible := h
    min_degree := hmin
    defect_eq := hdef }⟩

def extract {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (hconn : (traceGraph K n M).Connected)
    (hcore : (traceGraph K n M).twoCoreVertices.Nonempty)
    (h : WickQuotient.traceColorCompatible K n M) : TraceCorePruning K n M :=
  Classical.choice (nonempty K n M hconn hcore h)

variable {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)} (D : TraceCorePruning K n M)

theorem connected : D.core.graph.Connected :=
  D.incidence.symm.connected_map
    ((traceGraph K n M).inducedGraph_connected _
      ((traceGraph K n M).twoCore_isInducedConnected
        (((traceGraph K n M).connected_iff_isInducedConnected_univ).mp D.original_connected)
        D.core_nonempty))

end TraceCorePruning
end
end GinibreProducts.Ribbon
