import GinibreProducts.Ribbon.TraceRetainedMarkedCore
import GinibreProducts.Ribbon.ActualMarkedVertexRange
import GinibreProducts.Ribbon.TraceConnected
import GinibreProducts.Ribbon.TraceWeight
import Mathlib.Data.Fintype.Sigma

/-! The finite partition of positive-defect Wick matchings by their retained marked maps. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.TracePositiveClassFibre
noncomputable section

open TraceExpansion
attribute [local instance] Classical.propDecidable

/-- The actual connected, compatible Wick matchings at positive defect. -/
abbrev Matching {s : ℕ} (K : ℕ) (n : Fin s → ℕ) (h : ℕ) :=
  {A : Cumulants.CompatibleTraceConnectedMatching K n //
    (traceGraph K n A.val.val).defect = (h : ℤ)}

theorem card_matching {s : ℕ} (K : ℕ) (n : Fin s → ℕ) (h : ℕ) :
    Nat.card (Matching K n h) = connectedGraphDefectCount K n (h : ℤ) := by
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_subtype _

end
end GinibreProducts.Ribbon.TracePositiveClassFibre

namespace GinibreProducts.Ribbon.TraceRetainedClassFibre
noncomputable section

open TraceExpansion ActualMapClass TracePositiveClassFibre
attribute [local instance] Classical.propDecidable

variable {s K h : ℕ} {n : Fin s → ℕ}
    (hs : 0 < s) (hK : 0 < K) (hn : ∀ j, 0 < n j) (hh : 0 < h)

/-- Actual pruning followed by suppression of only unmarked bivalent vertices. -/
def reduction (A : Matching K n h) :
    TraceRetainedMarkedCore K n A.val.val.val hK hn :=
  TraceRetainedMarkedCore.extract K n A.val.val.val hK hn
    (traceGraph_connected_of_traceMatchingConnected K n A.val.val.val hs
      (traceWordLength_pos_of_pos K n hK hn) A.val.val.property)
    A.val.property (by rw [A.property]; exact_mod_cast hh)

/-- Standardize the actual retained graph without moving its corner marks. -/
def standardMap (A : Matching K n h) :
    RetainedMarkedMap (reduction hs hK hn hh A).edgeCount s
      ((reduction hs hK hn hh A).edgeCount - h) :=
  Classical.choose ((reduction hs hK hn hh A).exists_standardRetainedMarkedClass h A.property)

theorem standardMap_chart (A : Matching K n h) :
    ∃ e : FlagIso (reduction hs hK hn hh A).retained.map
        (standardMap hs hK hn hh A).map,
      ∀ j, e.equiv ((reduction hs hK hn hh A).marks j) =
        (standardMap hs hK hn hh A).marks j :=
  Classical.choose_spec ((reduction hs hK hn hh A).exists_standardRetainedMarkedClass h A.property)

theorem reduction_edge_balance (A : Matching K n h) :
    (reduction hs hK hn hh A).edgeCount - h + h =
      (reduction hs hK hn hh A).edgeCount := by
  have hd := (reduction hs hK hn hh A).defect_eq.trans A.property
  change ((reduction hs hK hn hh A).retained.graph.edgeCount : ℤ) -
    (Fintype.card (reduction hs hK hn hh A).retained.graph.Vertex : ℤ) = (h : ℤ) at hd
  change (reduction hs hK hn hh A).retained.graph.edgeCount - h + h =
    (reduction hs hK hn hh A).retained.graph.edgeCount
  omega

theorem reduction_edge_range (A : Matching K n h) :
    (reduction hs hK hn hh A).edgeCount ∈ Finset.Icc (h + 1) (3 * h + s) := by
  exact Finset.mem_Icc.mpr
    ((standardMap hs hK hn hh A).edge_range (reduction_edge_balance hs hK hn hh A) hh)

/-- This index is the genuine isomorphism class of the actual retained graph. -/
def classIndex (A : Matching K n h) : RetainedMapIndex s h :=
  ⟨⟨(reduction hs hK hn hh A).edgeCount, reduction_edge_range hs hK hn hh A⟩,
    Quotient.mk _ (standardMap hs hK hn hh A)⟩

instance (s h : ℕ) : Fintype (RetainedMapIndex s h) := Fintype.ofFinite _

/-- The source is still the complete original labelled Wick matching. -/
abbrev Fibre (q : RetainedMapIndex s h) :=
  {A : Matching K n h // classIndex hs hK hn hh A = q}

instance (q : RetainedMapIndex s h) : Fintype (Fibre hs hK hn hh q) := Fintype.ofFinite _

/-- Unconditional exact counting over the new actual marked-map classes. -/
theorem connectedGraphDefectCount_eq_sum_classFibres :
    connectedGraphDefectCount K n (h : ℤ) =
      ∑ q : RetainedMapIndex s h, Nat.card (Fibre hs hK hn hh q) := by
  rw [← card_matching]
  calc
    Nat.card (Matching K n h) =
        Nat.card (Σ q : RetainedMapIndex s h, Fibre hs hK hn hh q) :=
      (Nat.card_congr (Equiv.sigmaFiberEquiv (classIndex hs hK hn hh))).symm
    _ = _ := Nat.card_sigma

end
end GinibreProducts.Ribbon.TraceRetainedClassFibre
