import GinibreProducts.Ribbon.TraceReducedCore
import GinibreProducts.Ribbon.TraceConnected
import GinibreProducts.Ribbon.TraceWeight
import GinibreProducts.Tails.ActualMapEdgeRange
import Mathlib.Data.Fintype.Sigma

/-!
# Grouping the original positive-defect matchings by their marked core

The class index is obtained from an actual common pruning and suppression
history. The fibre keeps the original matching, including every labelled
trace occurrence. Its cardinal sum is the original Wick coefficient.
-/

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

/-- The edge count remains part of the index, so different size classes
are disjoint without a chosen enumeration. -/
abbrev ClassIndex (s h : ℕ) := Tails.ModerateActualMapClasses s h

instance (s h : ℕ) : Fintype (ClassIndex s h) := Fintype.ofFinite _

variable {s K h : ℕ} {n : Fin s → ℕ}
    (hs : 0 < s) (hK : 0 < K) (hn : ∀ j, 0 < n j) (hh : 0 < h)

/-- A selected actual reduction, retaining its full original matching. -/
def reduction (A : Matching K n h) : TraceReducedCore K n A.val.val.val :=
  TraceReducedCore.extract K n A.val.val.val
    (traceGraph_connected_of_traceMatchingConnected K n A.val.val.val hs
      (traceWordLength_pos_of_pos K n hK hn) A.val.val.property)
    A.val.property (by rw [A.property]; exact_mod_cast hh)

theorem reduction_edge_range (A : Matching K n h) :
    (reduction hs hK hn hh A).edgeCount ∈ Finset.Icc (h + 1) (3 * h) := by
  let D := reduction hs hK hn hh A
  have hdef := D.defect_eq.trans A.property
  have he := D.edge_bound
  rw [A.property] at he
  letI : Nonempty D.reduced.graph.Vertex := D.connected.1
  have hv : 0 < Fintype.card D.reduced.graph.Vertex := Fintype.card_pos
  change (D.reduced.graph.edgeCount : ℤ) -
    (Fintype.card D.reduced.graph.Vertex : ℤ) = (h : ℤ) at hdef
  change (D.reduced.graph.edgeCount : ℤ) ≤ 3 * (h : ℤ) at he
  change D.reduced.graph.edgeCount ∈ Finset.Icc (h + 1) (3 * h)
  rw [Finset.mem_Icc]
  constructor <;> omega

/-- A literal marked presentation of this actual reduction. -/
def standardMap (A : Matching K n h) :
    ActualMapClass.MarkedMap (reduction hs hK hn hh A).edgeCount s
      ((reduction hs hK hn hh A).edgeCount - h) :=
  Classical.choose
    ((reduction hs hK hn hh A).exists_standardMarkedClass hK hn h A.property)

theorem standardMap_chart (A : Matching K n h) :
    ∃ e : FlagIso (reduction hs hK hn hh A).reduced.map
        (standardMap hs hK hn hh A).map,
      ∀ j, e.equiv ((reduction hs hK hn hh A).mark hK hn j) =
        (standardMap hs hK hn hh A).marks j :=
  Classical.choose_spec
    ((reduction hs hK hn hh A).exists_standardMarkedClass hK hn h A.property)

/-- The genuine marked isomorphism class of the moved original marks. -/
def classIndex (A : Matching K n h) : ClassIndex s h :=
  ⟨⟨(reduction hs hK hn hh A).edgeCount, reduction_edge_range hs hK hn hh A⟩,
    Quotient.mk _ (standardMap hs hK hn hh A)⟩

/-- An original matching lying over one actual marked reduced class. -/
abbrev Fibre (q : ClassIndex s h) :=
  {A : Matching K n h // classIndex hs hK hn hh A = q}

instance (q : ClassIndex s h) : Fintype (Fibre hs hK hn hh q) :=
  Fintype.ofFinite _

/-- This is a finite partition of the original coefficient. A separate
fibre reconstruction is required to identify each summand with a series. -/
theorem connectedGraphDefectCount_eq_sum_classFibres :
    connectedGraphDefectCount K n (h : ℤ) =
      ∑ q : ClassIndex s h, Nat.card (Fibre hs hK hn hh q) := by
  rw [← card_matching]
  calc
    Nat.card (Matching K n h) =
        Nat.card (Σ q : ClassIndex s h, Fibre hs hK hn hh q) :=
      (Nat.card_congr (Equiv.sigmaFiberEquiv (classIndex hs hK hn hh))).symm
    _ = _ := Nat.card_sigma

end
end GinibreProducts.Ribbon.TracePositiveClassFibre
