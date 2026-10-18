import GinibreProducts.Ribbon.TracePositiveClassFibre
import GinibreProducts.Ribbon.TraceRetainedMarkedCore
import GinibreProducts.Ribbon.ActualMarkedVertexRange
import GinibreProducts.Ribbon.MarkedClassProjection
import GinibreProducts.Ribbon.TraceReducedMarks

/-!
# Finite pushforward for actual retained marked maps

The source is the original finite type of compatible connected Wick
matchings. Actual leaf pruning and mark-preserving flag suppression give
a genuine retained marked-map isomorphism class. Every marked degree-two
vertex remains in its edge and vertex counts. The new and old class fibres
are related by the actual secondary suppression. An explicit equivalence
partitions each old fibre into the new fibres above it, preserving the
original matching and every weight. No reconstruction assumption or extra
multiplicity factor is inserted.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.TraceRetainedClassFibre
noncomputable section

open TraceExpansion TracePositiveClassFibre ActualMapClass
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

/-- The secondary quotient projection computes the old actual class of
the same original gluing, including the moved indexed corner marks. -/
theorem project_classIndex (A : Matching K n h) :
    projectRetainedMapIndex hh (classIndex hs hK hn hh A) =
      TracePositiveClassFibre.classIndex hs hK hn hh A := by
  let D := reduction hs hK hn hh A
  have hd : D.retained.graph.defect = (h : ℤ) := D.defect_eq.trans A.property
  let U := MarkedCompleteSuppression.extract D.retained D.connected D.min_degree
    (by rw [hd]; exact_mod_cast hh)
  let S := D.toTraceReducedCore U.reduced U.history.reduction U.transport U.history
    U.connected U.minDegree
  obtain ⟨a, ha⟩ := standardMap_chart hs hK hn hh A
  obtain ⟨b, hb⟩ := TracePositiveClassFibre.standardMap_chart hs hK hn hh A
  obtain ⟨r, hr, _, _⟩ := S.exists_markedComparison
    (TracePositiveClassFibre.reduction hs hK hn hh A) hK hn
  have hU : U.index D.marks D.marks_distinct D.everyFace_marked hd hh =
      TracePositiveClassFibre.classIndex hs hK hn hh A := by
    refine U.index_eq_standardChart D.marks D.marks_distinct D.everyFace_marked hd hh
      (TracePositiveClassFibre.standardMap hs hK hn hh A) (r.trans b) ?_
      (TracePositiveClassFibre.reduction_edge_range hs hK hn hh A)
    intro j
    change b.equiv (r.equiv (U.marks D.marks j)) = _
    have hmark : S.mark hK hn j = U.marks D.marks j :=
      D.toTraceReducedCore_mark U.reduced U.history.reduction U.transport U.history
        U.connected U.minDegree j
    rw [← hmark, hr j, hb j]
  change (standardMap hs hK hn hh A).oldIndex
    (reduction_edge_balance hs hK hn hh A) hh = _
  exact ((standardMap hs hK hn hh A).oldIndex_eq_of_fullSuppression U D.marks
    D.marks_distinct D.everyFace_marked D.min_degree D.mark_endpoint hd
    (reduction_edge_balance hs hK hn hh A) hh a ha).trans hU

abbrev ClassesOver (q : TracePositiveClassFibre.ClassIndex s h) :=
  {p : RetainedMapIndex s h // projectRetainedMapIndex hh p = q}

instance (q : TracePositiveClassFibre.ClassIndex s h) : Fintype (ClassesOver hh q) :=
  Fintype.ofFinite _

/-- The actual old fibre is a disjoint union of the genuine retained-map
fibres over it. Both inverse maps retain the exact original matching. -/
def fullySuppressedFibreEquiv (q : TracePositiveClassFibre.ClassIndex s h) :
    TracePositiveClassFibre.Fibre hs hK hn hh q ≃
      (Σ p : ClassesOver hh q, Fibre hs hK hn hh p.val) where
  toFun A := ⟨⟨classIndex hs hK hn hh A.val,
    (project_classIndex hs hK hn hh A.val).trans A.property⟩, ⟨A.val, rfl⟩⟩
  invFun p := ⟨p.2.val, (project_classIndex hs hK hn hh p.2.val).symm.trans
    ((congrArg (projectRetainedMapIndex hh) p.2.property).trans p.1.property)⟩
  left_inv _ := Subtype.ext rfl
  right_inv p := by
    rcases p with ⟨⟨p, hp⟩, A, hA⟩
    cases hA
    rfl

/-- The kernel-checked finite pushforward at each auxiliary old class. -/
theorem card_fullySuppressedFibre_eq_sum_retainedFibres
    (q : TracePositiveClassFibre.ClassIndex s h) :
    Nat.card (TracePositiveClassFibre.Fibre hs hK hn hh q) =
      ∑ p : ClassesOver hh q, Nat.card (Fibre hs hK hn hh p.val) := by
  rw [Nat.card_congr (fullySuppressedFibreEquiv hs hK hn hh q), Nat.card_sigma]

/-- Every weight on original gluings is preserved by the same equivalence. -/
theorem sum_fullySuppressedFibre_eq_sum_retainedFibres
    {R : Type*} [AddCommMonoid R] (w : Matching K n h → R)
    (q : TracePositiveClassFibre.ClassIndex s h) :
    (∑ A : TracePositiveClassFibre.Fibre hs hK hn hh q, w A.val) =
      ∑ p : ClassesOver hh q, ∑ A : Fibre hs hK hn hh p.val, w A.val := by
  rw [← Fintype.sum_sigma']
  exact Fintype.sum_equiv (fullySuppressedFibreEquiv hs hK hn hh q) _ _ (fun _ => rfl)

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

/-- The genuine new graph classes and the old fully suppressed classes
partition exactly the same Wick coefficient. -/
theorem sum_retainedFibres_eq_sum_fullySuppressedFibres :
    (∑ q : RetainedMapIndex s h, Nat.card (Fibre hs hK hn hh q)) =
      ∑ q : TracePositiveClassFibre.ClassIndex s h,
        Nat.card (TracePositiveClassFibre.Fibre hs hK hn hh q) := by
  calc
    (∑ p : RetainedMapIndex s h, Nat.card (Fibre hs hK hn hh p)) =
        ∑ q : TracePositiveClassFibre.ClassIndex s h,
          ∑ p : ClassesOver hh q, Nat.card (Fibre hs hK hn hh p.val) := by
      rw [← Fintype.sum_sigma']
      exact Fintype.sum_equiv
        (Equiv.sigmaFiberEquiv (projectRetainedMapIndex hh)).symm _ _ (fun _ => rfl)
    _ = _ := Finset.sum_congr rfl
      (fun q _ => (card_fullySuppressedFibre_eq_sum_retainedFibres hs hK hn hh q).symm)

end
end GinibreProducts.Ribbon.TraceRetainedClassFibre
