import GinibreProducts.Ribbon.TraceFaceOrbit
import GinibreProducts.Ribbon.TraceGraph
import GinibreProducts.Cumulants.TraceFullTransport

/-!
# Connectivity of the signed trace map

The matching used in the exact trace cumulant formula and the matching placed
on the signed polygon sides have the same face adjacency.  This remains true
when a trace has no sides: its face label is still present in both relations.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

open GinibreProducts.Probability GinibreProducts.Probability.WickMatching
open GinibreProducts.TraceExpansion
open GinibreProducts.Cumulants GinibreProducts.Cumulants.PairingComponents

noncomputable section

/-- Removing the redundant proof of full-face membership leaves precisely the
original matching-edge adjacency on the trace labels. -/
theorem fullTraceFaceAdjacent_iff_original {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : PerfectMatching (MixedTraceSlots K n)) (a b : Fin s) :
    FaceAdjacent (transportMatching (fullTraceSlotEquiv K n).symm M) a b ↔
      ∃ t : MixedTraceSlots K n, t.1 = a ∧ (M.partner t).1 = b := by
  constructor
  · rintro ⟨x, hx, hy⟩
    refine ⟨fullTraceSlotEquiv K n x, ?_, ?_⟩
    · change x.1.1 = a at hx
      exact hx
    · change (M.partner (fullTraceSlotEquiv K n x)).1 = b at hy
      exact hy
  · rintro ⟨t, ht, hp⟩
    refine ⟨(fullTraceSlotEquiv K n).symm t, ?_, ?_⟩
    · change t.1 = a
      exact ht
    · change (M.partner t).1 = b
      exact hp

/-- The face adjacency of the full-face cumulant matching is the adjacency
read from the signed polygon strips. -/
theorem fullTraceFaceAdjacent_iff_across {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : PerfectMatching (MixedTraceSlots K n)) (a b : Fin s) :
    FaceAdjacent (transportMatching (fullTraceSlotEquiv K n).symm M) a b ↔
      AcrossFaceAdjacent K n M a b := by
  rw [fullTraceFaceAdjacent_iff_original]
  constructor
  · rintro ⟨t, ht, hp⟩
    refine ⟨(t, false), ht, ?_⟩
    change (M.partner t).1 = b
    exact hp
  · rintro ⟨f, hf, hp⟩
    refine ⟨f.1, hf, ?_⟩
    change (M.partner f.1).1 = b at hp
    exact hp

theorem fullTraceFaceAdjacent_eq_traceFaceAdjacent {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : PerfectMatching (MixedTraceSlots K n)) :
    FaceAdjacent (transportMatching (fullTraceSlotEquiv K n).symm M) =
      FaceAdjacent (traceFaceMatching K n M) := by
  funext a b
  exact propext ((fullTraceFaceAdjacent_iff_across K n M a b).trans
    (traceFaceAdjacent_iff_across K n M a b).symm)

theorem fullTraceFaceRelated_iff_traceFaceRelated {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : PerfectMatching (MixedTraceSlots K n)) (a b : Fin s) :
    FaceRelated (transportMatching (fullTraceSlotEquiv K n).symm M) a b ↔
      FaceRelated (traceFaceMatching K n M) a b := by
  simp only [FaceRelated, fullTraceFaceAdjacent_eq_traceFaceAdjacent K n M]

theorem fullTraceFaceRelated_eq_traceFaceRelated {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : PerfectMatching (MixedTraceSlots K n)) :
    FaceRelated (transportMatching (fullTraceSlotEquiv K n).symm M) =
      FaceRelated (traceFaceMatching K n M) := by
  funext a b
  exact propext (fullTraceFaceRelated_iff_traceFaceRelated K n M a b)

/-- The two presentations generate literally the same equivalence relation
on every face label, even when some faces have no slots. -/
theorem fullTraceFaceRelated_iff_acrossReachable {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : PerfectMatching (MixedTraceSlots K n)) (a b : Fin s) :
    FaceRelated (transportMatching (fullTraceSlotEquiv K n).symm M) a b ↔
      Relation.EqvGen (AcrossFaceAdjacent K n M) a b := by
  exact (fullTraceFaceRelated_iff_traceFaceRelated K n M a b).trans
    (traceFaceRelated_iff_acrossReachable K n M a b)

/-- The connectedness predicate used in the exact cumulant expansion is
connectivity of all the original face labels, including empty ones. -/
theorem traceMatchingConnected_iff_faceRelated {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : PerfectMatching (MixedTraceSlots K n)) :
    TraceMatchingConnected K n M ↔
      ∀ a b : Fin s, FaceRelated (traceFaceMatching K n M) a b := by
  change (∀ a ∈ (Finset.univ : Finset (Fin s)),
      ∀ b ∈ (Finset.univ : Finset (Fin s)),
        FaceRelated (transportMatching (fullTraceSlotEquiv K n).symm M) a b) ↔ _
  constructor
  · intro h a b
    exact (fullTraceFaceRelated_iff_traceFaceRelated K n M a b).mp
      (h a (Finset.mem_univ a) b (Finset.mem_univ b))
  · intro h a _ b _
    exact (fullTraceFaceRelated_iff_traceFaceRelated K n M a b).mpr (h a b)

/-- A trace matching is connected exactly when any two of its original face
labels can be linked by signed strip crossings. Empty faces are included. -/
theorem traceMatchingConnected_iff_acrossReachable {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : PerfectMatching (MixedTraceSlots K n)) :
    TraceMatchingConnected K n M ↔
      ∀ a b : Fin s, Relation.EqvGen (AcrossFaceAdjacent K n M) a b := by
  constructor
  · intro h a b
    exact (traceFaceRelated_iff_acrossReachable K n M a b).mp
      ((traceMatchingConnected_iff_faceRelated K n M).mp h a b)
  · intro h
    apply (traceMatchingConnected_iff_faceRelated K n M).mpr
    intro a b
    exact (traceFaceRelated_iff_acrossReachable K n M a b).mpr (h a b)

/-- The component partition used for cumulants equals the component
partition of the signed polygon strips, including isolated empty faces. -/
theorem fullTraceComponentPartition_eq_signedTraceComponentPartition {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : PerfectMatching (MixedTraceSlots K n)) :
    componentPartition (transportMatching (fullTraceSlotEquiv K n).symm M) =
      traceFaceComponentPartition K n M := by
  unfold traceFaceComponentPartition componentPartition faceSetoid
  rw [fullTraceFaceAdjacent_eq_traceFaceAdjacent]

/-- Each of the two polygon-boundary moves is among the three generators of
the full flag system. -/
private theorem flagSystemConnected_of_faceSetoid {α : Type*}
    (P : FlagMap α) {f g : α} (h : P.faceSetoid f g) :
    P.system.Connected f g := by
  change Relation.EqvGen (fun u v => P.r0 u = v ∨ P.r1 u = v) f g at h
  induction h with
  | rel u v huv =>
      rcases huv with h0 | h1
      · exact Relation.EqvGen.rel u v ⟨(0 : Fin 3), h0⟩
      · exact Relation.EqvGen.rel u v ⟨(1 : Fin 3), h1⟩
  | refl u => exact P.system.connected_refl u
  | symm u v _ ih => exact P.system.connected_symm ih
  | trans u v w _ _ ihuv ihvw => exact P.system.connected_trans ihuv ihvw

/-- Any two flags of the same original trace are connected by moves around
that trace's polygon boundary. This statement needs no positivity assumption:
the flags themselves witness that their face has sides. -/
theorem traceFlagConnected_of_sameFace {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : PerfectMatching (MixedTraceSlots K n))
    (f g : MixedTraceSlots K n × Bool) (h : f.1.1 = g.1.1) :
    (traceFlagMap K n M).system.Connected f g :=
  flagSystemConnected_of_faceSetoid (traceFlagMap K n M)
    ((traceFlagFaceSetoid_iff_faceLabel K n M f g).mpr h)

/-- A chain of signed Wick-strip crossings on face labels lifts to a path
between arbitrary flags on its endpoint faces. Positivity supplies a flag on
each intermediate face of a transitive chain. -/
theorem traceFlagConnected_of_acrossReachable {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : PerfectMatching (MixedTraceSlots K n))
    (hpos : ∀ j : Fin s, 0 < (traceLetters K (n j)).length)
    (f g : MixedTraceSlots K n × Bool)
    (h : Relation.EqvGen (AcrossFaceAdjacent K n M) f.1.1 g.1.1) :
    (traceFlagMap K n M).system.Connected f g := by
  let P := traceFlagMap K n M
  have lift : ∀ {a b : Fin s},
      Relation.EqvGen (AcrossFaceAdjacent K n M) a b →
        ∀ (u v : MixedTraceSlots K n × Bool),
          u.1.1 = a → v.1.1 = b → P.system.Connected u v := by
    intro a b hab
    induction hab with
    | rel a b hab =>
        intro u v hu hv
        obtain ⟨w, hwa, hwb⟩ := hab
        let z := (traceSignedPairing K n M).across w
        have huw : P.system.Connected u w :=
          traceFlagConnected_of_sameFace K n M u w (hu.trans hwa.symm)
        have hwz : P.system.Connected w z := by
          change P.system.Connected w (P.r2 w)
          exact P.system.connected_generator (2 : Fin 3) w
        have hzv : P.system.Connected z v :=
          traceFlagConnected_of_sameFace K n M z v (hwb.trans hv.symm)
        exact P.system.connected_trans (P.system.connected_trans huw hwz) hzv
    | refl a =>
        intro u v hu hv
        exact traceFlagConnected_of_sameFace K n M u v (hu.trans hv.symm)
    | symm a b _ ih =>
        intro u v hu hv
        exact P.system.connected_symm (ih v u hv hu)
    | trans a b c _ _ ihab ihbc =>
        intro u v hu hv
        let w := traceFaceMark K n b (hpos b)
        have huw : P.system.Connected u w :=
          ihab u w hu (traceFaceMark_face K n b (hpos b))
        have hwv : P.system.Connected w v :=
          ihbc w v (traceFaceMark_face K n b (hpos b)) hv
        exact P.system.connected_trans huw hwv
  exact lift h f g rfl rfl

/-- A connected trace matching with a nonempty word on every labelled face
produces one connected signed flag map. -/
theorem traceFlagMap_connected_of_traceMatchingConnected {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : PerfectMatching (MixedTraceSlots K n))
    (hpos : ∀ j : Fin s, 0 < (traceLetters K (n j)).length)
    (hconn : TraceMatchingConnected K n M) :
    (traceFlagMap K n M).system.IsConnected := by
  intro f g
  apply traceFlagConnected_of_acrossReachable K n M hpos
  exact (traceMatchingConnected_iff_acrossReachable K n M).mp hconn f.1.1 g.1.1

/-- A path in the three-generator flag system projects to a path of trace
faces. Boundary moves stay on one face and a strip crossing is exactly one
`AcrossFaceAdjacent` step. -/
theorem acrossReachable_of_traceFlagConnected {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : PerfectMatching (MixedTraceSlots K n))
    {f g : MixedTraceSlots K n × Bool}
    (h : (traceFlagMap K n M).system.Connected f g) :
    Relation.EqvGen (AcrossFaceAdjacent K n M) f.1.1 g.1.1 := by
  let P := traceFlagMap K n M
  change Relation.EqvGen P.system.Step f g at h
  induction h with
  | rel u v huv =>
      rcases huv with ⟨i, rfl⟩
      refine Fin.cases ?_ (Fin.cases ?_ (fun _ => ?_)) i
      · change Relation.EqvGen (AcrossFaceAdjacent K n M) u.1.1
          ((traceFlagMap K n M).r0 u).1.1
        rw [traceFlagMap_r0_face K n M]
        exact Relation.EqvGen.refl _
      · change Relation.EqvGen (AcrossFaceAdjacent K n M) u.1.1
          ((traceFlagMap K n M).r1 u).1.1
        rw [traceFlagMap_r1_face K n M]
        exact Relation.EqvGen.refl _
      · apply Relation.EqvGen.rel
        refine ⟨u, rfl, ?_⟩
        change ((traceSignedPairing K n M).across u).1.1 =
          (P.system.generator (2 : Fin 3) u).1.1
        rfl
  | refl u => exact Relation.EqvGen.refl _
  | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans u v w _ _ ihuv ihvw => exact Relation.EqvGen.trans _ _ _ ihuv ihvw

/-- With all trace words nonempty, connectivity of the signed flag map is
equivalent to connectivity of the actual trace matching. -/
theorem traceFlagMap_connected_iff_traceMatchingConnected {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : PerfectMatching (MixedTraceSlots K n))
    (hpos : ∀ j : Fin s, 0 < (traceLetters K (n j)).length) :
    (traceFlagMap K n M).system.IsConnected ↔
      TraceMatchingConnected K n M := by
  constructor
  · intro hconn
    apply (traceMatchingConnected_iff_acrossReachable K n M).mpr
    intro a b
    let f := traceFaceMark K n a (hpos a)
    let g := traceFaceMark K n b (hpos b)
    have h := acrossReachable_of_traceFlagConnected K n M (hconn f g)
    simpa only [f, g, traceFaceMark_face] using h
  · exact traceFlagMap_connected_of_traceMatchingConnected K n M hpos

/-- For at least one trace, connectivity of its matching gives connectivity
of the actual incidence multigraph. The nonempty-face hypothesis is needed:
when `s = 0`, the matching condition is vacuous but the graph has no vertex. -/
theorem traceGraph_connected_of_traceMatchingConnected {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : PerfectMatching (MixedTraceSlots K n))
    (hs : 0 < s)
    (hpos : ∀ j : Fin s, 0 < (traceLetters K (n j)).length)
    (hconn : TraceMatchingConnected K n M) :
    (traceGraph K n M).Connected := by
  let j : Fin s := ⟨0, hs⟩
  letI : Nonempty (MixedTraceSlots K n × Bool) :=
    ⟨traceFaceMark K n j (hpos j)⟩
  change (traceFlagMap K n M).toMultigraph.Connected
  exact (traceFlagMap K n M).toMultigraph_connected
    (traceFlagMap_connected_of_traceMatchingConnected K n M hpos hconn)

/-- The graph defect of every connected positive trace matching is at least
minus one, including loop edges and twisted strips. -/
theorem traceGraph_defect_ge_neg_one_of_traceMatchingConnected {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : PerfectMatching (MixedTraceSlots K n))
    (hs : 0 < s)
    (hpos : ∀ j : Fin s, 0 < (traceLetters K (n j)).length)
    (hconn : TraceMatchingConnected K n M) :
    (-1 : ℤ) ≤ (traceGraph K n M).defect :=
  (traceGraph K n M).defect_ge_neg_one
    (traceGraph_connected_of_traceMatchingConnected K n M hs hpos hconn)

end

end GinibreProducts.Ribbon
