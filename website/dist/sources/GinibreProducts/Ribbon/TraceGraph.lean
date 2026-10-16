import GinibreProducts.Ribbon.TraceGluing
import GinibreProducts.Ribbon.SignedPairingQuotients
import GinibreProducts.Ribbon.FlagMultigraph
import GinibreProducts.Ribbon.TraceVertexEquiv
import GinibreProducts.Ribbon.TraceFaceOrbit
import Lean.Elab.Tactic.Omega

/-!
# The incidence multigraph of an actual Ginibre Wick pairing

The sides are the individual ordered matrix letters in the trace words.
Each real Wick pair glues exactly two sides, with the endpoint twist specified
by their transpose signs. The resulting flag map supplies an incidence
multigraph, including two distinct incidences for a loop. No connectedness or
orientability assumption is used in the counting statements.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

noncomputable section

open TraceExpansion

/-- The multigraph carried by the signed flag map of the literal trace words
and an actual real Wick matching. Color compatibility is needed for a term to
survive the Gaussian sum, but the graph is defined for every matching. -/
def traceGraph {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) : FiniteMultigraph :=
  (traceFlagMap K n M).toMultigraph

/-- The graph construction applied to a matching occurring in the exact
color-compatible Wick quotient sum. -/
def compatibleTraceGraph {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : {M : Probability.PerfectMatching (MixedTraceSlots K n) //
      WickQuotient.traceColorCompatible K n M}) : FiniteMultigraph :=
  traceGraph K n M.val

/-- A graph dart retains the vertex class of its endpoint flag. -/
@[simp] theorem traceGraph_dartVertex {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (f : MixedTraceSlots K n × Bool) :
    (traceGraph K n M).vertex
        (Quotient.mk (traceFlagMap K n M).halfedgeSetoid f) =
      Quotient.mk (traceFlagMap K n M).vertexSetoid f := rfl

/-- Flipping a graph dart crosses the same edge strip at its other end.
This operation remains fixed-point-free even for a loop. -/
@[simp] theorem traceGraph_dartFlip {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (f : MixedTraceSlots K n × Bool) :
    (traceGraph K n M).edgeFlip
        (Quotient.mk (traceFlagMap K n M).halfedgeSetoid f) =
      Quotient.mk (traceFlagMap K n M).halfedgeSetoid
        ((traceFlagMap K n M).r0 f) := rfl

/-- The graph edges are the unordered Wick pairs of letter occurrences. -/
def traceGraphEdgeEquiv {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) :
    (traceGraph K n M).Edge ≃ (traceSignedPairing K n M).Pair :=
  (traceFlagMap K n M).edgeEquiv.symm.trans
    ((traceSignedPairing K n M).edgeEquiv (traceNext K n))

/-- There are `2 K` side occurrences per trace power, before pairing. -/
theorem traceFlagSideCount {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) :
    Nat.card (traceFlagMap K n M).Side = 2 * K * ∑ j : Fin s, n j := by
  have hside := (traceSignedPairing K n M).card_side (traceNext K n)
  change Nat.card (traceFlagMap K n M).Side =
    Nat.card (MixedTraceSlots K n) at hside
  rw [hside, Nat.card_eq_fintype_card]
  exact card_mixedTraceSlots K n

/-- Each Wick edge glues exactly two of the original side occurrences. -/
theorem traceGraph_edgeCount {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) :
    (traceGraph K n M).edgeCount = K * ∑ j : Fin s, n j := by
  have hpairs := (traceSignedPairing K n M).card_edge_mul_two (traceNext K n)
  change Nat.card (traceFlagMap K n M).Edge * 2 =
    Nat.card (MixedTraceSlots K n) at hpairs
  have hslots : Nat.card (MixedTraceSlots K n) =
      2 * K * ∑ j : Fin s, n j := by
    rw [Nat.card_eq_fintype_card]
    exact card_mixedTraceSlots K n
  have hgraph := (traceFlagMap K n M).natCard_edge_eq_edgeCount
  change Nat.card (traceFlagMap K n M).Edge =
    (traceGraph K n M).edgeCount at hgraph
  rw [hslots, hgraph] at hpairs
  simp only [Nat.mul_assoc] at hpairs
  omega

/-- The two incidences of every Wick edge give the graph its dart count. -/
theorem traceGraph_dartCount {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) :
    Fintype.card (traceGraph K n M).Dart =
      2 * K * ∑ j : Fin s, n j := by
  rw [(traceGraph K n M).card_dart_eq_two_mul_edgeCount,
    traceGraph_edgeCount]
  simp only [Nat.mul_assoc]

/-- In the positive-power range, the graph vertices are precisely the free
matrix-index classes of the exact Wick label count. -/
theorem traceGraph_vertexCount {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (hK : 0 < K) (hn : ∀ j : Fin s, 0 < n j) :
    Fintype.card (traceGraph K n M).Vertex =
      WickQuotient.traceVertexCount K n M := by
  have hinst : (traceGraph K n M).instFintypeVertex =
      traceFlagVertexFintype K n M := Subsingleton.elim _ _
  change @Fintype.card (traceFlagMap K n M).Vertex
    (traceGraph K n M).instFintypeVertex =
      WickQuotient.traceVertexCount K n M
  rw [hinst]
  exact traceFlagVertex_card_eq_traceVertexCount_of_pos K n M hK hn

/-- Every positive-length original trace is one face orbit. -/
theorem traceGraph_faceCount {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (hK : 0 < K) (hn : ∀ j : Fin s, 0 < n j) :
    Fintype.card (traceFlagMap K n M).Face = s :=
  traceFlagFace_card_of_pos K n M (traceWordLength_pos_of_pos K n hK hn)

/-- The manuscript's integer excess `h = E - V` is the literal multigraph
defect. It is independent of whether the ribbon strip is twisted. -/
theorem traceGraph_defect {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (hK : 0 < K) (hn : ∀ j : Fin s, 0 < n j) :
    (traceGraph K n M).defect =
      ((K * ∑ j : Fin s, n j) : ℤ) -
        (WickQuotient.traceVertexCount K n M : ℤ) := by
  unfold FiniteMultigraph.defect
  rw [traceGraph_edgeCount K n M, traceGraph_vertexCount K n M hK hn]
  rfl

end

end GinibreProducts.Ribbon

