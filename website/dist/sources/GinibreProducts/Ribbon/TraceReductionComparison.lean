import GinibreProducts.Ribbon.TraceReducedCore
import GinibreProducts.Ribbon.LeafCoreUniqueness
import GinibreProducts.Ribbon.SuppressionNaturality

/-!
# Comparing two actual reductions of the same Wick matching

Canonical leaf-core comparison transports one actual degree-two history
to the other core carrier. The canonical high-vertex flag carrier then
identifies the final maps. The resulting square commutes on every original
surviving flag; no common choice of pruning or suppression order is assumed.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.TraceReducedCore
noncomputable section

open TraceExpansion

variable {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}
    (D E : TraceReducedCore K n M)

def originalInclusion : D.reduced.Flag ↪ (traceFiniteOrientedRibbon K n M).Flag :=
  D.suppression.inclusion.trans D.pruning.transport.inclusion

theorem originalInclusion_endpoint (f : D.reduced.Flag) :
    (traceFiniteOrientedRibbon K n M).orientation.endpoint (D.originalInclusion f) =
      D.reduced.orientation.endpoint f := by
  change (traceFiniteOrientedRibbon K n M).orientation.endpoint
    (D.pruning.transport.inclusion (D.suppression.inclusion f)) = _
  rw [← D.pruning.transport.orientation, ← D.suppression.orientation]

/-- The same comparison identifies the intermediate core corners, the
suppressed surviving flags, and the prescribed endpoint roles. -/
theorem exists_reductionComparison :
    ∃ e : FlagIso D.pruning.core.map E.pruning.core.map,
      ∃ r : FlagIso D.reduced.map E.reduced.map,
        (∀ f, E.pruning.transport.inclusion (e.equiv f) =
          D.pruning.transport.inclusion f) ∧
        (∀ f, E.pruning.core.orientation.endpoint (e.equiv f) =
          D.pruning.core.orientation.endpoint f) ∧
        (∀ c, e.cornerEquiv (D.pruning.transport.corners c) =
          E.pruning.transport.corners c) ∧
        (∀ f, e.equiv (D.suppression.inclusion f) =
          E.suppression.inclusion (r.equiv f)) ∧
        (∀ f, E.reduced.orientation.endpoint (r.equiv f) =
          D.reduced.orientation.endpoint f) := by
  obtain ⟨e, he, hO, hc, _⟩ :=
    D.pruning.history.exists_coreComparison E.pruning.history
      D.pruning.min_degree E.pruning.min_degree
  obtain ⟨J, u, hu, d, hd, hinc⟩ := E.history.transfer D.pruning.core e hO
  have hminJ : ∀ v, 3 ≤ J.graph.degree v := by
    intro v
    change 3 ≤ J.map.toMultigraph.degree v
    rw [d.degree_eq v]
    exact E.min_degree _
  let hcarrier := D.history.carrier_eq hu D.pruning.min_degree D.min_degree hminJ
  let c := D.suppression.sameCarrierFlagIso u hcarrier D.history.isSuppression hu.isSuppression
  let r := c.trans d
  have hsquare (f : D.reduced.Flag) :
      e.equiv (D.suppression.inclusion f) = E.suppression.inclusion (r.equiv f) := by
    have hh := D.suppression.sameCarrierEquiv_inclusion u hcarrier f
    exact (congrArg e.equiv hh).symm.trans (hinc (c.equiv f))
  refine ⟨e, r, he, hO, hc, hsquare, ?_⟩
  intro f
  rw [E.suppression.orientation, ← hsquare, hO, ← D.suppression.orientation]

/-- Final maps have a full isomorphism commuting with the literal original
surviving flag inclusions, independently of both reduction orders. -/
theorem exists_originalComparison :
    ∃ r : FlagIso D.reduced.map E.reduced.map,
      (∀ f, E.originalInclusion (r.equiv f) = D.originalInclusion f) ∧
        ∀ f, E.reduced.orientation.endpoint (r.equiv f) =
          D.reduced.orientation.endpoint f := by
  obtain ⟨e, r, he, _, _, hs, hr⟩ := D.exists_reductionComparison E
  refine ⟨r, ?_, hr⟩
  intro f
  change E.pruning.transport.inclusion (E.suppression.inclusion (r.equiv f)) = _
  rw [← hs, he]
  rfl

private theorem reduction_iso_ext {α β : Type*} {A : FlagMap α} {B : FlagMap β}
    {e f : FlagIso A B} (h : e.equiv = f.equiv) : e = f := by
  cases e
  cases f
  cases h
  rfl

theorem existsUnique_originalComparison :
    ∃! r : FlagIso D.reduced.map E.reduced.map,
      ∀ f, E.originalInclusion (r.equiv f) = D.originalInclusion f := by
  obtain ⟨r, hr, _⟩ := D.exists_originalComparison E
  refine ⟨r, hr, ?_⟩
  intro e he
  apply reduction_iso_ext
  apply Equiv.ext
  intro f
  exact E.originalInclusion.injective ((he f).trans (hr f).symm)

end
end GinibreProducts.Ribbon.TraceReducedCore
