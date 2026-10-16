import GinibreProducts.Ribbon.CycleRootedPackets
import GinibreProducts.Ribbon.LeafCoreUniqueness
import GinibreProducts.Ribbon.PruningGapNaturality

/-!
# The canonical original core of a decoded cycle packet

The decoder's strict leaf history and the canonical trace extraction
retain the same original flags.  Their unique comparison gives an actual
cycle isomorphism into the canonical core, commuting with every surviving
original occurrence and preserving the prescribed endpoint roles.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.CycleRootedPackets
noncomputable section

open CycleTraceDecoding
open GinibreProducts.TraceExpansion

variable {K : ℕ} [NeZero K] {τ : Bool} {n : Fin (faceCount τ) → ℕ}

private def castFlag {s : ℕ} {m n : Fin s → ℕ} (h : m = n)
    (f : MixedTraceSlots K m × Bool) : MixedTraceSlots K n × Bool := h ▸ f

namespace RootedPacketAt

variable (P : RootedPacketAt K τ n)

/-- The same original last-slot flag after the proved power transport. -/
def originalFlag (f : CycleFlagCoordinates.Flag P.length) : MixedTraceSlots K n × Bool :=
  castFlag P.powers_eq (P.packet.expansionIso.equiv (P.packet.retainedFlag f))

theorem exists_recovery :
    ∃ C : FiniteOrientedRibbon,
      ∃ t : RibbonPruningTransport (traceFiniteOrientedRibbon K n P.matching) C,
        t.IsLeafPruning ∧ ∃ e : FlagIso C.map (CycleClosure.cycleMap P.word.length_pos τ),
          (∀ f, (P.word.orientation τ).endpoint (e.equiv f) = C.orientation.endpoint f) ∧
          ∀ f, t.inclusion f = P.originalFlag (e.equiv f) := by
  rcases P with ⟨N, W, p, hlower, hpowers⟩
  subst n
  exact p.exists_leafPruning

structure Recovery where
  core : FiniteOrientedRibbon
  transport : RibbonPruningTransport (traceFiniteOrientedRibbon K n P.matching) core
  history : transport.IsLeafPruning
  iso : FlagIso core.map (CycleClosure.cycleMap P.word.length_pos τ)
  endpoint : ∀ f, (P.word.orientation τ).endpoint (iso.equiv f) = core.orientation.endpoint f
  inclusion : ∀ f, transport.inclusion f = P.originalFlag (iso.equiv f)

private theorem recovery_nonempty : Nonempty (Recovery P) := by
  obtain ⟨C, t, ht, e, he, hi⟩ := P.exists_recovery
  exact ⟨⟨C, t, ht, e, he, hi⟩⟩

def recovery : Recovery P := Classical.choice P.recovery_nonempty

theorem recovery_min_degree (v : P.recovery.core.graph.Vertex) :
    2 ≤ P.recovery.core.graph.degree v := by
  change 2 ≤ P.recovery.core.map.toMultigraph.degree v
  rw [P.recovery.iso.incidenceEquiv.degree_eq]
  exact le_of_eq (CycleClosure.cycleMap_degree_two P.word.length_pos τ _).symm

theorem faceCount_pos : 0 < faceCount τ := by cases τ <;> decide

/-- This is the same canonical extraction used by the forward construction. -/
def canonical : TraceCorePruning K n P.matching :=
  TraceZeroCore.extract P.zeroMatching (faceCount_pos (τ := τ)) (NeZero.pos K) P.powers_pos

def recoveryComparison : FlagIso P.recovery.core.map P.canonical.core.map :=
  P.recovery.history.coreFlagIso P.canonical.history P.recovery_min_degree P.canonical.min_degree

theorem recoveryComparison_inclusion (f : P.recovery.core.Flag) :
    P.canonical.transport.inclusion (P.recoveryComparison.equiv f) =
      P.recovery.transport.inclusion f :=
  P.recovery.history.coreFlagIso_inclusion P.canonical.history
    P.recovery_min_degree P.canonical.min_degree f

theorem recoveryComparison_endpoint (f : P.recovery.core.Flag) :
    P.canonical.core.orientation.endpoint (P.recoveryComparison.equiv f) =
      P.recovery.core.orientation.endpoint f := by
  rw [P.canonical.transport.orientation, P.recoveryComparison_inclusion,
    ← P.recovery.transport.orientation]

def canonicalCycleIso :
    FlagIso (CycleClosure.cycleMap P.word.length_pos τ) P.canonical.core.map :=
  P.recovery.iso.symm.trans P.recoveryComparison

/-- The comparison preserves the original flag, not only its graph class. -/
theorem canonicalCycleIso_inclusion (f : CycleFlagCoordinates.Flag P.length) :
    P.canonical.transport.inclusion (P.canonicalCycleIso.equiv f) = P.originalFlag f := by
  change P.canonical.transport.inclusion
    (P.recoveryComparison.equiv (P.recovery.iso.equiv.symm f)) = _
  rw [P.recoveryComparison_inclusion, P.recovery.inclusion,
    P.recovery.iso.equiv.apply_symm_apply]

theorem canonicalCycleIso_endpoint (f : CycleFlagCoordinates.Flag P.length) :
    P.canonical.core.orientation.endpoint (P.canonicalCycleIso.equiv f) =
      (P.word.orientation τ).endpoint f := by
  change P.canonical.core.orientation.endpoint
    (P.recoveryComparison.equiv (P.recovery.iso.equiv.symm f)) = _
  rw [P.recoveryComparison_endpoint, ← P.recovery.endpoint,
    P.recovery.iso.equiv.apply_symm_apply]

def canonicalRoot : P.canonical.core.orientation.StartFlag :=
  ⟨P.canonicalCycleIso.equiv (CycleClosure.cycleRoot P.word.length_pos),
    (P.canonicalCycleIso_endpoint _).trans rfl⟩

theorem canonicalRoot_original :
    P.canonical.transport.inclusion P.canonicalRoot.val =
      P.originalFlag (CycleClosure.cycleRoot P.word.length_pos) :=
  P.canonicalCycleIso_inclusion _

/-- No alternative rooted cycle chart with the same surviving original
flags can change the actual canonical core identification. -/
theorem canonicalCycleIso_unique
    (e : FlagIso (CycleClosure.cycleMap P.word.length_pos τ) P.canonical.core.map)
    (he : ∀ f, P.canonical.transport.inclusion (e.equiv f) = P.originalFlag f) :
    e.equiv = P.canonicalCycleIso.equiv := by
  apply Equiv.ext
  intro f
  exact P.canonical.transport.inclusion.injective
    ((he f).trans (P.canonicalCycleIso_inclusion f).symm)

end RootedPacketAt
end
end GinibreProducts.Ribbon.CycleRootedPackets
