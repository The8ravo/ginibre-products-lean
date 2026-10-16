import GinibreProducts.Ribbon.CyclePacketRecovery
import GinibreProducts.Ribbon.FlagConnectivity

/-!
# Comparing the actual cores of two decoded packets

Equality of original matchings transports the actual leaf histories.
Their unique core comparison preserves all original retained flags.
A chosen original root then removes every residual cycle automorphism,
including for periodic words.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.CycleRootedPackets
noncomputable section

open CycleTraceDecoding GinibreProducts.TraceExpansion

variable {K : ℕ} [NeZero K] {τ : Bool} {n : Fin (faceCount τ) → ℕ}

private def traceMatchingIso
    (M M' : Probability.PerfectMatching (MixedTraceSlots K n)) (h : M = M') :
    FlagIso (traceFlagMap K n M) (traceFlagMap K n M') where
  equiv := Equiv.refl _
  map0 _ := by subst M'; rfl
  map1 _ := by subst M'; rfl
  map2 _ := by subst M'; rfl

def cycleFlagCongr {N N' : ℕ} (h : N = N') :
    CycleFlagCoordinates.Flag N ≃ CycleFlagCoordinates.Flag N' :=
  Equiv.prodCongr (finCongr h) (Equiv.refl (Bool × Bool))

def cycleMapCongr {N N' : ℕ} (h : N = N') (hN : 0 < N) (hN' : 0 < N') (τ : Bool) :
    FlagIso (CycleClosure.cycleMap hN τ) (CycleClosure.cycleMap hN' τ) where
  equiv := cycleFlagCongr h
  map0 _ := by subst N'; rfl
  map1 _ := by subst N'; rfl
  map2 _ := by subst N'; rfl

theorem cycleFlagCongr_root {N N' : ℕ} (h : N = N') (hN : 0 < N) (hN' : 0 < N') :
    cycleFlagCongr h (CycleClosure.cycleRoot hN) = CycleClosure.cycleRoot hN' := by
  subst N'
  rfl

namespace RootedPacketAt

variable (P Q : RootedPacketAt K τ n)

theorem originalFlag_injective : Function.Injective P.originalFlag := by
  intro f g h
  apply P.canonicalCycleIso.equiv.injective
  apply P.canonical.transport.inclusion.injective
  rw [P.canonicalCycleIso_inclusion, P.canonicalCycleIso_inclusion, h]

theorem exists_originalCycleComparison (hM : P.matching = Q.matching) :
    ∃ e : FlagIso (CycleClosure.cycleMap P.word.length_pos τ)
        (CycleClosure.cycleMap Q.word.length_pos τ),
      ∀ f, Q.originalFlag (e.equiv f) = P.originalFlag f := by
  let a := traceMatchingIso P.matching Q.matching hM
  obtain ⟨J, t, ht, d, hdO, hdinc⟩ := Q.recovery.history.transfer
    (traceFiniteOrientedRibbon K n P.matching) a (fun _ => rfl)
  have hminJ : ∀ v, 2 ≤ J.graph.degree v := by
    intro v
    change 2 ≤ J.map.toMultigraph.degree v
    rw [d.incidenceEquiv.degree_eq]
    exact Q.recovery_min_degree _
  obtain ⟨e, he, _, _, _⟩ := P.recovery.history.exists_coreComparison ht
    P.recovery_min_degree hminJ
  let c := P.recovery.iso.symm.trans ((e.trans d).trans Q.recovery.iso)
  refine ⟨c, ?_⟩
  intro f
  change Q.originalFlag (Q.recovery.iso.equiv
    (d.equiv (e.equiv (P.recovery.iso.equiv.symm f)))) = _
  have hQ := Q.recovery.inclusion
    (d.equiv (e.equiv (P.recovery.iso.equiv.symm f)))
  have hT : Q.recovery.transport.inclusion
      (d.equiv (e.equiv (P.recovery.iso.equiv.symm f))) =
        t.inclusion (e.equiv (P.recovery.iso.equiv.symm f)) :=
    (hdinc (e.equiv (P.recovery.iso.equiv.symm f))).symm
  have hP := he (P.recovery.iso.equiv.symm f)
  have hlast := P.recovery.inclusion (P.recovery.iso.equiv.symm f)
  exact hQ.symm.trans (hT.trans (hP.trans
    (hlast.trans (congrArg P.originalFlag (P.recovery.iso.equiv.apply_symm_apply f)))))

theorem length_eq_of_matching (hM : P.matching = Q.matching) : P.length = Q.length := by
  obtain ⟨e, _⟩ := P.exists_originalCycleComparison Q hM
  have h := Fintype.card_congr e.incidenceEquiv.vertices
  rw [CycleClosure.cycleMap_vertex_card, CycleClosure.cycleMap_vertex_card] at h
  exact h

/-- A fixed literal root determines the full cycle chart, without requiring
the color word to have full period. -/
theorem originalFlag_congr_of_root (hM : P.matching = Q.matching)
    (hroot : P.originalFlag (CycleClosure.cycleRoot P.word.length_pos) =
      Q.originalFlag (CycleClosure.cycleRoot Q.word.length_pos)) :
    ∀ f, Q.originalFlag
      (cycleFlagCongr (P.length_eq_of_matching Q hM) f) = P.originalFlag f := by
  obtain ⟨e, he⟩ := P.exists_originalCycleComparison Q hM
  let c := cycleMapCongr (P.length_eq_of_matching Q hM)
    P.word.length_pos Q.word.length_pos τ
  have hbase : e.equiv (CycleClosure.cycleRoot P.word.length_pos) =
      c.equiv (CycleClosure.cycleRoot P.word.length_pos) := by
    apply Q.originalFlag_injective
    rw [he]
    exact hroot.trans (congrArg Q.originalFlag
      (cycleFlagCongr_root (P.length_eq_of_matching Q hM)
        P.word.length_pos Q.word.length_pos).symm)
  have hconn := (CycleClosure.cycleMap P.word.length_pos τ).system_connected_of_toMultigraph_connected
      (CycleClosure.cycleMap_connected P.word.length_pos τ)
  have heq := (CycleClosure.cycleMap P.word.length_pos τ).system.hom_ext hconn
    (CycleClosure.cycleMap Q.word.length_pos τ).system e.equiv c.equiv
    (fun i f => e.map_generator i f) (fun i f => c.map_generator i f)
    (CycleClosure.cycleRoot P.word.length_pos) hbase
  intro f
  change Q.originalFlag (c.equiv f) = _
  rw [← heq]
  exact he f

end RootedPacketAt
end
end GinibreProducts.Ribbon.CycleRootedPackets
