import GinibreProducts.Ribbon.LeafCoreHistory
import GinibreProducts.Ribbon.PruningCornerArrival
import GinibreProducts.Ribbon.AttachedTreeFlagMap

/-!
# The canonical actual ribbon two-core

Any two strict leaf histories ending at minimum degree two retain exactly
the same original flags. The first-return boundary order then gives their
unique flag isomorphism commuting with those inclusions. Their actual
corner contractions and face maps commute with the same isomorphism.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.RibbonPruningTransport
noncomputable section

variable {F H J : FiniteOrientedRibbon}
    {t : RibbonPruningTransport F H} {u : RibbonPruningTransport F J}

private theorem flagIso_eq_of_equiv_eq {α β : Type*} {M : FlagMap α} {N : FlagMap β}
    (e f : FlagIso M N) (h : e.equiv = f.equiv) : e = f := by
  cases e
  cases f
  cases h
  rfl

theorem IsLeafPruning.exists_coreComparison (ht : t.IsLeafPruning) (hu : u.IsLeafPruning)
    (hminH : ∀ v, 2 ≤ H.graph.degree v) (hminJ : ∀ v, 2 ≤ J.graph.degree v) :
    ∃ e : FlagIso H.map J.map,
      (∀ f, u.inclusion (e.equiv f) = t.inclusion f) ∧
      (∀ f, J.orientation.endpoint (e.equiv f) = H.orientation.endpoint f) ∧
      (∀ c, e.cornerEquiv (t.corners c) = u.corners c) ∧
      ∀ r, e.faceEquiv (t.faces r) = u.faces r := by
  obtain ⟨eH, _, hdH⟩ := ht.exists_twoCore_incidenceEquiv hminH
  obtain ⟨eJ, _, hdJ⟩ := hu.exists_twoCore_incidenceEquiv hminJ
  refine ⟨t.sameCarrierFlagIso u eH eJ hdH hdJ ht hu, ?_, ?_, ?_, ?_⟩
  · exact t.sameCarrierEquiv_inclusion u eH eJ hdH hdJ
  · exact t.sameCarrierEquiv_orientation u eH eJ hdH hdJ
  · exact t.sameCarrierFlagIso_corner_transport u eH eJ hdH hdJ ht hu
      ht.contractsDeletedSides hu.contractsDeletedSides
  · exact t.sameCarrierFlagIso_face_transport u eH eJ hdH hdJ ht hu
      ht.contractsDeletedSides hu.contractsDeletedSides

theorem IsLeafPruning.existsUnique_coreFlagIso (ht : t.IsLeafPruning) (hu : u.IsLeafPruning)
    (hminH : ∀ v, 2 ≤ H.graph.degree v) (hminJ : ∀ v, 2 ≤ J.graph.degree v) :
    ∃! e : FlagIso H.map J.map, ∀ f, u.inclusion (e.equiv f) = t.inclusion f := by
  obtain ⟨e, he, _, _, _⟩ := ht.exists_coreComparison hu hminH hminJ
  refine ⟨e, he, ?_⟩
  intro d hd
  apply flagIso_eq_of_equiv_eq d e
  apply Equiv.ext
  intro f
  exact u.inclusion.injective ((hd f).trans (he f).symm)

def IsLeafPruning.coreFlagIso (ht : t.IsLeafPruning) (hu : u.IsLeafPruning)
    (hminH : ∀ v, 2 ≤ H.graph.degree v) (hminJ : ∀ v, 2 ≤ J.graph.degree v) :
    FlagIso H.map J.map :=
  Classical.choose (ht.existsUnique_coreFlagIso hu hminH hminJ)

theorem IsLeafPruning.coreFlagIso_inclusion (ht : t.IsLeafPruning) (hu : u.IsLeafPruning)
    (hminH : ∀ v, 2 ≤ H.graph.degree v) (hminJ : ∀ v, 2 ≤ J.graph.degree v)
    (f : H.Flag) :
    u.inclusion ((ht.coreFlagIso hu hminH hminJ).equiv f) = t.inclusion f :=
  (Classical.choose_spec (ht.existsUnique_coreFlagIso hu hminH hminJ)).1 f

theorem IsLeafPruning.coreFlagIso_unique (ht : t.IsLeafPruning) (hu : u.IsLeafPruning)
    (hminH : ∀ v, 2 ≤ H.graph.degree v) (hminJ : ∀ v, 2 ≤ J.graph.degree v)
    (e : FlagIso H.map J.map) (he : ∀ f, u.inclusion (e.equiv f) = t.inclusion f) :
    e = ht.coreFlagIso hu hminH hminJ :=
  (Classical.choose_spec (ht.existsUnique_coreFlagIso hu hminH hminJ)).2 e he

theorem IsLeafPruning.coreFlagIso_corner (ht : t.IsLeafPruning) (hu : u.IsLeafPruning)
    (hminH : ∀ v, 2 ≤ H.graph.degree v) (hminJ : ∀ v, 2 ≤ J.graph.degree v)
    (c : F.map.Corner) :
    (ht.coreFlagIso hu hminH hminJ).cornerEquiv (t.corners c) = u.corners c := by
  obtain ⟨e, he, _, hcorner, _⟩ := ht.exists_coreComparison hu hminH hminJ
  rw [← ht.coreFlagIso_unique hu hminH hminJ e he]
  exact hcorner c

theorem IsLeafPruning.coreFlagIso_face (ht : t.IsLeafPruning) (hu : u.IsLeafPruning)
    (hminH : ∀ v, 2 ≤ H.graph.degree v) (hminJ : ∀ v, 2 ≤ J.graph.degree v)
    (r : F.map.Face) :
    (ht.coreFlagIso hu hminH hminJ).faceEquiv (t.faces r) = u.faces r := by
  obtain ⟨e, he, _, _, hface⟩ := ht.exists_coreComparison hu hminH hminJ
  rw [← ht.coreFlagIso_unique hu hminH hminJ e he]
  exact hface r

end
end GinibreProducts.Ribbon.RibbonPruningTransport
