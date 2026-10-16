import GinibreProducts.Ribbon.PruningHistory
import GinibreProducts.Ribbon.PruningFlagCarrier
import GinibreProducts.Ribbon.FlagLeafFirstReturn
import GinibreProducts.Ribbon.FirstReturn
import GinibreProducts.Ribbon.FlagIso

/-!
# Canonical boundary order of an actual pruned ribbon

Each deletion is a first return on actual oriented side starts.  Literal
first-return arcs compose through the indexed leaf history.  Two histories
with the same retained original flags therefore have the same boundary
permutation and all three flag moves.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

namespace RibbonPruningTransport

variable {F H J : FiniteOrientedRibbon}

def startFlagEmbedding (t : RibbonPruningTransport F H) :
    H.orientation.StartFlag ↪ F.orientation.StartFlag where
  toFun f := ⟨t.inclusion f.val, (t.orientation f.val).symm.trans f.property⟩
  inj' _f _g h := Subtype.ext (t.inclusion.injective (congrArg Subtype.val h))

@[simp] theorem startFlagEmbedding_val (t : RibbonPruningTransport F H)
    (f : H.orientation.StartFlag) :
    (t.startFlagEmbedding f).val = t.inclusion f.val := rfl

@[simp] theorem startFlagEmbedding_trans (a : RibbonPruningTransport F H)
    (b : RibbonPruningTransport H J) (f : J.orientation.StartFlag) :
    (a.trans b).startFlagEmbedding f = a.startFlagEmbedding (b.startFlagEmbedding f) := rfl

/-- A first-return certificate concerns the actual embedded occurrences. -/
def FirstReturnCompatible (t : RibbonPruningTransport F H) : Prop :=
  ∀ f : H.orientation.StartFlag,
    FirstReturn.NextHit F.orientation.boundaryStep (Set.range t.startFlagEmbedding)
      (t.startFlagEmbedding f) (t.startFlagEmbedding (H.orientation.boundaryStep f))

theorem firstReturnCompatible_refl (F : FiniteOrientedRibbon) :
    (refl F).FirstReturnCompatible := by
  intro f
  exact .step f ⟨F.orientation.boundaryStep f, rfl⟩

theorem FirstReturnCompatible.trans {a : RibbonPruningTransport F H}
    {b : RibbonPruningTransport H J} (ha : a.FirstReturnCompatible)
    (hb : b.FirstReturnCompatible) : (a.trans b).FirstReturnCompatible := by
  intro f
  have h := (hb f).map_induced a.startFlagEmbedding ha
  have hset : a.startFlagEmbedding '' Set.range b.startFlagEmbedding =
      Set.range (a.trans b).startFlagEmbedding := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨b.startFlagEmbedding z, ⟨z, rfl⟩, rfl⟩
  rw [hset] at h
  exact h

theorem firstReturnCompatible_leaf (F : FiniteOrientedRibbon)
    (D : F.map.LocalLeafData) : (F.leafTransport D).FirstReturnCompatible := by
  intro f
  obtain ⟨n, hn, heq, havoid⟩ := D.boundaryStep_first_return F.orientation f
  have hfirst : FirstReturn.IsFirst F.orientation.boundaryStep
      (Set.range (F.leafTransport D).startFlagEmbedding)
      ((F.leafTransport D).startFlagEmbedding f) n := by
    refine ⟨hn, ?_, ?_⟩
    · exact ⟨(F.removeLeaf D).orientation.boundaryStep f, heq⟩
    · intro i hi hin
      exact havoid i hi hin
  have h := hfirst.nextHit
  change (F.leafTransport D).startFlagEmbedding
    ((F.removeLeaf D).orientation.boundaryStep f) =
      (F.orientation.boundaryStep^[n])
        ((F.leafTransport D).startFlagEmbedding f) at heq
  rw [← heq] at h
  exact h

theorem IsLeafPruning.firstReturnCompatible {t : RibbonPruningTransport F H}
    (history : t.IsLeafPruning) : t.FirstReturnCompatible := by
  induction history with
  | refl F => exact firstReturnCompatible_refl F
  | leaf F D tail _ ih => exact (firstReturnCompatible_leaf F D).trans ih

theorem mem_range_startFlagEmbedding_iff (t : RibbonPruningTransport F H)
    (f : F.orientation.StartFlag) :
    (∃ g, t.startFlagEmbedding g = f) ↔ ∃ g, t.inclusion g = f.val := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g.val, congrArg Subtype.val hg⟩
  · rintro ⟨g, hg⟩
    have hp : H.orientation.endpoint g = false := by
      rw [t.orientation, hg]
      exact f.property
    exact ⟨⟨g, hp⟩, Subtype.ext hg⟩

theorem sameCarrier_start_range (t : RibbonPruningTransport F H)
    (u : RibbonPruningTransport F J) {T : Finset F.graph.Vertex}
    (eH : FiniteMultigraph.IncidenceEquiv H.graph (F.graph.inducedGraph T))
    (eJ : FiniteMultigraph.IncidenceEquiv J.graph (F.graph.inducedGraph T))
    (hdH : ∀ h, (eH.darts h).val = t.halfedgeEmbedding h)
    (hdJ : ∀ h, (eJ.darts h).val = u.halfedgeEmbedding h) :
    Set.range t.startFlagEmbedding = Set.range u.startFlagEmbedding := by
  ext f
  exact (t.mem_range_startFlagEmbedding_iff f).trans
    ((t.inclusion_range_iff eH hdH f.val).trans
      ((u.inclusion_range_iff eJ hdJ f.val).symm.trans
        (u.mem_range_startFlagEmbedding_iff f).symm))

/-- Equality of the first-return arcs proves the literal boundary-step
conjugacy, keeping every repeated occurrence distinct. -/
theorem sameCarrierEquiv_boundary (t : RibbonPruningTransport F H)
    (u : RibbonPruningTransport F J) {T : Finset F.graph.Vertex}
    (eH : FiniteMultigraph.IncidenceEquiv H.graph (F.graph.inducedGraph T))
    (eJ : FiniteMultigraph.IncidenceEquiv J.graph (F.graph.inducedGraph T))
    (hdH : ∀ h, (eH.darts h).val = t.halfedgeEmbedding h)
    (hdJ : ∀ h, (eJ.darts h).val = u.halfedgeEmbedding h)
    (ht : t.FirstReturnCompatible) (hu : u.FirstReturnCompatible)
    (f : H.orientation.StartFlag) :
    t.sameCarrierEquiv u eH eJ hdH hdJ (H.map.r1 (H.map.r0 f.val)) =
      J.map.r1 (J.map.r0 (t.sameCarrierEquiv u eH eJ hdH hdJ f.val)) := by
  let g : J.orientation.StartFlag :=
    ⟨t.sameCarrierEquiv u eH eJ hdH hdJ f.val,
      (t.sameCarrierEquiv_orientation u eH eJ hdH hdJ f.val).trans f.property⟩
  have hstart : u.startFlagEmbedding g = t.startFlagEmbedding f :=
    Subtype.ext (t.sameCarrierEquiv_inclusion u eH eJ hdH hdJ f.val)
  have hJ := hu g
  rw [hstart, ← t.sameCarrier_start_range u eH eJ hdH hdJ] at hJ
  have hends := (ht f).unique hJ
  have hvals := congrArg Subtype.val hends
  apply u.inclusion.injective
  rw [t.sameCarrierEquiv_inclusion]
  exact hvals

theorem sameCarrierEquiv_corner_of_endpoint_true (t : RibbonPruningTransport F H)
    (u : RibbonPruningTransport F J) {T : Finset F.graph.Vertex}
    (eH : FiniteMultigraph.IncidenceEquiv H.graph (F.graph.inducedGraph T))
    (eJ : FiniteMultigraph.IncidenceEquiv J.graph (F.graph.inducedGraph T))
    (hdH : ∀ h, (eH.darts h).val = t.halfedgeEmbedding h)
    (hdJ : ∀ h, (eJ.darts h).val = u.halfedgeEmbedding h)
    (ht : t.FirstReturnCompatible) (hu : u.FirstReturnCompatible)
    (f : H.Flag) (hf : H.orientation.endpoint f = true) :
    t.sameCarrierEquiv u eH eJ hdH hdJ (H.map.r1 f) =
      J.map.r1 (t.sameCarrierEquiv u eH eJ hdH hdJ f) := by
  have hp : H.orientation.endpoint (H.map.r0 f) = false := by
    rw [H.orientation.along, hf]
    rfl
  have h := t.sameCarrierEquiv_boundary u eH eJ hdH hdJ ht hu ⟨H.map.r0 f, hp⟩
  rw [H.map.involutive0, t.sameCarrierEquiv_along, J.map.involutive0] at h
  exact h

theorem sameCarrierEquiv_corner (t : RibbonPruningTransport F H)
    (u : RibbonPruningTransport F J) {T : Finset F.graph.Vertex}
    (eH : FiniteMultigraph.IncidenceEquiv H.graph (F.graph.inducedGraph T))
    (eJ : FiniteMultigraph.IncidenceEquiv J.graph (F.graph.inducedGraph T))
    (hdH : ∀ h, (eH.darts h).val = t.halfedgeEmbedding h)
    (hdJ : ∀ h, (eJ.darts h).val = u.halfedgeEmbedding h)
    (ht : t.FirstReturnCompatible) (hu : u.FirstReturnCompatible) (f : H.Flag) :
    t.sameCarrierEquiv u eH eJ hdH hdJ (H.map.r1 f) =
      J.map.r1 (t.sameCarrierEquiv u eH eJ hdH hdJ f) := by
  cases hf : H.orientation.endpoint f with
  | true => exact t.sameCarrierEquiv_corner_of_endpoint_true u eH eJ hdH hdJ ht hu f hf
  | false =>
      have hp : H.orientation.endpoint (H.map.r1 f) = true := by
        rw [H.orientation.corner, hf]
        rfl
      have h := t.sameCarrierEquiv_corner_of_endpoint_true u eH eJ hdH hdJ ht hu
        (H.map.r1 f) hp
      rw [H.map.involutive1] at h
      have h' := congrArg J.map.r1 h
      rw [J.map.involutive1] at h'
      exact h'.symm

/-- The flag isomorphism between any two actual leaf-pruning realizations
of the same retained original incidence graph. -/
def sameCarrierFlagIso (t : RibbonPruningTransport F H)
    (u : RibbonPruningTransport F J) {T : Finset F.graph.Vertex}
    (eH : FiniteMultigraph.IncidenceEquiv H.graph (F.graph.inducedGraph T))
    (eJ : FiniteMultigraph.IncidenceEquiv J.graph (F.graph.inducedGraph T))
    (hdH : ∀ h, (eH.darts h).val = t.halfedgeEmbedding h)
    (hdJ : ∀ h, (eJ.darts h).val = u.halfedgeEmbedding h)
    (ht : t.IsLeafPruning) (hu : u.IsLeafPruning) : FlagIso H.map J.map where
  equiv := t.sameCarrierEquiv u eH eJ hdH hdJ
  map0 := t.sameCarrierEquiv_along u eH eJ hdH hdJ
  map1 := t.sameCarrierEquiv_corner u eH eJ hdH hdJ
    ht.firstReturnCompatible hu.firstReturnCompatible
  map2 := t.sameCarrierEquiv_strip u eH eJ hdH hdJ

end RibbonPruningTransport
end
end GinibreProducts.Ribbon
