import GinibreProducts.Ribbon.RibbonPruning

/-!
# The literal flag carrier of an induced ribbon core

The incidence naturality in the pruning theorem determines which original
flags survive.  A flag survives precisely when both endpoints of its side
belong to the retained vertex set.  In particular, two realizations of the
same induced core have a unique bijection commuting with their original
flag inclusions.  Its compatibility with the boundary order is proved
separately by first-return transport.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
namespace FiniteOrientedRibbon

/-- Both ends of this actual original side are retained. -/
def RetainedFlag (F : FiniteOrientedRibbon) (T : Finset F.graph.Vertex) :
    Set F.Flag :=
  {f | Quotient.mk F.map.vertexSetoid f ∈ T ∧
    Quotient.mk F.map.vertexSetoid (F.map.r0 f) ∈ T}

end FiniteOrientedRibbon

namespace RibbonPruningTransport

variable {F H J : FiniteOrientedRibbon}

/-- Surjectivity of the actual induced-dart equivalence recovers every
retained flag, including its distinct partner across the strip. -/
theorem inclusion_range_iff (t : RibbonPruningTransport F H)
    {T : Finset F.graph.Vertex}
    (e : FiniteMultigraph.IncidenceEquiv H.graph (F.graph.inducedGraph T))
    (hd : ∀ h, (e.darts h).val = t.halfedgeEmbedding h) (f : F.Flag) :
    (∃ g, t.inclusion g = f) ↔ f ∈ F.RetainedFlag T := by
  constructor
  · rintro ⟨g, rfl⟩
    have hp := (e.darts (Quotient.mk H.map.halfedgeSetoid g)).property
    rw [hd] at hp
    exact hp
  · intro hf
    let d : (F.graph.inducedGraph T).Dart :=
      ⟨Quotient.mk F.map.halfedgeSetoid f, hf⟩
    obtain ⟨h, hh⟩ := e.darts.surjective d
    obtain ⟨g, rfl⟩ := Quotient.exists_rep h
    have hq : (Quotient.mk F.map.halfedgeSetoid (t.inclusion g) : F.map.Halfedge) =
        Quotient.mk F.map.halfedgeSetoid f :=
      (hd (Quotient.mk H.map.halfedgeSetoid g)).symm.trans
        (congrArg Subtype.val hh)
    have hr := Quotient.exact hq
    change t.inclusion g = f ∨ F.map.r2 (t.inclusion g) = f at hr
    rcases hr with hr | hr
    · exact ⟨g, hr⟩
    · exact ⟨H.map.r2 g, (t.strip g).trans hr⟩

/-- The surviving carrier is a concrete subtype of original flags. -/
noncomputable def retainedFlagEquiv (t : RibbonPruningTransport F H)
    {T : Finset F.graph.Vertex}
    (e : FiniteMultigraph.IncidenceEquiv H.graph (F.graph.inducedGraph T))
    (hd : ∀ h, (e.darts h).val = t.halfedgeEmbedding h) :
    H.Flag ≃ F.RetainedFlag T :=
  Equiv.ofBijective
    (fun g => ⟨t.inclusion g, (t.inclusion_range_iff e hd _).mp ⟨g, rfl⟩⟩)
    ⟨fun _ _ h => t.inclusion.injective (congrArg Subtype.val h), by
      intro f
      obtain ⟨g, hg⟩ := (t.inclusion_range_iff e hd f.val).mpr f.property
      exact ⟨g, Subtype.ext hg⟩⟩

@[simp] theorem retainedFlagEquiv_val (t : RibbonPruningTransport F H)
    {T : Finset F.graph.Vertex}
    (e : FiniteMultigraph.IncidenceEquiv H.graph (F.graph.inducedGraph T))
    (hd : ∀ h, (e.darts h).val = t.halfedgeEmbedding h) (g : H.Flag) :
    (t.retainedFlagEquiv e hd g).val = t.inclusion g := rfl

/-- Two actual realizations of the same retained incidence graph are
identified by their original flag occurrences. -/
noncomputable def sameCarrierEquiv (t : RibbonPruningTransport F H)
    (u : RibbonPruningTransport F J) {T : Finset F.graph.Vertex}
    (eH : FiniteMultigraph.IncidenceEquiv H.graph (F.graph.inducedGraph T))
    (eJ : FiniteMultigraph.IncidenceEquiv J.graph (F.graph.inducedGraph T))
    (hdH : ∀ h, (eH.darts h).val = t.halfedgeEmbedding h)
    (hdJ : ∀ h, (eJ.darts h).val = u.halfedgeEmbedding h) : H.Flag ≃ J.Flag :=
  (t.retainedFlagEquiv eH hdH).trans (u.retainedFlagEquiv eJ hdJ).symm

theorem sameCarrierEquiv_inclusion (t : RibbonPruningTransport F H)
    (u : RibbonPruningTransport F J) {T : Finset F.graph.Vertex}
    (eH : FiniteMultigraph.IncidenceEquiv H.graph (F.graph.inducedGraph T))
    (eJ : FiniteMultigraph.IncidenceEquiv J.graph (F.graph.inducedGraph T))
    (hdH : ∀ h, (eH.darts h).val = t.halfedgeEmbedding h)
    (hdJ : ∀ h, (eJ.darts h).val = u.halfedgeEmbedding h) (f : H.Flag) :
    u.inclusion (t.sameCarrierEquiv u eH eJ hdH hdJ f) = t.inclusion f := by
  have h := congrArg Subtype.val
    ((u.retainedFlagEquiv eJ hdJ).apply_symm_apply
      (t.retainedFlagEquiv eH hdH f))
  exact h

theorem sameCarrierEquiv_unique (t : RibbonPruningTransport F H)
    (u : RibbonPruningTransport F J) {T : Finset F.graph.Vertex}
    (eH : FiniteMultigraph.IncidenceEquiv H.graph (F.graph.inducedGraph T))
    (eJ : FiniteMultigraph.IncidenceEquiv J.graph (F.graph.inducedGraph T))
    (hdH : ∀ h, (eH.darts h).val = t.halfedgeEmbedding h)
    (hdJ : ∀ h, (eJ.darts h).val = u.halfedgeEmbedding h)
    (v : H.Flag → J.Flag) (hv : ∀ f, u.inclusion (v f) = t.inclusion f) :
    v = t.sameCarrierEquiv u eH eJ hdH hdJ := by
  funext f
  exact u.inclusion.injective
    ((hv f).trans (t.sameCarrierEquiv_inclusion u eH eJ hdH hdJ f).symm)

theorem sameCarrierEquiv_along (t : RibbonPruningTransport F H)
    (u : RibbonPruningTransport F J) {T : Finset F.graph.Vertex}
    (eH : FiniteMultigraph.IncidenceEquiv H.graph (F.graph.inducedGraph T))
    (eJ : FiniteMultigraph.IncidenceEquiv J.graph (F.graph.inducedGraph T))
    (hdH : ∀ h, (eH.darts h).val = t.halfedgeEmbedding h)
    (hdJ : ∀ h, (eJ.darts h).val = u.halfedgeEmbedding h) (f : H.Flag) :
    t.sameCarrierEquiv u eH eJ hdH hdJ (H.map.r0 f) =
      J.map.r0 (t.sameCarrierEquiv u eH eJ hdH hdJ f) := by
  apply u.inclusion.injective
  rw [t.sameCarrierEquiv_inclusion, u.along, t.along,
    t.sameCarrierEquiv_inclusion]

theorem sameCarrierEquiv_strip (t : RibbonPruningTransport F H)
    (u : RibbonPruningTransport F J) {T : Finset F.graph.Vertex}
    (eH : FiniteMultigraph.IncidenceEquiv H.graph (F.graph.inducedGraph T))
    (eJ : FiniteMultigraph.IncidenceEquiv J.graph (F.graph.inducedGraph T))
    (hdH : ∀ h, (eH.darts h).val = t.halfedgeEmbedding h)
    (hdJ : ∀ h, (eJ.darts h).val = u.halfedgeEmbedding h) (f : H.Flag) :
    t.sameCarrierEquiv u eH eJ hdH hdJ (H.map.r2 f) =
      J.map.r2 (t.sameCarrierEquiv u eH eJ hdH hdJ f) := by
  apply u.inclusion.injective
  rw [t.sameCarrierEquiv_inclusion, u.strip, t.strip,
    t.sameCarrierEquiv_inclusion]

theorem sameCarrierEquiv_orientation (t : RibbonPruningTransport F H)
    (u : RibbonPruningTransport F J) {T : Finset F.graph.Vertex}
    (eH : FiniteMultigraph.IncidenceEquiv H.graph (F.graph.inducedGraph T))
    (eJ : FiniteMultigraph.IncidenceEquiv J.graph (F.graph.inducedGraph T))
    (hdH : ∀ h, (eH.darts h).val = t.halfedgeEmbedding h)
    (hdJ : ∀ h, (eJ.darts h).val = u.halfedgeEmbedding h) (f : H.Flag) :
    J.orientation.endpoint (t.sameCarrierEquiv u eH eJ hdH hdJ f) =
      H.orientation.endpoint f := by
  rw [u.orientation, t.sameCarrierEquiv_inclusion, t.orientation]

end RibbonPruningTransport
end GinibreProducts.Ribbon
