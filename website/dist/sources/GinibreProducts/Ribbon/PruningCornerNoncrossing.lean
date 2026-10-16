import GinibreProducts.Ribbon.PruningCornerInterval
import GinibreProducts.Ribbon.AttachedTreeBoundary
import GinibreProducts.Ribbon.BoundarySubinterval

/-!
# Noncrossing of the actual deleted corner matching

An outside-core component has an actual tree cut and a literal consecutive
boundary interval. All its starts contract to the same core corner. Its
coordinates in that corner's deleted gap are an ordinary consecutive
interval. These component intervals cover every deleted side. Their actual
tree matchings therefore rule out crossing pairs in the entire corner.
Transpose reversal follows directly from the original leaf-pruning history.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

namespace RibbonPruningTransport

variable {F H : FiniteOrientedRibbon} (t : RibbonPruningTransport F H)

private theorem startPairing_opposite_of_deleted
    (hOrientation : t.DeletedStripOrientation) (R : RawEndpointColoring F.map)
    (f : F.orientation.StartFlag) (hf : ¬ ∃ g, t.inclusion g = f.val) :
    (F.orientation.startPairing R).transpose f ≠
      (F.orientation.startPairing R).transpose
        ((F.orientation.startPairing R).partner f) := by
  have hrole : F.orientation.endpoint (F.map.r2 f.val) = true := by
    rw [hOrientation f.val hf, f.property]
    rfl
  rw [FaceOrientation.startPairing_transpose, FaceOrientation.startPairing_transpose,
    FaceOrientation.startPairing_partner_val,
    InvolutionPairColoring.start_of_true F.map.r0 F.orientation.endpoint hrole,
    R.along, R.strip]
  cases R.raw f.val <;> decide

/-- The signs on each actual deleted strip are opposite in its prescribed
old face directions. This is a consequence of actual pruning, independent
of the chosen auxiliary raw row/column roles. -/
theorem fibrePairing_opposite (hEdges : t.ContractsDeletedEdges)
    (hSides : t.ContractsDeletedSides) (hOrientation : t.DeletedStripOrientation)
    (R : RawEndpointColoring F.map) (s : H.map.Side) (a : t.DeletedSidesAt s) :
    (t.fibrePairing hEdges hSides R s).transpose a ≠
      (t.fibrePairing hEdges hSides R s).transpose
        ((t.fibrePairing hEdges hSides R s).partner a) := by
  let f := F.orientation.sideStartEquiv a.val
  have hsign := t.startPairing_opposite_of_deleted hOrientation R f a.property.1
  have hpar : F.orientation.sideStartEquiv (F.map.stripSidePartner a.val) =
      (F.orientation.startPairing R).partner f := by
    apply F.orientation.sideStartEquiv.symm.injective
    rw [F.orientation.sideStartEquiv.symm_apply_apply,
      F.orientation.startPairing_partner_side]
    rw [show F.orientation.sideStartEquiv.symm f = a.val from
      F.orientation.sideStartEquiv.symm_apply_apply a.val]
  change R.raw f.val ≠ R.raw (F.orientation.sideStartEquiv
    (F.map.stripSidePartner a.val)).val
  rw [hpar]
  simpa only [FaceOrientation.startPairing_transpose] using hsign

theorem intervalPairing_opposite (history : t.IsLeafPruning)
    (R : RawEndpointColoring F.map) (s : H.map.Side)
    (i : Fin (t.cornerGapLength (H.orientation.sideStartEquiv s) - 1)) :
    (t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s).transpose i ≠
      (t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s).transpose
        ((t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s).partner i) := by
  let E := t.deletedSideIntervalEquiv history.contractsDeletedSides s
  let Q := t.fibrePairing history.contractsDeletedEdges history.contractsDeletedSides R s
  change Q.transpose (E i) ≠ Q.transpose (E (E.symm (Q.partner (E i))))
  rw [E.apply_symm_apply]
  exact t.fibrePairing_opposite history.contractsDeletedEdges history.contractsDeletedSides
    history.deletedStripOrientation R s (E i)

/-- The true old start of a position in this finite deleted corner word. -/
def intervalStart (hSides : t.ContractsDeletedSides) (s : H.map.Side)
    (i : Fin (t.cornerGapLength (H.orientation.sideStartEquiv s) - 1)) :
    F.orientation.StartFlag :=
  F.orientation.sideStartEquiv (t.deletedSideIntervalEquiv hSides s i).val

theorem intervalStart_corner (hSides : t.ContractsDeletedSides) (s : H.map.Side)
    (i : Fin (t.cornerGapLength (H.orientation.sideStartEquiv s) - 1)) :
    t.corners (Quotient.mk F.map.cornerSetoid (t.intervalStart hSides s i).val) =
      Quotient.mk H.map.cornerSetoid (H.orientation.sideStartEquiv s).val :=
  ((t.deletedStartSideFibreEquiv s).symm
    (t.deletedSideIntervalEquiv hSides s i)).property.2

theorem intervalStart_not_inclusion (hSides : t.ContractsDeletedSides) (s : H.map.Side)
    (i : Fin (t.cornerGapLength (H.orientation.sideStartEquiv s) - 1)) :
    ¬ ∃ g, t.inclusion g = (t.intervalStart hSides s i).val :=
  (t.deletedSideIntervalEquiv hSides s i).property.1

theorem intervalStart_injective (hSides : t.ContractsDeletedSides) (s : H.map.Side) :
    Function.Injective (t.intervalStart hSides s) := by
  intro i j h
  apply (t.deletedSideIntervalEquiv hSides s).injective
  apply Subtype.ext
  exact F.orientation.sideStartEquiv.injective h

/-- Every deleted side meets an actual outside-core component. -/
theorem exists_component_of_not_inclusion
    (e : FiniteMultigraph.IncidenceEquiv H.graph
      (F.graph.inducedGraph F.graph.twoCoreVertices))
    (hNatural : t.IncidenceNaturality F.graph
      (FiniteMultigraph.IncidenceEquiv.induced_univ F.graph) e)
    (f : F.Flag) (hf : ¬ ∃ g, t.inclusion g = f) :
    ∃ x : F.graph.Vertex, x ∉ F.graph.twoCoreVertices ∧
      AttachedTreeFlagMap.AliveS F x f := by
  classical
  by_cases hfirst : AttachedTreeFlagMap.ownVertex F f ∈ F.graph.twoCoreVertices
  · by_cases hother : AttachedTreeFlagMap.ownVertex F (F.map.r0 f) ∈ F.graph.twoCoreVertices
    · exact (hf ((t.inclusion_range_iff e (fun h => hNatural.darts h) f).mpr
        ⟨hfirst, hother⟩)).elim
    · exact ⟨_, hother, Or.inr (F.graph.outsideCoreComponent_mem_self hother)⟩
  · exact ⟨_, hfirst, Or.inl (F.graph.outsideCoreComponent_mem_self hfirst)⟩

end RibbonPruningTransport

namespace AttachedTreeBoundary.Data

variable {F : FiniteOrientedRibbon} (D : AttachedTreeBoundary.Data F)

/-- All actual flags touching this component contract to one corner,
including the flag at its retained attachment endpoint. -/
theorem corners_eq_of_alive {f g : F.Flag}
    (hf : AttachedTreeFlagMap.AliveS F D.vertex f)
    (hg : AttachedTreeFlagMap.AliveS F D.vertex g) :
    D.transport.corners (Quotient.mk F.map.cornerSetoid f) =
      D.transport.corners (Quotient.mk F.map.cornerSetoid g) := by
  have move (k : F.Flag) (hk : AttachedTreeFlagMap.AliveS F D.vertex k) :
      ∃ r : F.Flag, AttachedTreeFlagMap.ownVertex F r ∈ D.component ∧
        D.transport.corners (Quotient.mk F.map.cornerSetoid k) =
          D.transport.corners (Quotient.mk F.map.cornerSetoid r) := by
    rcases hk with hk | hk
    · exact ⟨k, hk, rfl⟩
    · exact ⟨F.map.r0 k, hk, D.history.contractsDeletedSides k
        (AttachedTreeFlagMap.alive_not_inclusion D.natural D.vertex (Or.inr hk))⟩
  obtain ⟨f', hf', heqf⟩ := move f hf
  obtain ⟨g', hg', heqg⟩ := move g hg
  exact heqf.trans ((D.natural.corners_eq_on_outsideCoreComponent
    D.history.contractsDeletedEdges D.history.contractsDeletedSides D.outside hf' hg').trans
      heqg.symm)

/-- Ordinary interval coordinates in a whole corner gap, with the actual
original start at every position. -/
structure CornerInterval (s : D.core.map.Side) where
  position : Fin D.length →
    Fin (D.transport.cornerGapLength (D.core.orientation.sideStartEquiv s) - 1)
  offset : ℕ
  position_val : ∀ i, (position i).val = offset + i.val
  original_start : ∀ i,
    D.transport.intervalStart D.history.contractsDeletedSides s (position i) = D.intervalPoint i

/-- A single occurrence locates the entire actual paired component in the
same corner. Its linear coordinates are derived from original successors. -/
def cornerInterval (s : D.core.map.Side) (f : F.orientation.StartFlag)
    (hf : AttachedTreeFlagMap.AliveS F D.vertex f.val)
    (hcorner : D.transport.corners (Quotient.mk F.map.cornerSetoid f.val) =
      Quotient.mk D.core.map.cornerSetoid (D.core.orientation.sideStartEquiv s).val) :
    D.CornerInterval s := by
  let p := F.orientation.boundaryStep
  let A := Set.range D.transport.startFlagEmbedding
  let a := D.transport.retainedStart (D.core.orientation.sideStartEquiv s)
  let b := FirstReturn.previousRetained p A a
  let n := FirstReturn.returnTime p A b
  have hb : b.val ∈ A := b.property
  have hfirst : FirstReturn.IsFirst p A b.val n := FirstReturn.returnTime_spec p A b
  have hend : (p^[n]) b.val = a.val := FirstReturn.previousRetained_hit p A a
  have harrival (i : Fin D.length) : FirstReturn.Arrival p A (D.intervalPoint i) a.val := by
    apply (D.transport.arrival_iff_corner_eq D.history.contractsDeletedSides
      (D.intervalPoint i) (D.core.orientation.sideStartEquiv s)).mpr
    exact (D.corners_eq_of_alive (D.intervalToCarrier i).property hf).trans hcorner
  have hdeleted (i : Fin D.length) : D.intervalPoint i ∉ A := by
    intro hi
    exact AttachedTreeFlagMap.alive_not_inclusion D.natural D.vertex
      (D.intervalToCarrier i).property
      ((D.transport.mem_range_startFlagEmbedding_iff _).mp hi)
  have next_lt (i : Fin (D.length - 1)) : i.val + 1 < D.length := by
    have hi := Nat.add_lt_add_right i.isLt 1
    rwa [Nat.sub_add_cancel (Nat.succ_le_of_lt D.length_pos)] at hi
  have current_lt (i : Fin (D.length - 1)) : i.val < D.length :=
    Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)
  have hstep (i : Fin (D.length - 1)) :
      D.intervalPoint ⟨i.val + 1, next_lt i⟩ =
        p (D.intervalPoint ⟨i.val, current_lt i⟩) := by
    simp only [p, D.intervalPoint_old_iterate, Function.iterate_succ_apply']
  let index := FirstReturn.BoundaryGap.subintervalIndex p A b.val a.val n hb hfirst hend
    D.intervalPoint harrival hdeleted
  refine
    { position := index
      offset := (index ⟨0, D.length_pos⟩).val
      position_val := ?_
      original_start := ?_ }
  · intro i
    exact FirstReturn.BoundaryGap.subintervalIndex_affine p A b.val a.val n hb hfirst hend
      D.intervalPoint harrival hdeleted hstep D.length_pos i
  · intro i
    change F.orientation.sideStartEquiv
      (D.transport.deletedSideIntervalEquiv D.history.contractsDeletedSides s (index i)).val = _
    rw [D.transport.deletedSideIntervalEquiv_start]
    exact FirstReturn.BoundaryGap.subintervalIndex_iterate p A b.val a.val n hb hfirst hend
      D.intervalPoint harrival hdeleted i

/-- The actual paired position, expressed in the finite cut interval. -/
def finiteMate (R : RawEndpointColoring F.map) (i : Fin D.length) : Fin D.length := by
  letI : NeZero D.length := ⟨ne_of_gt D.length_pos⟩
  exact ⟨((D.pairing R).partner (i.val : ZMod D.length)).val, ZMod.val_lt _⟩

@[simp] theorem finiteMate_val (R : RawEndpointColoring F.map) (i : Fin D.length) :
    (D.finiteMate R i).val = ((D.pairing R).partner (i.val : ZMod D.length)).val := rfl

theorem finiteMate_natCast (R : RawEndpointColoring F.map) (i : Fin D.length) :
    ((D.finiteMate R i).val : ZMod D.length) =
      (D.pairing R).partner (i.val : ZMod D.length) := by
  letI : NeZero D.length := ⟨ne_of_gt D.length_pos⟩
  exact ZMod.natCast_zmod_val _

theorem oldSideAt_natCast_interval (i : Fin D.length) :
    D.oldSideAt (i.val : ZMod D.length) =
      Quotient.mk F.map.sideSetoid (D.intervalPoint i).val := by
  letI : NeZero D.length := ⟨ne_of_gt D.length_pos⟩
  rw [D.oldSideAt_old_iterate, ZMod.val_natCast_of_lt i.isLt,
    D.intervalPoint_old_iterate]

theorem finiteMate_noncrossing (R : RawEndpointColoring F.map) (a c : Fin D.length) :
    ¬ (a < c ∧ c < D.finiteMate R a ∧ D.finiteMate R a < D.finiteMate R c) := by
  letI : NeZero D.length := ⟨ne_of_gt D.length_pos⟩
  intro h
  apply D.pairing_noncrossing R (a.val : ZMod D.length) (c.val : ZMod D.length)
  have ha : (a.val : ZMod D.length).val = a.val := ZMod.val_natCast_of_lt a.isLt
  have hc : (c.val : ZMod D.length).val = c.val := ZMod.val_natCast_of_lt c.isLt
  have hb : ((D.pairing R).partner (a.val : ZMod D.length)).val =
      (D.finiteMate R a).val := rfl
  have hd : ((D.pairing R).partner (c.val : ZMod D.length)).val =
      (D.finiteMate R c).val := rfl
  have hca : (a.val : ZMod D.length).val ≤ (c.val : ZMod D.length).val := by
    rw [ha, hc]
    exact h.1.le
  have hba : (a.val : ZMod D.length).val ≤
      ((D.pairing R).partner (a.val : ZMod D.length)).val := by
    rw [ha, hb]
    exact h.1.le.trans h.2.1.le
  have hda : (a.val : ZMod D.length).val ≤
      ((D.pairing R).partner (c.val : ZMod D.length)).val := by
    rw [ha, hd]
    exact h.1.le.trans (h.2.1.le.trans h.2.2.le)
  unfold GinibreProducts.Series.TreeContour.Crossing
  rw [ZMod.val_sub hca, ZMod.val_sub hba, ZMod.val_sub hda, ha, hc, hb, hd]
  have h₁ : a.val < c.val := h.1
  have h₂ : c.val < (D.finiteMate R a).val := h.2.1
  have h₃ : (D.finiteMate R a).val < (D.finiteMate R c).val := h.2.2
  omega

namespace CornerInterval

variable {D} {s : D.core.map.Side} (I : D.CornerInterval s)

theorem original_side (i : Fin D.length) :
    (D.transport.deletedSideIntervalEquiv D.history.contractsDeletedSides s (I.position i)).val =
      D.oldSideAt (i.val : ZMod D.length) := by
  calc
    (D.transport.deletedSideIntervalEquiv D.history.contractsDeletedSides s (I.position i)).val =
        Quotient.mk F.map.sideSetoid
          (D.transport.intervalStart D.history.contractsDeletedSides s (I.position i)).val :=
      (F.orientation.sideStartEquiv.symm_apply_apply _).symm
    _ = Quotient.mk F.map.sideSetoid (D.intervalPoint i).val :=
      congrArg (fun f : F.orientation.StartFlag => Quotient.mk F.map.sideSetoid f.val)
        (I.original_start i)
    _ = D.oldSideAt (i.val : ZMod D.length) := (D.oldSideAt_natCast_interval i).symm

theorem partner_image (R : RawEndpointColoring F.map) (i : Fin D.length) :
    (D.transport.intervalPairing D.history.contractsDeletedEdges
      D.history.contractsDeletedSides R s).partner (I.position i) =
        I.position (D.finiteMate R i) := by
  apply (D.transport.deletedSideIntervalEquiv D.history.contractsDeletedSides s).injective
  apply Subtype.ext
  calc
    (D.transport.deletedSideIntervalEquiv D.history.contractsDeletedSides s
      ((D.transport.intervalPairing D.history.contractsDeletedEdges
        D.history.contractsDeletedSides R s).partner (I.position i))).val =
        F.map.stripSidePartner (D.transport.deletedSideIntervalEquiv
          D.history.contractsDeletedSides s (I.position i)).val :=
      D.transport.intervalPairing_partner_original D.history.contractsDeletedEdges
        D.history.contractsDeletedSides R s (I.position i)
    _ = F.map.stripSidePartner (D.oldSideAt (i.val : ZMod D.length)) :=
      congrArg F.map.stripSidePartner (I.original_side i)
    _ = D.oldSideAt ((D.pairing R).partner (i.val : ZMod D.length)) :=
      (D.oldSideAt_partner R (i.val : ZMod D.length)).symm
    _ = D.oldSideAt ((D.finiteMate R i).val : ZMod D.length) :=
      congrArg D.oldSideAt (D.finiteMate_natCast R i).symm
    _ = (D.transport.deletedSideIntervalEquiv D.history.contractsDeletedSides s
        (I.position (D.finiteMate R i))).val := (I.original_side (D.finiteMate R i)).symm

/-- The component interval uses its own derived tree matching, with the
same original mates as the entire deleted corner interval. -/
def matchingInterval (R : RawEndpointColoring F.map) :
    LinearMatchingInterval ((D.transport.intervalPairing D.history.contractsDeletedEdges
      D.history.contractsDeletedSides R s).partner) where
  length := D.length
  offset := I.offset
  position := I.position
  mate := D.finiteMate R
  position_val := I.position_val
  partner_image := I.partner_image R
  noncrossing := D.finiteMate_noncrossing R

end CornerInterval

end AttachedTreeBoundary.Data

namespace RibbonPruningTransport

variable {F H : FiniteOrientedRibbon} (t : RibbonPruningTransport F H)

/-- The actual restricted original pairing on a corner gap is noncrossing.
No tree, noncrossing, or periodic-word premise is supplied for that gap.
The zero-length gap is included by the universal finite-index statement. -/
theorem intervalPairing_noncrossing
    (e : FiniteMultigraph.IncidenceEquiv H.graph
      (F.graph.inducedGraph F.graph.twoCoreVertices))
    (hNatural : t.IncidenceNaturality F.graph
      (FiniteMultigraph.IncidenceEquiv.induced_univ F.graph) e)
    (history : t.IsLeafPruning) (hconn : F.graph.Connected)
    (hcore : F.graph.twoCoreVertices.Nonempty)
    (R : RawEndpointColoring F.map) (s : H.map.Side) :
    ∀ a c : Fin (t.cornerGapLength (H.orientation.sideStartEquiv s) - 1),
      ¬ (a < c ∧
        c < (t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s).partner a ∧
        (t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s).partner a <
          (t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s).partner c) := by
  apply LinearMatchingInterval.noncrossing_of_cover
  intro i
  let f := t.intervalStart history.contractsDeletedSides s i
  obtain ⟨x, hx, hf⟩ := t.exists_component_of_not_inclusion e hNatural f.val
    (t.intervalStart_not_inclusion history.contractsDeletedSides s i)
  let D := AttachedTreeBoundary.Data.ofWitness t e hNatural history hconn hcore x hx
  let I := D.cornerInterval s f hf (t.intervalStart_corner history.contractsDeletedSides s i)
  obtain ⟨j, hj⟩ := D.intervalEquiv.surjective ⟨f, hf⟩
  have hstart : D.intervalPoint j = f := congrArg Subtype.val hj
  refine ⟨I.matchingInterval R, j, ?_⟩
  apply t.intervalStart_injective history.contractsDeletedSides s
  exact (I.original_start j).trans hstart

end RibbonPruningTransport
end
end GinibreProducts.Ribbon
