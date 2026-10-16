import GinibreProducts.Ribbon.BoundaryExpansionPruning
import GinibreProducts.Ribbon.BoundaryExpansionIntervals
import GinibreProducts.Ribbon.PruningCornerNoncrossing
import GinibreProducts.Ribbon.SignedRawColoring
import GinibreProducts.Ribbon.LeafCoreHistory
import GinibreProducts.Ribbon.LeafHistoryConnectivity
import GinibreProducts.Ribbon.PruningBoundaryCoordinates

/-!
# Original interior blocks in an actual boundary-pruning fibre

The supplied history retains precisely the original last slots and ends at
the labelled core.  Original strip pairing and corner arrival force every
interior mate into the same literal block.  Individual core transpose signs
are retained separately: a flag isomorphism determines their paired XOR,
but does not determine the two individual signs.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SignedPairing
noncomputable section
attribute [local instance] Classical.propDecidable

open FirstReturn

variable {α : Type} [Fintype α]

structure BoundaryPruningDatum (P : SignedPairing α) (next : Equiv.Perm α)
    (ℓ : α → ℕ) (R : SignedPairing (BoundarySlots ℓ)) where
  terminal : FiniteOrientedRibbon
  transport : RibbonPruningTransport (boundaryRibbon ℓ R next) terminal
  history : transport.IsLeafPruning
  iso : FlagIso terminal.map (P.flagMap next)
  endpoint : ∀ f, (iso.equiv f).2 = terminal.orientation.endpoint f
  inclusion : ∀ f, transport.inclusion f =
    (⟨(iso.equiv f).1, Fin.last (ℓ (iso.equiv f).1)⟩, (iso.equiv f).2)
  transpose_last : ∀ a, R.transpose (boundaryLastEmbedding ℓ a) = P.transpose a

namespace BoundaryPruningDatum

variable {P : SignedPairing α} {next : Equiv.Perm α} {ℓ : α → ℕ}
    {R : SignedPairing (BoundarySlots ℓ)} (D : BoundaryPruningDatum P next ℓ R)

include D

def startIso : D.terminal.orientation.StartFlag ≃ α := by
  let e : D.terminal.orientation.StartFlag ≃ (P.faceOrientation next).StartFlag :=
    Equiv.subtypeEquiv D.iso.equiv (fun f => by
      change D.terminal.orientation.endpoint f = false ↔ (D.iso.equiv f).2 = false
      rw [D.endpoint])
  exact e.trans (P.startFlagEquiv next).symm

@[simp] theorem startIso_apply (f : D.terminal.orientation.StartFlag) :
    D.startIso f = (D.iso.equiv f.val).1 := rfl

theorem startIso_symm_flag (a : α) :
    D.iso.equiv (D.startIso.symm a).val = (a, false) := by
  apply Prod.ext
  · exact D.startIso.apply_symm_apply a
  · rw [D.endpoint]
    exact (D.startIso.symm a).property

theorem start_inclusion (a : α) :
    D.transport.startFlagEmbedding (D.startIso.symm a) =
      R.startFlagEquiv (boundaryExpandNext ℓ next) (boundaryLastEmbedding ℓ a) := by
  apply Subtype.ext
  rw [RibbonPruningTransport.startFlagEmbedding_val, D.inclusion, D.startIso_symm_flag]
  rfl

theorem start_range_iff (x : BoundarySlots ℓ) :
    R.startFlagEquiv (boundaryExpandNext ℓ next) x ∈
        Set.range D.transport.startFlagEmbedding ↔
      x ∈ boundaryRetainedSet ℓ := by
  rw [boundaryRetainedSet_mem_iff]
  change (∃ f, D.transport.startFlagEmbedding f =
    R.startFlagEquiv (boundaryExpandNext ℓ next) x) ↔ _
  rw [D.transport.mem_range_startFlagEmbedding_iff]
  exact boundaryPruning_inclusion_range_iff P next ℓ R D.transport D.iso D.inclusion (x, false)

theorem range_start :
    Set.range D.transport.startFlagEmbedding =
      (R.startFlagEquiv (boundaryExpandNext ℓ next)) '' boundaryRetainedSet ℓ := by
  ext f
  obtain ⟨x, rfl⟩ := (R.startFlagEquiv (boundaryExpandNext ℓ next)).surjective f
  constructor
  · intro hf
    exact ⟨x, (D.start_range_iff x).mp hf, rfl⟩
  · rintro ⟨y, hy, hxy⟩
    have h : y = x := (R.startFlagEquiv (boundaryExpandNext ℓ next)).injective hxy
    subst y
    exact (D.start_range_iff x).mpr hy

/-- Literal corner contraction remembers the original block label. -/
theorem corner_slot (x : BoundarySlots ℓ) :
    D.transport.corners
        (Quotient.mk (boundaryRibbon ℓ R next).map.cornerSetoid (x, false)) =
      Quotient.mk D.terminal.map.cornerSetoid (D.startIso.symm x.1).val := by
  let e := (R.startFlagEquiv (boundaryExpandNext ℓ next)).toEmbedding
  have hstep (y : BoundarySlots ℓ) :
      NextHit (boundaryRibbon ℓ R next).orientation.boundaryStep (Set.range e)
        (e y) (e (boundaryExpandNext ℓ next y)) := by
    have hh : (boundaryRibbon ℓ R next).orientation.boundaryStep (e y) ∈ Set.range e :=
      ⟨boundaryExpandNext ℓ next y,
        (R.boundaryStep_startFlag (boundaryExpandNext ℓ next) y).symm⟩
    have h := NextHit.step (e y) hh
    have he : (boundaryRibbon ℓ R next).orientation.boundaryStep (e y) =
        e (boundaryExpandNext ℓ next y) :=
      R.boundaryStep_startFlag (boundaryExpandNext ℓ next) y
    exact he ▸ h
  have ha := (boundaryExpand_arrival ℓ next x.1 x.2).map_induced e hstep
  change Arrival (boundaryRibbon ℓ R next).orientation.boundaryStep
    ((R.startFlagEquiv (boundaryExpandNext ℓ next)) '' boundaryRetainedSet ℓ)
    (R.startFlagEquiv (boundaryExpandNext ℓ next) x)
    (R.startFlagEquiv (boundaryExpandNext ℓ next) (boundaryLastEmbedding ℓ x.1)) at ha
  have ha' : Arrival (boundaryRibbon ℓ R next).orientation.boundaryStep
      (Set.range D.transport.startFlagEmbedding)
      (R.startFlagEquiv (boundaryExpandNext ℓ next) x)
      (R.startFlagEquiv (boundaryExpandNext ℓ next) (boundaryLastEmbedding ℓ x.1)) :=
    Eq.mpr (congrArg (fun A : Set (boundaryRibbon ℓ R next).orientation.StartFlag =>
      Arrival (boundaryRibbon ℓ R next).orientation.boundaryStep A
        (R.startFlagEquiv (boundaryExpandNext ℓ next) x)
        (R.startFlagEquiv (boundaryExpandNext ℓ next) (boundaryLastEmbedding ℓ x.1)))
      D.range_start) ha
  have ha'' : Arrival (boundaryRibbon ℓ R next).orientation.boundaryStep
      (Set.range D.transport.startFlagEmbedding)
      (R.startFlagEquiv (boundaryExpandNext ℓ next) x)
      (D.transport.startFlagEmbedding (D.startIso.symm x.1)) :=
    Eq.mpr (congrArg (fun y : (boundaryRibbon ℓ R next).orientation.StartFlag =>
      Arrival (boundaryRibbon ℓ R next).orientation.boundaryStep
        (Set.range D.transport.startFlagEmbedding)
        (R.startFlagEquiv (boundaryExpandNext ℓ next) x) y)
      (D.start_inclusion x.1)) ha'
  exact (D.transport.corners_eq_of_arrival D.history.contractsDeletedSides ha'').trans
    (D.transport.corner_inclusion (D.startIso.symm x.1).val)

theorem sideOwner_slot (x : BoundarySlots ℓ) :
    D.transport.sideOwner
        (Quotient.mk (boundaryRibbon ℓ R next).map.sideSetoid (x, false)) =
      D.terminal.orientation.sideStartEquiv.symm (D.startIso.symm x.1) := by
  change D.terminal.orientation.cornerFollowingSideEquiv
    (D.transport.corners
      (Quotient.mk (boundaryRibbon ℓ R next).map.cornerSetoid (x, false))) = _
  rw [D.corner_slot, D.terminal.orientation.cornerFollowingSideEquiv_start]
  rfl

/-- Actual retained strip inclusion fixes its two retained side slots. -/
theorem partner_last (a : α) :
    R.partner (boundaryLastEmbedding ℓ a) = boundaryLastEmbedding ℓ (P.partner a) := by
  let f := D.iso.equiv.symm (a, false)
  have hf : D.iso.equiv f = (a, false) := D.iso.equiv.apply_symm_apply _
  have hi : D.transport.inclusion f = (boundaryLastEmbedding ℓ a, false) := by
    rw [D.inclusion, hf]
    rfl
  calc
    _ = ((boundaryRibbon ℓ R next).map.r2 (D.transport.inclusion f)).1 := by rw [hi]; rfl
    _ = (D.transport.inclusion (D.terminal.map.r2 f)).1 :=
      congrArg Prod.fst (D.transport.strip f).symm
    _ = _ := by rw [D.inclusion, D.iso.map2, hf]; rfl

theorem interior_not_inclusion (a : α) (i : Fin (ℓ a)) :
    ¬ ∃ f, D.transport.inclusion f = (⟨a, i.castSucc⟩, false) := by
  intro h
  have hh := (boundaryPruning_inclusion_range_iff P next ℓ R
    D.transport D.iso D.inclusion (⟨a, i.castSucc⟩, false)).mp h
  change i.val = ℓ a at hh
  have := i.isLt
  omega

theorem interior_partner_not_retained (a : α) (i : Fin (ℓ a)) :
    R.partner (⟨a, i.castSucc⟩ : BoundarySlots ℓ) ∉ boundaryRetainedSet ℓ := by
  rintro ⟨b, hb⟩
  have hh := congrArg R.partner hb
  rw [D.partner_last, R.involutive] at hh
  exact (boundaryInterior_not_mem ℓ a i)
    ⟨P.partner b, hh⟩

/-- A deleted strip cannot join two different original corner blocks. -/
theorem interior_partner_face (a : α) (i : Fin (ℓ a)) :
    (R.partner (⟨a, i.castSucc⟩ : BoundarySlots ℓ)).1 = a := by
  let x : BoundarySlots ℓ := ⟨a, i.castSucc⟩
  let s : (boundaryRibbon ℓ R next).map.Side :=
    Quotient.mk (boundaryRibbon ℓ R next).map.sideSetoid (x, false)
  have hs : D.transport.DeletedSide s :=
    (D.transport.deletedSide_mk_iff (x, false)).mpr (D.interior_not_inclusion a i)
  have hh := D.transport.sideOwner_partner_of_deleted
    D.history.contractsDeletedEdges D.history.contractsDeletedSides s hs
  have hpair : (boundaryRibbon ℓ R next).map.stripSidePartner s =
      Quotient.mk (boundaryRibbon ℓ R next).map.sideSetoid (R.partner x, false) := by
    apply (R.sideEquiv (boundaryExpandNext ℓ next)).injective
    rfl
  rw [hpair, D.sideOwner_slot, D.sideOwner_slot] at hh
  exact D.startIso.symm.injective
    (D.terminal.orientation.sideStartEquiv.symm.injective hh)

theorem interior (a : α) (i : Fin (ℓ a)) :
    ∃ j : Fin (ℓ a), R.partner ⟨a, i.castSucc⟩ = ⟨a, j.castSucc⟩ := by
  have hface := D.interior_partner_face a i
  have hnot := D.interior_partner_not_retained a i
  rw [boundaryRetainedSet_mem_iff] at hnot
  have hb := (R.partner (⟨a, i.castSucc⟩ : BoundarySlots ℓ)).2.isLt
  have hlen := congrArg ℓ hface
  have hb' : (R.partner (⟨a, i.castSucc⟩ : BoundarySlots ℓ)).2.val ≤ ℓ a := by
    calc
      _ ≤ ℓ (R.partner (⟨a, i.castSucc⟩ : BoundarySlots ℓ)).1 := Nat.le_of_lt_succ hb
      _ = ℓ a := hlen
  have hnot' : (R.partner (⟨a, i.castSucc⟩ : BoundarySlots ℓ)).2.val ≠ ℓ a :=
    fun h => hnot (h.trans hlen.symm)
  let j : Fin (ℓ a) :=
    ⟨(R.partner (⟨a, i.castSucc⟩ : BoundarySlots ℓ)).2.val, lt_of_le_of_ne hb' hnot'⟩
  refine ⟨j, ?_⟩
  apply boundarySlot_ext_of_face_val
  · exact hface
  · rfl

/-- Opposite signs are forced by the actual deleted-strip orientation. -/
theorem interior_opposite (a : α) (i : Fin (ℓ a)) :
    R.transpose ⟨a, i.castSucc⟩ ≠ R.transpose (R.partner ⟨a, i.castSucc⟩) := by
  have hh := D.history.deletedStripOrientation (⟨a, i.castSucc⟩, false)
    (D.interior_not_inclusion a i)
  change Bool.xor (Bool.xor false (R.transpose ⟨a, i.castSucc⟩))
    (R.transpose (R.partner ⟨a, i.castSucc⟩)) = !false at hh
  intro h
  rw [h] at hh
  cases hb : R.transpose (R.partner ⟨a, i.castSucc⟩) <;> simp [hb] at hh

theorem startIso_step (f : D.terminal.orientation.StartFlag) :
    D.startIso (D.terminal.orientation.boundaryStep f) = next (D.startIso f) := by
  have hf : D.iso.equiv f.val = (D.startIso f, false) := by
    apply Prod.ext
    · rfl
    · exact (D.endpoint f.val).trans f.property
  change (D.iso.equiv (D.terminal.map.r1 (D.terminal.map.r0 f.val))).1 = _
  rw [D.iso.map1, D.iso.map0, hf]
  rfl

theorem terminal_previous (a : α) :
    D.terminal.orientation.boundaryStep.symm (D.startIso.symm a) =
      D.startIso.symm (next.symm a) := by
  apply D.startIso.injective
  apply next.injective
  rw [← D.startIso_step, D.terminal.orientation.boundaryStep.apply_symm_apply,
    D.startIso.apply_symm_apply, D.startIso.apply_symm_apply, next.apply_symm_apply]

theorem previous_retained_start (a : α) :
    (previousRetained (boundaryRibbon ℓ R next).orientation.boundaryStep
        (Set.range D.transport.startFlagEmbedding)
        (D.transport.retainedStart (D.startIso.symm a))).val =
      R.startFlagEquiv (boundaryExpandNext ℓ next)
        (boundaryLastEmbedding ℓ (next.symm a)) := by
  have hh := D.transport.previousRetained_retainedStart D.history.firstReturnCompatible
    (D.terminal.orientation.boundaryStep.symm (D.startIso.symm a))
  rw [D.terminal.orientation.boundaryStep.apply_symm_apply] at hh
  have hval := congrArg Subtype.val hh
  change _ = D.transport.startFlagEmbedding
    (D.terminal.orientation.boundaryStep.symm (D.startIso.symm a)) at hval
  exact hval.trans (by rw [D.terminal_previous, D.start_inclusion])

omit D in
theorem old_start_iterate (x : BoundarySlots ℓ) (n : ℕ) :
    (((boundaryRibbon ℓ R next).orientation.boundaryStep)^[n])
        (R.startFlagEquiv (boundaryExpandNext ℓ next) x) =
      R.startFlagEquiv (boundaryExpandNext ℓ next)
        (((boundaryExpandNext ℓ next)^[n]) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact R.boundaryStep_startFlag (boundaryExpandNext ℓ next)
      (((boundaryExpandNext ℓ next)^[n]) x)

theorem gap_length (a : α) :
    D.transport.cornerGapLength (D.startIso.symm a) = ℓ a + 1 := by
  let F := boundaryRibbon ℓ R next
  let A := Set.range D.transport.startFlagEmbedding
  let b := previousRetained F.orientation.boundaryStep A
    (D.transport.retainedStart (D.startIso.symm a))
  have hfirst : IsFirst F.orientation.boundaryStep A
      (R.startFlagEquiv (boundaryExpandNext ℓ next)
        (boundaryLastEmbedding ℓ (next.symm a))) (ℓ a + 1) := by
    have hraw := boundaryExpand_firstReturn_previous ℓ next a
    refine ⟨hraw.pos, ?_, ?_⟩
    · rw [old_start_iterate (ℓ := ℓ) (R := R) (next := next)]
      exact (D.start_range_iff _).mpr hraw.hit
    · intro k hk hkn hmem
      rw [old_start_iterate (ℓ := ℓ) (R := R) (next := next)] at hmem
      exact hraw.avoid k hk hkn ((D.start_range_iff _).mp hmem)
  have hb : b.val = R.startFlagEquiv (boundaryExpandNext ℓ next)
      (boundaryLastEmbedding ℓ (next.symm a)) := D.previous_retained_start a
  have hs := returnTime_spec F.orientation.boundaryStep A b
  rw [← hb] at hfirst
  exact hs.unique hfirst

def blockSide (a : α) : D.terminal.map.Side :=
  D.terminal.orientation.sideStartEquiv.symm (D.startIso.symm a)

theorem block_deleted_length (a : α) :
    D.transport.cornerGapLength (D.terminal.orientation.sideStartEquiv (D.blockSide a)) - 1 =
      ℓ a := by
  rw [blockSide, D.terminal.orientation.sideStartEquiv.apply_symm_apply, D.gap_length]
  omega

def blockIntervalIndex (a : α) :
    Fin (ℓ a) ≃
      Fin (D.transport.cornerGapLength (D.terminal.orientation.sideStartEquiv (D.blockSide a)) - 1) :=
  finCongr (D.block_deleted_length a).symm

theorem blockInterval_start (a : α) (i : Fin (ℓ a)) :
    D.transport.intervalStart D.history.contractsDeletedSides (D.blockSide a)
        (D.blockIntervalIndex a i) =
      R.startFlagEquiv (boundaryExpandNext ℓ next) ⟨a, i.castSucc⟩ := by
  change (boundaryRibbon ℓ R next).orientation.sideStartEquiv
    (D.transport.deletedSideIntervalEquiv D.history.contractsDeletedSides
      (D.blockSide a) (D.blockIntervalIndex a i)).val = _
  rw [D.transport.deletedSideIntervalEquiv_start]
  change (((boundaryRibbon ℓ R next).orientation.boundaryStep)^[i.val + 1])
    (previousRetained (boundaryRibbon ℓ R next).orientation.boundaryStep
      (Set.range D.transport.startFlagEmbedding)
      (D.transport.retainedStart
        (D.terminal.orientation.sideStartEquiv (D.blockSide a)))).val = _
  dsimp only [blockSide]
  rw [D.terminal.orientation.sideStartEquiv.apply_symm_apply,
    D.previous_retained_start, old_start_iterate (ℓ := ℓ) (R := R) (next := next)]
  change R.startFlagEquiv (boundaryExpandNext ℓ next)
    (((boundaryExpandNext ℓ next)^[i.val + 1])
      (boundaryLastEmbedding ℓ (next.symm a))) = _
  exact congrArg (R.startFlagEquiv (boundaryExpandNext ℓ next))
    (boundaryExpand_iterate_from_previous ℓ next a i.castSucc)

theorem blockInterval_side (a : α) (i : Fin (ℓ a)) :
    (D.transport.deletedSideIntervalEquiv D.history.contractsDeletedSides
      (D.blockSide a) (D.blockIntervalIndex a i)).val =
      Quotient.mk (boundaryRibbon ℓ R next).map.sideSetoid (⟨a, i.castSucc⟩, false) := by
  apply (boundaryRibbon ℓ R next).orientation.sideStartEquiv.injective
  exact D.blockInterval_start a i

/-- The original block pairing in its original finite ordinal coordinates. -/
def blockPairing (a : α) : SignedPairing (Fin (ℓ a)) :=
  (D.transport.intervalPairing D.history.contractsDeletedEdges D.history.contractsDeletedSides
    (R.rawColoring (boundaryExpandNext ℓ next)) (D.blockSide a)).relabel
      (D.blockIntervalIndex a).symm

theorem blockPairing_partner (a : α) (i : Fin (ℓ a)) :
    R.partner (⟨a, i.castSucc⟩ : BoundarySlots ℓ) =
      ⟨a, ((D.blockPairing a).partner i).castSucc⟩ := by
  let e := D.blockIntervalIndex a
  let Q := D.transport.intervalPairing D.history.contractsDeletedEdges
    D.history.contractsDeletedSides (R.rawColoring (boundaryExpandNext ℓ next)) (D.blockSide a)
  let j := e.symm (Q.partner (e i))
  have hh := D.transport.intervalPairing_partner_original D.history.contractsDeletedEdges
    D.history.contractsDeletedSides (R.rawColoring (boundaryExpandNext ℓ next))
    (D.blockSide a) (e i)
  rw [D.blockInterval_side] at hh
  have hj : e j = Q.partner (e i) := e.apply_symm_apply _
  change R.partner (⟨a, i.castSucc⟩ : BoundarySlots ℓ) = ⟨a, j.castSucc⟩
  calc
    _ = R.sideEquiv (boundaryExpandNext ℓ next)
        ((boundaryRibbon ℓ R next).map.stripSidePartner
          (Quotient.mk (boundaryRibbon ℓ R next).map.sideSetoid (⟨a, i.castSucc⟩, false))) := rfl
    _ = R.sideEquiv (boundaryExpandNext ℓ next)
        (D.transport.deletedSideIntervalEquiv D.history.contractsDeletedSides
          (D.blockSide a) (Q.partner (e i))).val :=
      congrArg (R.sideEquiv (boundaryExpandNext ℓ next)) hh.symm
    _ = _ := by rw [← hj, D.blockInterval_side]; rfl

theorem blockPairing_transpose (a : α) (i : Fin (ℓ a)) :
    (D.blockPairing a).transpose i = R.transpose ⟨a, i.castSucc⟩ := by
  change (R.rawColoring (boundaryExpandNext ℓ next)).raw
    (D.transport.intervalStart D.history.contractsDeletedSides
      (D.blockSide a) (D.blockIntervalIndex a i)).val = _
  rw [D.blockInterval_start]
  exact R.rawColoring_start (boundaryExpandNext ℓ next) ⟨a, i.castSucc⟩

theorem blockPairing_opposite (a : α) : (D.blockPairing a).OppositePartners := by
  intro i
  rw [D.blockPairing_transpose, D.blockPairing_transpose]
  have hh := D.interior_opposite a i
  rw [D.blockPairing_partner] at hh
  exact hh

theorem blockPairing_noncrossing
    (hconn : (P.flagMap next).toMultigraph.Connected)
    (hmin : ∀ v, 2 ≤ (P.flagMap next).toMultigraph.degree v) (a : α) :
    (D.blockPairing a).LinearNoncrossing := by
  have hminC : ∀ v, 2 ≤ D.terminal.graph.degree v := by
    intro v
    change 2 ≤ D.terminal.map.toMultigraph.degree v
    rw [D.iso.incidenceEquiv.degree_eq]
    exact hmin _
  obtain ⟨e, hv, hd⟩ := D.history.exists_twoCore_incidenceEquiv hminC
  have hNatural : D.transport.IncidenceNaturality (boundaryRibbon ℓ R next).graph
      (FiniteMultigraph.IncidenceEquiv.induced_univ (boundaryRibbon ℓ R next).graph) e :=
    ⟨hv, hd⟩
  have hconnC := D.iso.incidenceEquiv.symm.connected_map hconn
  have hconnF := D.history.graph_connected_of_terminal hconnC
  have hcore : (boundaryRibbon ℓ R next).graph.twoCoreVertices.Nonempty := by
    obtain ⟨v⟩ := hconnC.1
    exact ⟨(e.vertices v).val, (e.vertices v).property⟩
  have hn := D.transport.intervalPairing_noncrossing e hNatural D.history hconnF hcore
    (R.rawColoring (boundaryExpandNext ℓ next)) (D.blockSide a)
  intro i j hij
  apply hn (D.blockIntervalIndex a i) (D.blockIntervalIndex a j)
  exact hij

/-- The full literal block invariant is proved from the actual leaf history
and the actual nonempty connected core, rather than supplied to extraction. -/
theorem blockData (hconn : (P.flagMap next).toMultigraph.Connected)
    (hmin : ∀ v, 2 ≤ (P.flagMap next).toMultigraph.degree v) :
    BoundaryBlockData P ℓ R where
  partner_last := D.partner_last
  transpose_last := D.transpose_last
  interior := D.interior
  noncrossing a i j hij := by
    apply D.blockPairing_noncrossing hconn hmin a i j
    rw [D.blockPairing_partner a i, D.blockPairing_partner a j] at hij
    exact hij
  opposite := D.interior_opposite

end BoundaryPruningDatum
end
end GinibreProducts.Ribbon.SignedPairing
