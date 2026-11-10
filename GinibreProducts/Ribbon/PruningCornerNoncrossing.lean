import GinibreProducts.Ribbon.PruningCornerInterval
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases

/-! Leaf pruning deletes adjacent paired sides, so no two deleted pairs alternate. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

namespace RibbonPruningTransport

variable {F H : FiniteOrientedRibbon} (t : RibbonPruningTransport F H)

private def startMate (F : FiniteOrientedRibbon) (a : F.orientation.StartFlag) :
    F.orientation.StartFlag :=
  F.orientation.normalizedStart (F.map.r2 a.val)

private theorem startMate_interval (hEdges : t.ContractsDeletedEdges)
    (hSides : t.ContractsDeletedSides) (R : RawEndpointColoring F.map) (s : H.map.Side)
    (i : Fin (t.cornerGapLength (H.orientation.sideStartEquiv s) - 1)) :
    startMate F (F.orientation.sideStartEquiv (t.deletedSideIntervalEquiv hSides s i).val) =
      F.orientation.sideStartEquiv (t.deletedSideIntervalEquiv hSides s
        ((t.intervalPairing hEdges hSides R s).partner i)).val := by
  let E := t.deletedSideIntervalEquiv hSides s
  change F.orientation.sideStartEquiv
      (F.map.stripSidePartner (F.orientation.sideStartEquiv.symm (F.orientation.sideStartEquiv (E i).val))) =
    F.orientation.sideStartEquiv (E ((t.intervalPairing hEdges hSides R s).partner i)).val
  rw [Equiv.symm_apply_apply, t.intervalPairing_partner_original hEdges hSides R s i]

theorem intervalPairing_opposite (history : t.IsLeafPruning)
    (R : RawEndpointColoring F.map) (s : H.map.Side)
    (i : Fin (t.cornerGapLength (H.orientation.sideStartEquiv s) - 1)) :
    (t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s).transpose i ≠
      (t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s).transpose
        ((t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s).partner i) := by
  let E := t.deletedSideIntervalEquiv history.contractsDeletedSides s
  let f := F.orientation.sideStartEquiv (E i).val
  change R.raw f.val ≠ R.raw (F.orientation.sideStartEquiv
    (E ((t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s).partner i)).val).val
  rw [← t.startMate_interval history.contractsDeletedEdges history.contractsDeletedSides R s i]
  have hrole := history.deletedStripOrientation f.val (E i).property.1
  rw [f.property] at hrole
  change R.raw f.val ≠ R.raw
    (InvolutionPairColoring.start F.map.r0 F.orientation.endpoint (F.map.r2 f.val))
  rw [InvolutionPairColoring.start_of_true _ _ hrole, R.along, R.strip]
  cases R.raw f.val <;> decide

private theorem startFlagEmbedding_mate (a : H.orientation.StartFlag) :
    t.startFlagEmbedding (startMate H a) = startMate F (t.startFlagEmbedding a) := by
  apply Subtype.ext
  change t.inclusion (InvolutionPairColoring.start H.map.r0 H.orientation.endpoint (H.map.r2 a.val)) =
    InvolutionPairColoring.start F.map.r0 F.orientation.endpoint (F.map.r2 (t.inclusion a.val))
  rw [← t.strip]
  cases h : H.orientation.endpoint (H.map.r2 a.val) with
  | false =>
      have h' := (t.orientation (H.map.r2 a.val)).symm.trans h
      rw [InvolutionPairColoring.start_of_false _ _ h, InvolutionPairColoring.start_of_false _ _ h']
  | true =>
      have h' := (t.orientation (H.map.r2 a.val)).symm.trans h
      rw [InvolutionPairColoring.start_of_true _ _ h, InvolutionPairColoring.start_of_true _ _ h',
        t.along]

/-- On a leaf strip, one side immediately follows its partner. -/
private theorem leafMate_adjacent (F : FiniteOrientedRibbon) (D : F.map.LocalLeafData)
    (a : F.orientation.StartFlag) (ha : D.removed a.val) :
    F.orientation.boundaryStep a = startMate F a ∨
      F.orientation.boundaryStep (startMate F a) = a := by
  have tip {f : F.Flag} (hf : D.tipFlags f) : F.map.r1 f = F.map.r2 f := by
    rcases hf with rfl | rfl
    · exact D.leaf
    · rw [D.r1_tip, D.r2_tip]
  rcases (D.removed_iff_tipFlags a.val).mp ha with ha | ha
  · right
    have hor : F.orientation.endpoint (F.map.r2 a.val) = true := by
      rw [← tip ha, F.orientation.corner, a.property]
      rfl
    apply Subtype.ext
    change F.map.r1 (F.map.r0
      (InvolutionPairColoring.start F.map.r0 F.orientation.endpoint (F.map.r2 a.val))) = a.val
    rw [InvolutionPairColoring.start_of_true _ _ hor, F.map.involutive0,
      ← tip ha, F.map.involutive1]
  · left
    change F.orientation.boundaryStep a = F.orientation.normalizedStart (F.map.r2 a.val)
    rw [← F.orientation.normalizedStart_r0 (F.map.r2 a.val), F.map.commute02, ← tip ha]
    exact (F.orientation.normalizedStart_start (F.orientation.boundaryStep a)).symm

/-- Within four alternating occurrences, no two opposite positions are adjacent. -/
private theorem not_adjacent {α : Type*} [Finite α] (p : Equiv.Perm α) (f : Fin 4 ↪ α)
    (h : ∀ i : Fin 3, FirstReturn.NextHit p (Set.range f) (f i.castSucc) (f i.succ))
    (i : Fin 4) : p (f i) ≠ f (i + 2) := by
  let a (j : Fin 4) : Set.range f := ⟨f j, ⟨j, rfl⟩⟩
  have ha : Function.Injective a := fun _ _ e => f.injective (congrArg Subtype.val e)
  let q := FirstReturn.induced p (Set.range f)
  have hstep (j : Fin 3) : q (a j.castSucc) = a j.succ :=
    Subtype.ext ((FirstReturn.induced_nextHit p (Set.range f) (a j.castSucc)).unique (h j))
  intro he
  have hhit : FirstReturn.NextHit p (Set.range f) (f i) (f (i + 2)) := by
    rw [← he]
    exact .step _ (he.symm ▸ (a (i + 2)).property)
  have hbad : q (a i) = a (i + 2) := Subtype.ext
    ((FirstReturn.induced_nextHit p (Set.range f) (a i)).unique hhit)
  fin_cases i
  · exact (by decide : (1 : Fin 4) ≠ 2) (ha ((hstep 0).symm.trans hbad))
  · exact (by decide : (2 : Fin 4) ≠ 3) (ha ((hstep 1).symm.trans hbad))
  · exact (by decide : (3 : Fin 4) ≠ 0) (ha ((hstep 2).symm.trans hbad))
  · exact (by decide : (0 : Fin 4) ≠ 3) (ha (q.injective ((hstep 0).trans hbad.symm)))

/-- If two pairs alternate, the first leaf step cannot remove either pair. -/
private theorem no_cross_of_pruning (history : t.IsLeafPruning) :
    ∀ f : Fin 4 ↪ F.orientation.StartFlag,
      (∀ i : Fin 3, FirstReturn.NextHit F.orientation.boundaryStep (Set.range f)
        (f i.castSucc) (f i.succ)) →
      (∀ i, startMate F (f i) = f (i + 2)) →
      (∀ i, f i ∉ Set.range t.startFlagEmbedding) → False := by
  classical
  induction history with
  | refl F =>
      intro f _ _ h
      exact h 0 ⟨f 0, rfl⟩
  | leaf F D tail _ ih =>
      intro f hnext hmate hdeleted
      let leaf := F.leafTransport D
      let e := leaf.startFlagEmbedding
      have survives (i : Fin 4) : f i ∈ Set.range e := by
        by_contra h
        have hr : D.removed (f i).val := by
          by_contra hr
          exact h ((D.mem_range_startFlagEmbedding_iff F.orientation (f i)).mpr hr)
        have hn := not_adjacent F.orientation.boundaryStep f hnext
        rcases leafMate_adjacent F D (f i) hr with he | he
        · exact hn i (he.trans (hmate i))
        · have hi : (i + 2) + 2 = i := by
            rw [add_assoc, show (2 + 2 : Fin 4) = 0 by decide, add_zero]
          rw [hmate i] at he
          exact hn (i + 2) (he.trans (congrArg f hi).symm)
      let g : Fin 4 ↪ (F.removeLeaf D).orientation.StartFlag :=
        ⟨fun i => (survives i).choose, fun i j h =>
          f.injective ((survives i).choose_spec.symm.trans
            ((congrArg e h).trans (survives j).choose_spec))⟩
      have hg (i : Fin 4) : e (g i) = f i := (survives i).choose_spec
      have hset : e '' Set.range g = Set.range f := by
        rw [← Set.range_comp, show (e ∘ g : Fin 4 → F.orientation.StartFlag) = f from funext hg]
      apply ih g
      · intro i
        let q := (F.removeLeaf D).orientation.boundaryStep
        let a : Set.range g := ⟨g i.castSucc, ⟨i.castSucc, rfl⟩⟩
        have h := FirstReturn.induced_nextHit q (Set.range g) a
        have hp := h.map_induced e (firstReturnCompatible_leaf F D)
        change FirstReturn.NextHit F.orientation.boundaryStep (e '' Set.range g)
          (e (g i.castSucc)) _ at hp
        rw [hset, hg] at hp
        have he := (hp.unique (hnext i)).trans (hg i.succ).symm
        exact (e.injective he) ▸ h
      · intro i
        apply e.injective
        rw [show e (startMate (F.removeLeaf D) (g i)) = startMate F (e (g i)) from
          startFlagEmbedding_mate leaf _, hg, hg, hmate]
      · rintro i ⟨a, ha⟩
        exact hdeleted i ⟨a, (congrArg e ha).trans (hg i)⟩

/-- Strictly ordered positions in a single boundary gap give first-return arcs
between consecutive chosen occurrences. -/
private theorem ordered_gap_nextHit {α : Type*} (p : Equiv.Perm α)
    {m : ℕ} (base : α) (occ : Fin m ↪ α)
    (hocc : ∀ i : Fin m, occ i = (p^[i.val + 1]) base)
    (idx : Fin 4 → Fin m) (hi : StrictMono idx) (i : Fin 3) :
    FirstReturn.NextHit p (Set.range (occ ∘ idx)) (occ (idx i.castSucc)) (occ (idx i.succ)) := by
  let lo := idx i.castSucc
  let hi' := idx i.succ
  have hlt : lo.val < hi'.val := hi Fin.castSucc_lt_succ
  have hstep (d : ℕ) (hd : lo.val + d < m) :
      (p^[d]) (occ lo) = occ ⟨lo.val + d, hd⟩ := by
    simp only [hocc, ← Function.iterate_add_apply,
      Nat.add_assoc, Nat.add_left_comm]
  have he : (p^[hi'.val - lo.val]) (occ lo) = occ hi' := by
    rw [hstep _ (by have := hi'.isLt; omega)]
    exact congrArg occ (Fin.ext (show lo.val + (hi'.val - lo.val) = hi'.val by omega))
  have hfirst : FirstReturn.IsFirst p (Set.range (occ ∘ idx)) (occ lo) (hi'.val - lo.val) := by
    refine ⟨by omega, ⟨i.succ, he.symm⟩, ?_⟩
    rintro d hd hd' ⟨j, hj⟩
    change occ (idx j) = (p^[d]) (occ lo) at hj
    rw [hstep d (by have := hi'.isLt; omega)] at hj
    have hval : (idx j).val = lo.val + d := congrArg Fin.val (occ.injective hj)
    have hlo : i.castSucc < j := hi.lt_iff_lt.mp (show lo.val < (idx j).val by omega)
    have hhi : j < i.succ := hi.lt_iff_lt.mp (show (idx j).val < hi'.val by omega)
    change i.val < j.val at hlo
    change j.val < i.val + 1 at hhi
    omega
  rw [← he]
  exact hfirst.nextHit

/-- The pairing on the deleted positions of a corner is noncrossing. -/
theorem intervalPairing_noncrossing
    (_e : FiniteMultigraph.IncidenceEquiv H.graph
      (F.graph.inducedGraph F.graph.twoCoreVertices))
    (_hNatural : t.IncidenceNaturality F.graph
      (FiniteMultigraph.IncidenceEquiv.induced_univ F.graph) _e)
    (history : t.IsLeafPruning) (_hconn : F.graph.Connected)
    (_hcore : F.graph.twoCoreVertices.Nonempty)
    (R : RawEndpointColoring F.map) (s : H.map.Side) :
    ∀ a c : Fin (t.cornerGapLength (H.orientation.sideStartEquiv s) - 1),
      ¬ (a < c ∧
        c < (t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s).partner a ∧
        (t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s).partner a <
          (t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s).partner c) := by
  intro a c hc
  let P := t.intervalPairing history.contractsDeletedEdges history.contractsDeletedSides R s
  change a < c ∧ c < P.partner a ∧ P.partner a < P.partner c at hc
  let E := t.deletedSideIntervalEquiv history.contractsDeletedSides s
  let occ : _ ↪ F.orientation.StartFlag :=
    E.toEmbedding.trans ((Function.Embedding.subtype _).trans F.orientation.sideStartEquiv.toEmbedding)
  let idx : Fin 4 → _ := ![a, c, P.partner a, P.partner c]
  have hi : StrictMono idx := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2
  let f : Fin 4 ↪ F.orientation.StartFlag := ⟨occ ∘ idx, occ.injective.comp hi.injective⟩
  have hmate (i : _) : startMate F (occ i) = occ (P.partner i) :=
    t.startMate_interval history.contractsDeletedEdges history.contractsDeletedSides R s i
  apply no_cross_of_pruning t history f
  · exact ordered_gap_nextHit F.orientation.boundaryStep _ occ
      (t.deletedSideIntervalEquiv_start history.contractsDeletedSides s) idx hi
  · intro i
    change startMate F (occ (idx i)) = occ (idx (i + 2))
    rw [hmate]
    fin_cases i
    · rfl
    · rfl
    · exact congrArg occ (P.involutive a)
    · exact congrArg occ (P.involutive c)
  · intro i h
    exact (E (idx i)).property.1 ((t.mem_range_startFlagEmbedding_iff (f i)).mp h)

end RibbonPruningTransport
end
end GinibreProducts.Ribbon
