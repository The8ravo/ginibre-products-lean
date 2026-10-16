import GinibreProducts.Ribbon.SuppressionSideIntervals

/-!
# Actual side transport equals canonical chain ownership

The original side quotient map and the first-arrival interval owner come
from the same local splices. Their equality connects the literal quotient
transport used in corner assignment to the ordered original chain fibres.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.RibbonSuppressionTransport
noncomputable section

variable {F H J : FiniteOrientedRibbon}

theorem sideOwner_trans (t : RibbonSuppressionTransport F H)
    (u : RibbonSuppressionTransport H J) (hfirst : t.FirstReturnCompatible)
    (ht : t.EveryStartArrives) (hu : u.EveryStartArrives)
    (hcomp : (t.trans u).EveryStartArrives) (f : F.orientation.StartFlag) :
    (t.trans u).sideOwner hcomp f = u.sideOwner hu (t.sideOwner ht f) := by
  apply ((t.trans u).sideOwner_eq_iff hcomp f _).mpr
  have ha := (t.sideOwner_eq_iff ht f (t.sideOwner ht f)).mp rfl
  have hb := (u.sideOwner_eq_iff hu (t.sideOwner ht f)
    (u.sideOwner hu (t.sideOwner ht f))).mp rfl
  have h := FirstReturn.Arrival.nested t.startFlagEmbedding hfirst ha hb
  have hset : t.startFlagEmbedding '' Set.range u.startFlagEmbedding =
      Set.range (t.trans u).startFlagEmbedding := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨u.startFlagEmbedding z, ⟨z, rfl⟩, rfl⟩
  rw [hset] at h
  exact h

private theorem sides_eq_sideOwner_suppress (F : FiniteOrientedRibbon)
    (D : F.map.LocalSuppressionData)
    (ht : (F.suppressionTransport D).EveryStartArrives)
    (f : F.orientation.StartFlag) :
    (F.suppressionTransport D).sides (Quotient.mk F.map.sideSetoid f.val) =
      Quotient.mk (F.suppress D).map.sideSetoid
        (((F.suppressionTransport D).sideOwner ht f).val) := by
  let t := F.suppressionTransport D
  by_cases hf : D.center f.val
  · have hprev : ¬ D.center (F.orientation.boundaryStep.symm f).val :=
      D.external (F.map.r1 f.val) ((D.stable1 f.val).mpr hf)
    let g : (F.suppress D).orientation.StartFlag :=
      ⟨⟨(F.orientation.boundaryStep.symm f).val, hprev⟩,
        (F.orientation.boundaryStep.symm f).property⟩
    have hg : t.startFlagEmbedding g = F.orientation.boundaryStep.symm f := rfl
    have hc : D.center (F.map.r0 g.val.val) := by
      change D.center (F.map.r0 (F.map.r0 (F.map.r1 f.val)))
      rw [F.map.involutive0]
      exact (D.stable1 f.val).mpr hf
    have hs := D.boundaryStep_embedding_of_center F.orientation g hc
    change t.startFlagEmbedding ((F.suppress D).orientation.boundaryStep g) =
      F.orientation.boundaryStep (F.orientation.boundaryStep (t.startFlagEmbedding g)) at hs
    rw [hg, F.orientation.boundaryStep.apply_symm_apply] at hs
    have howner : t.sideOwner ht f = g := by
      apply (t.sideOwner_eq_iff ht f g).mpr
      rw [hs]
      exact .here _ ⟨(F.suppress D).orientation.boundaryStep g, hs⟩
    have hr : D.map.r0 g.val = D.retract f.val := by
      apply Subtype.ext
      change D.raw0 g.val.val = (D.retract f.val).val
      rw [D.raw0_of_center _ hc, D.retract_val_of_center _ hf]
      change F.map.r0 (F.map.r1 (F.map.r0 (F.map.r0 (F.map.r1 f.val)))) =
        F.map.r0 f.val
      rw [F.map.involutive0, F.map.involutive1]
    change Quotient.mk D.map.sideSetoid (D.retract f.val) =
      Quotient.mk D.map.sideSetoid (t.sideOwner ht f).val
    rw [howner]
    calc
      Quotient.mk D.map.sideSetoid (D.retract f.val) =
          Quotient.mk D.map.sideSetoid (D.map.r0 g.val) :=
        congrArg (Quotient.mk D.map.sideSetoid) hr.symm
      _ = Quotient.mk D.map.sideSetoid g.val :=
        Quotient.sound (Or.inr (D.map.involutive0 g.val))
  · let g : (F.suppress D).orientation.StartFlag := ⟨⟨f.val, hf⟩, f.property⟩
    have hg : t.startFlagEmbedding g = f := rfl
    have howner := t.sideOwner_embedded (firstReturnCompatible_suppress F D) ht g
    rw [hg] at howner
    calc
      t.sides (Quotient.mk F.map.sideSetoid f.val) =
          Quotient.mk (F.suppress D).map.sideSetoid g.val := t.side_inclusion g.val
      _ = Quotient.mk (F.suppress D).map.sideSetoid (t.sideOwner ht f).val :=
        congrArg (fun x : (F.suppress D).orientation.StartFlag =>
          Quotient.mk (F.suppress D).map.sideSetoid x.val) howner.symm

/-- The same history supplies both quotient side transport and the exact
ordered first-arrival fibres; these assignments agree on every old side. -/
theorem IsSuppression.sides_eq_sideOwner {t : RibbonSuppressionTransport F H}
    (history : t.IsSuppression) (ht : t.EveryStartArrives)
    (f : F.orientation.StartFlag) :
    t.sides (Quotient.mk F.map.sideSetoid f.val) =
      Quotient.mk H.map.sideSetoid (t.sideOwner ht f).val := by
  induction history with
  | refl F =>
    have howner := (RibbonSuppressionTransport.refl F).sideOwner_embedded
      (firstReturnCompatible_refl F) ht f
    exact congrArg (fun x : F.orientation.StartFlag =>
      Quotient.mk F.map.sideSetoid x.val) howner.symm
  | suppress F D tail htail ih =>
    let ha := everyStartArrives_suppress F D
    let hb := htail.everyStartArrives
    change tail.sides ((F.suppressionTransport D).sides
      (Quotient.mk F.map.sideSetoid f.val)) = _
    rw [sides_eq_sideOwner_suppress F D ha f, ih hb]
    have howner := sideOwner_trans (F.suppressionTransport D) tail
      (firstReturnCompatible_suppress F D) ha hb ht f
    exact congrArg (fun x => Quotient.mk _ x.val) howner.symm

end
end GinibreProducts.Ribbon.RibbonSuppressionTransport
