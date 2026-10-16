import GinibreProducts.Ribbon.SuppressionFirstReturn
import GinibreProducts.Ribbon.BoundaryGap

/-!
# Complete ordered side fibres of an actual suppression

Every original occurrence reaches the retained carrier. A side belongs
to the reduced side immediately before the first retained occurrence
following it. Its fibre is the literal consecutive old boundary interval,
including its retained initial side and excluding the next retained side.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.RibbonSuppressionTransport
noncomputable section

variable {F H J : FiniteOrientedRibbon}

def EveryStartArrives (t : RibbonSuppressionTransport F H) : Prop :=
  ∀ f : F.orientation.StartFlag, ∃ g : H.orientation.StartFlag,
    FirstReturn.Arrival F.orientation.boundaryStep (Set.range t.startFlagEmbedding)
      f (t.startFlagEmbedding g)

theorem everyStartArrives_suppress (F : FiniteOrientedRibbon)
    (D : F.map.LocalSuppressionData) :
    (F.suppressionTransport D).EveryStartArrives := by
  intro f
  by_cases hf : D.center f.val
  · have hnext : ¬ D.center (F.orientation.boundaryStep f).val := by
      intro h
      exact D.external f.val hf ((D.stable1 (F.map.r0 f.val)).mp h)
    let g : (F.suppress D).orientation.StartFlag :=
      ⟨⟨(F.orientation.boundaryStep f).val, hnext⟩,
        (F.orientation.boundaryStep f).property⟩
    have hnot : f ∉ Set.range (F.suppressionTransport D).startFlagEmbedding := by
      rintro ⟨a, ha⟩
      have hval := congrArg Subtype.val ha
      apply a.val.property
      change a.val.val = f.val at hval
      exact hval.symm ▸ hf
    refine ⟨g, .advance f hnot ?_⟩
    exact .here _ ⟨g, rfl⟩
  · let g : (F.suppress D).orientation.StartFlag := ⟨⟨f.val, hf⟩, f.property⟩
    exact ⟨g, .here f ⟨g, rfl⟩⟩

theorem everyStartArrives_trans {t : RibbonSuppressionTransport F H}
    {u : RibbonSuppressionTransport H J} (hfirst : t.FirstReturnCompatible)
    (ht : t.EveryStartArrives) (hu : u.EveryStartArrives) :
    (t.trans u).EveryStartArrives := by
  intro f
  obtain ⟨g, hg⟩ := ht f
  obtain ⟨z, hz⟩ := hu g
  have h := FirstReturn.Arrival.nested t.startFlagEmbedding hfirst hg hz
  have hset : t.startFlagEmbedding '' Set.range u.startFlagEmbedding =
      Set.range (t.trans u).startFlagEmbedding := by
    ext x
    constructor
    · rintro ⟨y, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨u.startFlagEmbedding w, ⟨w, rfl⟩, rfl⟩
  rw [hset] at h
  exact ⟨z, h⟩

theorem IsSuppression.everyStartArrives {t : RibbonSuppressionTransport F H}
    (history : t.IsSuppression) : t.EveryStartArrives := by
  induction history with
  | refl F => exact fun f => ⟨f, .here f ⟨f, rfl⟩⟩
  | suppress F D tail _ ih =>
    exact everyStartArrives_trans (firstReturnCompatible_suppress F D)
      (everyStartArrives_suppress F D) ih

def arrivalStart (t : RibbonSuppressionTransport F H) (ht : t.EveryStartArrives)
    (f : F.orientation.StartFlag) : H.orientation.StartFlag := Classical.choose (ht f)

theorem arrivalStart_spec (t : RibbonSuppressionTransport F H) (ht : t.EveryStartArrives)
    (f : F.orientation.StartFlag) :
    FirstReturn.Arrival F.orientation.boundaryStep (Set.range t.startFlagEmbedding)
      f (t.startFlagEmbedding (t.arrivalStart ht f)) := Classical.choose_spec (ht f)

theorem arrivalStart_eq_of_certificate (t : RibbonSuppressionTransport F H)
    (ht : t.EveryStartArrives) (f : F.orientation.StartFlag) (g : H.orientation.StartFlag)
    (h : FirstReturn.Arrival F.orientation.boundaryStep (Set.range t.startFlagEmbedding)
      f (t.startFlagEmbedding g)) : t.arrivalStart ht f = g :=
  t.startFlagEmbedding.injective ((t.arrivalStart_spec ht f).unique h)

@[simp] theorem arrivalStart_embedded (t : RibbonSuppressionTransport F H)
    (ht : t.EveryStartArrives) (g : H.orientation.StartFlag) :
    t.arrivalStart ht (t.startFlagEmbedding g) = g :=
  t.arrivalStart_eq_of_certificate ht _ g (.here _ ⟨g, rfl⟩)

private theorem nextHit_tailArrival {α : Type*} {p : α → α} {A : Set α} {x y : α}
    (h : FirstReturn.NextHit p A x y) : FirstReturn.Arrival p A (p x) y := by
  cases h with
  | step x hx => exact .here _ hx
  | skip x hx tail => exact tail.arrival_of_not_mem hx

/-- The reduced side preceding the next retained occurrence. -/
def sideOwner (t : RibbonSuppressionTransport F H) (ht : t.EveryStartArrives)
    (f : F.orientation.StartFlag) : H.orientation.StartFlag :=
  H.orientation.boundaryStep.symm (t.arrivalStart ht (F.orientation.boundaryStep f))

theorem sideOwner_eq_iff (t : RibbonSuppressionTransport F H) (ht : t.EveryStartArrives)
    (f : F.orientation.StartFlag) (g : H.orientation.StartFlag) :
    t.sideOwner ht f = g ↔
      FirstReturn.Arrival F.orientation.boundaryStep (Set.range t.startFlagEmbedding)
        (F.orientation.boundaryStep f) (t.startFlagEmbedding (H.orientation.boundaryStep g)) := by
  constructor
  · intro h
    have heq : t.arrivalStart ht (F.orientation.boundaryStep f) =
        H.orientation.boundaryStep g := by
      have hh := congrArg H.orientation.boundaryStep h
      simpa only [sideOwner, Equiv.apply_symm_apply] using hh
    rw [← heq]
    exact t.arrivalStart_spec ht _
  · intro h
    have heq := t.arrivalStart_eq_of_certificate ht _ (H.orientation.boundaryStep g) h
    change H.orientation.boundaryStep.symm
      (t.arrivalStart ht (F.orientation.boundaryStep f)) = g
    rw [heq, H.orientation.boundaryStep.symm_apply_apply]

@[simp] theorem sideOwner_embedded (t : RibbonSuppressionTransport F H)
    (hfirst : t.FirstReturnCompatible) (ht : t.EveryStartArrives)
    (g : H.orientation.StartFlag) : t.sideOwner ht (t.startFlagEmbedding g) = g :=
  (t.sideOwner_eq_iff ht _ g).mpr (nextHit_tailArrival (hfirst g))

def returnWidth (t : RibbonSuppressionTransport F H) (g : H.orientation.StartFlag) : ℕ :=
  FirstReturn.returnTime F.orientation.boundaryStep (Set.range t.startFlagEmbedding)
    ⟨t.startFlagEmbedding g, ⟨g, rfl⟩⟩

theorem returnWidth_first (t : RibbonSuppressionTransport F H) (g : H.orientation.StartFlag) :
    FirstReturn.IsFirst F.orientation.boundaryStep (Set.range t.startFlagEmbedding)
      (t.startFlagEmbedding g) (t.returnWidth g) :=
  FirstReturn.returnTime_spec F.orientation.boundaryStep
    (Set.range t.startFlagEmbedding) ⟨t.startFlagEmbedding g, ⟨g, rfl⟩⟩

theorem returnWidth_pos (t : RibbonSuppressionTransport F H) (g : H.orientation.StartFlag) :
    0 < t.returnWidth g := (t.returnWidth_first g).pos

theorem returnWidth_end (t : RibbonSuppressionTransport F H)
    (hfirst : t.FirstReturnCompatible) (g : H.orientation.StartFlag) :
    (F.orientation.boundaryStep^[t.returnWidth g]) (t.startFlagEmbedding g) =
      t.startFlagEmbedding (H.orientation.boundaryStep g) :=
  (t.returnWidth_first g).nextHit.unique (hfirst g)

private def arrivalSideFibreEquiv (t : RibbonSuppressionTransport F H)
    (ht : t.EveryStartArrives) (g : H.orientation.StartFlag) :
    {x : F.orientation.StartFlag //
      FirstReturn.Arrival F.orientation.boundaryStep (Set.range t.startFlagEmbedding)
        x (t.startFlagEmbedding (H.orientation.boundaryStep g))} ≃
      {f : F.orientation.StartFlag // t.sideOwner ht f = g} where
  toFun x := ⟨F.orientation.boundaryStep.symm x.val, (t.sideOwner_eq_iff ht _ g).mpr (by
    simpa only [Equiv.apply_symm_apply] using x.property)⟩
  invFun f := ⟨F.orientation.boundaryStep f.val, (t.sideOwner_eq_iff ht _ g).mp f.property⟩
  left_inv x := Subtype.ext (F.orientation.boundaryStep.apply_symm_apply x.val)
  right_inv f := Subtype.ext (F.orientation.boundaryStep.symm_apply_apply f.val)

/-- Every original side in the fibre appears once at its actual forward
distance from the retained initial side. -/
def sideIntervalEquiv (t : RibbonSuppressionTransport F H)
    (hfirst : t.FirstReturnCompatible) (ht : t.EveryStartArrives)
    (g : H.orientation.StartFlag) :
    Fin (t.returnWidth g) ≃ {f : F.orientation.StartFlag // t.sideOwner ht f = g} :=
  (FirstReturn.BoundaryGap.gapEquiv F.orientation.boundaryStep
    (Set.range t.startFlagEmbedding) (t.startFlagEmbedding g)
    (t.startFlagEmbedding (H.orientation.boundaryStep g)) (t.returnWidth g)
    ⟨g, rfl⟩ (t.returnWidth_first g) (t.returnWidth_end hfirst g)).trans
      (t.arrivalSideFibreEquiv ht g)

@[simp] theorem sideIntervalEquiv_val (t : RibbonSuppressionTransport F H)
    (hfirst : t.FirstReturnCompatible) (ht : t.EveryStartArrives)
    (g : H.orientation.StartFlag) (i : Fin (t.returnWidth g)) :
    (t.sideIntervalEquiv hfirst ht g i).val =
      (F.orientation.boundaryStep^[i.val]) (t.startFlagEmbedding g) := by
  change F.orientation.boundaryStep.symm
    ((F.orientation.boundaryStep^[i.val + 1]) (t.startFlagEmbedding g)) = _
  rw [Function.iterate_succ_apply', F.orientation.boundaryStep.symm_apply_apply]

theorem card_sideOwner_fibre (t : RibbonSuppressionTransport F H)
    (hfirst : t.FirstReturnCompatible) (ht : t.EveryStartArrives)
    (g : H.orientation.StartFlag) :
    Nat.card {f : F.orientation.StartFlag // t.sideOwner ht f = g} = t.returnWidth g := by
  simpa only [Nat.card_fin] using (Nat.card_congr (t.sideIntervalEquiv hfirst ht g)).symm

end
end GinibreProducts.Ribbon.RibbonSuppressionTransport
