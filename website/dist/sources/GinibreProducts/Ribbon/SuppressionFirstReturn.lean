import GinibreProducts.Ribbon.SuppressionTransport
import GinibreProducts.Ribbon.FirstArrival
import GinibreProducts.Ribbon.FlagIso

/-!
# Literal boundary and chain order under degree-two suppression

Every local splice is a first return on the original directed boundary.
The certificates compose along the same transport. They determine the
remaining flag map from the literal retained flags, independently of the
order of splicing. Traversing a reduced edge is first arrival along the
original chain, starting at the opposite endpoint of its first side.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

namespace RibbonSuppressionTransport

variable {F H J : FiniteOrientedRibbon}

def startFlagEmbedding (t : RibbonSuppressionTransport F H) :
    H.orientation.StartFlag ↪ F.orientation.StartFlag where
  toFun f := ⟨t.inclusion f.val, (t.orientation f.val).symm.trans f.property⟩
  inj' _f _g h := Subtype.ext (t.inclusion.injective (congrArg Subtype.val h))

@[simp] theorem startFlagEmbedding_val (t : RibbonSuppressionTransport F H)
    (f : H.orientation.StartFlag) :
    (t.startFlagEmbedding f).val = t.inclusion f.val := rfl

@[simp] theorem startFlagEmbedding_trans (t : RibbonSuppressionTransport F H)
    (u : RibbonSuppressionTransport H J) (f : J.orientation.StartFlag) :
    (t.trans u).startFlagEmbedding f = t.startFlagEmbedding (u.startFlagEmbedding f) := rfl

/-- The original next retained occurrence is the actual new boundary step. -/
def FirstReturnCompatible (t : RibbonSuppressionTransport F H) : Prop :=
  ∀ f : H.orientation.StartFlag,
    FirstReturn.NextHit F.orientation.boundaryStep (Set.range t.startFlagEmbedding)
      (t.startFlagEmbedding f) (t.startFlagEmbedding (H.orientation.boundaryStep f))

theorem firstReturnCompatible_refl (F : FiniteOrientedRibbon) :
    (refl F).FirstReturnCompatible := by
  intro f
  exact .step f ⟨F.orientation.boundaryStep f, rfl⟩

theorem FirstReturnCompatible.trans {t : RibbonSuppressionTransport F H}
    {u : RibbonSuppressionTransport H J} (ht : t.FirstReturnCompatible)
    (hu : u.FirstReturnCompatible) : (t.trans u).FirstReturnCompatible := by
  intro f
  have h := (hu f).map_induced t.startFlagEmbedding ht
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

theorem firstReturnCompatible_suppress (F : FiniteOrientedRibbon)
    (D : F.map.LocalSuppressionData) :
    (F.suppressionTransport D).FirstReturnCompatible := by
  intro f
  by_cases hc : D.center (F.map.r0 f.val.val)
  · have hs := D.boundaryStep_embedding_of_center F.orientation f hc
    change (F.suppressionTransport D).startFlagEmbedding
        ((F.suppress D).orientation.boundaryStep f) =
      F.orientation.boundaryStep (F.orientation.boundaryStep
        ((F.suppressionTransport D).startFlagEmbedding f)) at hs
    have havoid : F.orientation.boundaryStep
        ((F.suppressionTransport D).startFlagEmbedding f) ∉
        Set.range (F.suppressionTransport D).startFlagEmbedding := by
      rintro ⟨g, hg⟩
      have hv := congrArg Subtype.val hg
      have hcenter := (D.stable1 (F.map.r0 f.val.val)).mpr hc
      apply g.val.property
      change g.val.val = F.map.r1 (F.map.r0 f.val.val) at hv
      rw [hv]
      exact hcenter
    rw [hs]
    exact .skip _ havoid (.step _ ⟨(F.suppress D).orientation.boundaryStep f, hs⟩)
  · have hs := D.boundaryStep_embedding_of_not_center F.orientation f hc
    change (F.suppressionTransport D).startFlagEmbedding
        ((F.suppress D).orientation.boundaryStep f) =
      F.orientation.boundaryStep ((F.suppressionTransport D).startFlagEmbedding f) at hs
    rw [hs]
    exact .step _ ⟨(F.suppress D).orientation.boundaryStep f, hs⟩

/-- A history is indexed by the exact inclusion and face/side transport. -/
inductive IsSuppression : {F H : FiniteOrientedRibbon} →
    RibbonSuppressionTransport F H → Prop
  | refl (F : FiniteOrientedRibbon) : IsSuppression (RibbonSuppressionTransport.refl F)
  | suppress (F : FiniteOrientedRibbon) (D : F.map.LocalSuppressionData)
      {H : FiniteOrientedRibbon} (tail : RibbonSuppressionTransport (F.suppress D) H)
      (history : IsSuppression tail) : IsSuppression ((F.suppressionTransport D).trans tail)

theorem IsSuppression.firstReturnCompatible {t : RibbonSuppressionTransport F H}
    (history : t.IsSuppression) : t.FirstReturnCompatible := by
  induction history with
  | refl F => exact firstReturnCompatible_refl F
  | suppress F D tail _ ih => exact (firstReturnCompatible_suppress F D).trans ih

theorem mem_range_startFlagEmbedding_iff (t : RibbonSuppressionTransport F H)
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

theorem mem_range_inclusion_corner_iff (t : RibbonSuppressionTransport F H)
    (f : F.Flag) : F.map.r1 f ∈ Set.range t.inclusion ↔ f ∈ Set.range t.inclusion := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨H.map.r1 g, ?_⟩
    rw [t.corner, hg, F.map.involutive1]
  · rintro ⟨g, rfl⟩
    exact ⟨H.map.r1 g, t.corner g⟩

private theorem nextHit_chainArrival (t : RibbonSuppressionTransport F H)
    {x y : F.orientation.StartFlag}
    (h : FirstReturn.NextHit F.orientation.boundaryStep
      (Set.range t.startFlagEmbedding) x y) :
    FirstReturn.Arrival (fun f => F.map.r0 (F.map.r1 f)) (Set.range t.inclusion)
      (F.map.r0 x.val) (F.map.r1 y.val) := by
  induction h with
  | step x hx =>
    have hmem : F.map.r0 x.val ∈ Set.range t.inclusion := by
      apply (t.mem_range_inclusion_corner_iff _).mp
      exact (t.mem_range_startFlagEmbedding_iff (F.orientation.boundaryStep x)).mp hx
    change FirstReturn.Arrival _ _ (F.map.r0 x.val)
      (F.map.r1 (F.map.r1 (F.map.r0 x.val)))
    rw [F.map.involutive1]
    exact .here _ hmem
  | skip x hx _ ih =>
    have hnot : F.map.r0 x.val ∉ Set.range t.inclusion := by
      intro hmem
      apply hx
      apply (t.mem_range_startFlagEmbedding_iff (F.orientation.boundaryStep x)).mpr
      exact (t.mem_range_inclusion_corner_iff _).mpr hmem
    exact .advance _ hnot ih

/-- The end of an actual reduced edge is the first retained original flag
encountered through its degree-two chain. A chain of one edge has zero
intermediate advances. -/
theorem chain_firstArrival (t : RibbonSuppressionTransport F H)
    (ht : t.FirstReturnCompatible) (f : H.orientation.StartFlag) :
    FirstReturn.Arrival (fun x => F.map.r0 (F.map.r1 x)) (Set.range t.inclusion)
      (F.map.r0 (t.inclusion f.val)) (t.inclusion (H.map.r0 f.val)) := by
  have h := t.nextHit_chainArrival (ht f)
  change FirstReturn.Arrival _ _ _
    (F.map.r1 (t.inclusion (H.map.r1 (H.map.r0 f.val)))) at h
  rw [t.corner, F.map.involutive1] at h
  exact h

private def sameCarrierMap (t : RibbonSuppressionTransport F H)
    (u : RibbonSuppressionTransport F J)
    (hcarrier : Set.range t.inclusion = Set.range u.inclusion) (f : H.Flag) : J.Flag :=
  Classical.choose (show ∃ g, u.inclusion g = t.inclusion f from
    by
      change t.inclusion f ∈ Set.range u.inclusion
      rw [← hcarrier]
      exact ⟨f, rfl⟩)

private theorem sameCarrierMap_spec (t : RibbonSuppressionTransport F H)
    (u : RibbonSuppressionTransport F J)
    (hcarrier : Set.range t.inclusion = Set.range u.inclusion) (f : H.Flag) :
    u.inclusion (sameCarrierMap t u hcarrier f) = t.inclusion f :=
  Classical.choose_spec (show ∃ g, u.inclusion g = t.inclusion f from
    by
      change t.inclusion f ∈ Set.range u.inclusion
      rw [← hcarrier]
      exact ⟨f, rfl⟩)

def sameCarrierEquiv (t : RibbonSuppressionTransport F H)
    (u : RibbonSuppressionTransport F J)
    (hcarrier : Set.range t.inclusion = Set.range u.inclusion) : H.Flag ≃ J.Flag where
  toFun := sameCarrierMap t u hcarrier
  invFun := sameCarrierMap u t hcarrier.symm
  left_inv f := t.inclusion.injective
    ((sameCarrierMap_spec u t hcarrier.symm _).trans (sameCarrierMap_spec t u hcarrier f))
  right_inv f := u.inclusion.injective
    ((sameCarrierMap_spec t u hcarrier _).trans (sameCarrierMap_spec u t hcarrier.symm f))

@[simp] theorem sameCarrierEquiv_inclusion (t : RibbonSuppressionTransport F H)
    (u : RibbonSuppressionTransport F J)
    (hcarrier : Set.range t.inclusion = Set.range u.inclusion) (f : H.Flag) :
    u.inclusion (t.sameCarrierEquiv u hcarrier f) = t.inclusion f :=
  sameCarrierMap_spec t u hcarrier f

theorem sameCarrierEquiv_orientation (t : RibbonSuppressionTransport F H)
    (u : RibbonSuppressionTransport F J)
    (hcarrier : Set.range t.inclusion = Set.range u.inclusion) (f : H.Flag) :
    J.orientation.endpoint (t.sameCarrierEquiv u hcarrier f) = H.orientation.endpoint f := by
  rw [u.orientation, t.sameCarrierEquiv_inclusion, ← t.orientation]

theorem sameCarrierEquiv_corner (t : RibbonSuppressionTransport F H)
    (u : RibbonSuppressionTransport F J)
    (hcarrier : Set.range t.inclusion = Set.range u.inclusion) (f : H.Flag) :
    t.sameCarrierEquiv u hcarrier (H.map.r1 f) =
      J.map.r1 (t.sameCarrierEquiv u hcarrier f) := by
  apply u.inclusion.injective
  rw [t.sameCarrierEquiv_inclusion, u.corner, t.sameCarrierEquiv_inclusion, t.corner]

theorem sameCarrierEquiv_strip (t : RibbonSuppressionTransport F H)
    (u : RibbonSuppressionTransport F J)
    (hcarrier : Set.range t.inclusion = Set.range u.inclusion) (f : H.Flag) :
    t.sameCarrierEquiv u hcarrier (H.map.r2 f) =
      J.map.r2 (t.sameCarrierEquiv u hcarrier f) := by
  apply u.inclusion.injective
  rw [t.sameCarrierEquiv_inclusion, u.strip, t.sameCarrierEquiv_inclusion, t.strip]

theorem sameCarrier_start_range (t : RibbonSuppressionTransport F H)
    (u : RibbonSuppressionTransport F J)
    (hcarrier : Set.range t.inclusion = Set.range u.inclusion) :
    Set.range t.startFlagEmbedding = Set.range u.startFlagEmbedding := by
  ext f
  exact (t.mem_range_startFlagEmbedding_iff f).trans
    ((Set.ext_iff.mp hcarrier f.val).trans (u.mem_range_startFlagEmbedding_iff f).symm)

theorem sameCarrierEquiv_boundary (t : RibbonSuppressionTransport F H)
    (u : RibbonSuppressionTransport F J)
    (hcarrier : Set.range t.inclusion = Set.range u.inclusion)
    (ht : t.FirstReturnCompatible) (hu : u.FirstReturnCompatible)
    (f : H.orientation.StartFlag) :
    t.sameCarrierEquiv u hcarrier (H.map.r1 (H.map.r0 f.val)) =
      J.map.r1 (J.map.r0 (t.sameCarrierEquiv u hcarrier f.val)) := by
  let g : J.orientation.StartFlag :=
    ⟨t.sameCarrierEquiv u hcarrier f.val,
      (t.sameCarrierEquiv_orientation u hcarrier f.val).trans f.property⟩
  have hstart : u.startFlagEmbedding g = t.startFlagEmbedding f :=
    Subtype.ext (t.sameCarrierEquiv_inclusion u hcarrier f.val)
  have hJ := hu g
  rw [hstart, ← t.sameCarrier_start_range u hcarrier] at hJ
  have hends := (ht f).unique hJ
  apply u.inclusion.injective
  rw [t.sameCarrierEquiv_inclusion]
  exact congrArg Subtype.val hends

theorem sameCarrierEquiv_along (t : RibbonSuppressionTransport F H)
    (u : RibbonSuppressionTransport F J)
    (hcarrier : Set.range t.inclusion = Set.range u.inclusion)
    (ht : t.FirstReturnCompatible) (hu : u.FirstReturnCompatible) (f : H.Flag) :
    t.sameCarrierEquiv u hcarrier (H.map.r0 f) =
      J.map.r0 (t.sameCarrierEquiv u hcarrier f) := by
  have main : ∀ g : H.Flag, H.orientation.endpoint g = false →
      t.sameCarrierEquiv u hcarrier (H.map.r0 g) =
        J.map.r0 (t.sameCarrierEquiv u hcarrier g) := by
    intro g hg
    have h := t.sameCarrierEquiv_boundary u hcarrier ht hu ⟨g, hg⟩
    rw [t.sameCarrierEquiv_corner] at h
    exact J.map.r1.injective h
  cases hf : H.orientation.endpoint f with
  | false => exact main f hf
  | true =>
    have hp : H.orientation.endpoint (H.map.r0 f) = false := by
      rw [H.orientation.along, hf]
      rfl
    have h := main (H.map.r0 f) hp
    rw [H.map.involutive0] at h
    have h' := congrArg J.map.r0 h
    rw [J.map.involutive0] at h'
    exact h'.symm

/-- The retained original flags determine every move of the actual splice. -/
def sameCarrierFlagIso (t : RibbonSuppressionTransport F H)
    (u : RibbonSuppressionTransport F J)
    (hcarrier : Set.range t.inclusion = Set.range u.inclusion)
    (ht : t.IsSuppression) (hu : u.IsSuppression) : FlagIso H.map J.map where
  equiv := t.sameCarrierEquiv u hcarrier
  map0 := t.sameCarrierEquiv_along u hcarrier ht.firstReturnCompatible hu.firstReturnCompatible
  map1 := t.sameCarrierEquiv_corner u hcarrier
  map2 := t.sameCarrierEquiv_strip u hcarrier

end RibbonSuppressionTransport

/-- The actual reduction supplies one transport with all its boundary
certificates, rather than independent choices of inclusions and arcs. -/
theorem FlagSuppressionReduction.sideTransport_with_history {F H : FiniteOrientedRibbon}
    (red : FlagSuppressionReduction F H) :
    ∃ t : RibbonSuppressionTransport F H, t.IsSuppression := by
  induction red with
  | refl F => exact ⟨RibbonSuppressionTransport.refl F, .refl F⟩
  | @step F H D E hcenter tail ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨(F.suppressionTransport D).trans t, .suppress F D t ht⟩

end
end GinibreProducts.Ribbon
