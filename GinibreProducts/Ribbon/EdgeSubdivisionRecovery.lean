import GinibreProducts.Ribbon.EdgeSubdivisionSector
import GinibreProducts.Ribbon.SuppressionHighCarrier

/-! # Actual suppression recovers the prescribed subdivided core

The high-degree carrier is the literal first-start/last-end carrier of
the explicit construction. Uniqueness of positive first return then
identifies the suppressed side move with the prescribed core side move.
Individual auxiliary core signs are not part of this comparison.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SignedPairing

noncomputable section

variable {α : Type} [Fintype α] (P : SignedPairing α) (ℓ : α → ℕ)
    (hpairLength : ∀ a, ℓ (P.partner a) = ℓ a)
    (hpos : ∀ a, 0 < ℓ a) (next : Equiv.Perm α)
    (σ : EdgeSubdivisionSlots ℓ → Bool)
    (hσ : P.EdgeSubdivisionSigns ℓ hpairLength σ)

variable {C : FiniteOrientedRibbon}
    (t : RibbonSuppressionTransport (P.edgeSubdivisionRibbon ℓ hpairLength hpos next σ) C)

include hσ in
theorem edgeSubdivision_recovered_carrier (ht : t.IsDegreeTwoSuppression)
    (hmin : ∀ v, 3 ≤ (P.flagMap next).toMultigraph.degree v)
    (hminC : ∀ v, 3 ≤ C.graph.degree v) :
    Set.range t.inclusion = Set.range (edgeSubdivisionFlagEmbedding ℓ hpos) := by
  ext f
  exact (ht.flag_range_iff
    (P.edgeSubdivision_minDegree_two ℓ hpairLength hpos next σ hσ hmin) hminC f).trans
    (P.edgeSubdivision_high_iff_endpoint ℓ hpairLength hpos next σ hσ hmin f)

variable (hcarrier : Set.range t.inclusion = Set.range (edgeSubdivisionFlagEmbedding ℓ hpos))

private def edgeSubdivisionCoreMap (f : C.Flag) : P.Flag :=
  Classical.choose (show ∃ g, edgeSubdivisionFlagEmbedding ℓ hpos g = t.inclusion f from
    by
      change t.inclusion f ∈ Set.range (edgeSubdivisionFlagEmbedding ℓ hpos)
      rw [← hcarrier]
      exact ⟨f, rfl⟩)

private theorem edgeSubdivisionCoreMap_spec (f : C.Flag) :
    edgeSubdivisionFlagEmbedding ℓ hpos
      (edgeSubdivisionCoreMap P ℓ hpairLength hpos next σ t hcarrier f) = t.inclusion f :=
  Classical.choose_spec (show ∃ g, edgeSubdivisionFlagEmbedding ℓ hpos g = t.inclusion f from
    by
      change t.inclusion f ∈ Set.range (edgeSubdivisionFlagEmbedding ℓ hpos)
      rw [← hcarrier]
      exact ⟨f, rfl⟩)

private def edgeSubdivisionCoreInverse (g : P.Flag) : C.Flag :=
  Classical.choose (show ∃ f, t.inclusion f = edgeSubdivisionFlagEmbedding ℓ hpos g from
    by
      change edgeSubdivisionFlagEmbedding ℓ hpos g ∈ Set.range t.inclusion
      rw [hcarrier]
      exact ⟨g, rfl⟩)

private theorem edgeSubdivisionCoreInverse_spec (g : P.Flag) :
    t.inclusion (edgeSubdivisionCoreInverse P ℓ hpairLength hpos next σ t hcarrier g) =
      edgeSubdivisionFlagEmbedding ℓ hpos g :=
  Classical.choose_spec (show ∃ f, t.inclusion f = edgeSubdivisionFlagEmbedding ℓ hpos g from
    by
      change edgeSubdivisionFlagEmbedding ℓ hpos g ∈ Set.range t.inclusion
      rw [hcarrier]
      exact ⟨g, rfl⟩)

def edgeSubdivisionCoreEquiv : C.Flag ≃ P.Flag where
  toFun := edgeSubdivisionCoreMap P ℓ hpairLength hpos next σ t hcarrier
  invFun := edgeSubdivisionCoreInverse P ℓ hpairLength hpos next σ t hcarrier
  left_inv f := t.inclusion.injective
    ((edgeSubdivisionCoreInverse_spec P ℓ hpairLength hpos next σ t hcarrier _).trans
      (edgeSubdivisionCoreMap_spec P ℓ hpairLength hpos next σ t hcarrier f))
  right_inv g := (edgeSubdivisionFlagEmbedding ℓ hpos).injective
    ((edgeSubdivisionCoreMap_spec P ℓ hpairLength hpos next σ t hcarrier _).trans
      (edgeSubdivisionCoreInverse_spec P ℓ hpairLength hpos next σ t hcarrier g))

theorem edgeSubdivisionCoreEquiv_inclusion (f : C.Flag) :
    edgeSubdivisionFlagEmbedding ℓ hpos
      (edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier f) = t.inclusion f :=
  edgeSubdivisionCoreMap_spec P ℓ hpairLength hpos next σ t hcarrier f

theorem edgeSubdivisionCoreEquiv_endpoint (f : C.Flag) :
    (edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier f).2 =
      C.orientation.endpoint f := by
  rw [← edgeSubdivisionFlagEmbedding_endpoint ℓ hpos
      (edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier f),
    edgeSubdivisionCoreEquiv_inclusion]
  exact (t.orientation f).symm

theorem edgeSubdivisionCoreEquiv_corner (f : C.Flag) :
    edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier (C.map.r1 f) =
      (P.flagMap next).r1
        (edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier f) := by
  apply (edgeSubdivisionFlagEmbedding ℓ hpos).injective
  let q := edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier
  let M := (P.edgeSubdivisionPairing ℓ hpairLength σ).flagMap
    (edgeSubdivisionNext ℓ hpos next)
  have h0 : edgeSubdivisionFlagEmbedding ℓ hpos (q (C.map.r1 f)) = t.inclusion (C.map.r1 f) :=
    edgeSubdivisionCoreEquiv_inclusion P ℓ hpairLength hpos next σ t hcarrier _
  have h1 : t.inclusion (C.map.r1 f) = M.r1 (t.inclusion f) := t.corner f
  have h2 : M.r1 (t.inclusion f) = M.r1 (edgeSubdivisionFlagEmbedding ℓ hpos (q f)) :=
    congrArg M.r1 (edgeSubdivisionCoreEquiv_inclusion P ℓ hpairLength hpos next σ t hcarrier f).symm
  have h3 : M.r1 (edgeSubdivisionFlagEmbedding ℓ hpos (q f)) =
      edgeSubdivisionFlagEmbedding ℓ hpos ((P.flagMap next).r1 (q f)) :=
    (P.edgeSubdivisionFlagEmbedding_corner ℓ hpairLength hpos next σ (q f)).symm
  exact h0.trans (h1.trans (h2.trans h3))

include hσ in
theorem edgeSubdivisionCoreEquiv_strip (f : C.Flag) :
    edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier (C.map.r2 f) =
      (P.flagMap next).r2
        (edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier f) := by
  apply (edgeSubdivisionFlagEmbedding ℓ hpos).injective
  let q := edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier
  let M := (P.edgeSubdivisionPairing ℓ hpairLength σ).flagMap
    (edgeSubdivisionNext ℓ hpos next)
  have h0 : edgeSubdivisionFlagEmbedding ℓ hpos (q (C.map.r2 f)) = t.inclusion (C.map.r2 f) :=
    edgeSubdivisionCoreEquiv_inclusion P ℓ hpairLength hpos next σ t hcarrier _
  have h1 : t.inclusion (C.map.r2 f) = M.r2 (t.inclusion f) := t.strip f
  have h2 : M.r2 (t.inclusion f) = M.r2 (edgeSubdivisionFlagEmbedding ℓ hpos (q f)) :=
    congrArg M.r2 (edgeSubdivisionCoreEquiv_inclusion P ℓ hpairLength hpos next σ t hcarrier f).symm
  have h3 : M.r2 (edgeSubdivisionFlagEmbedding ℓ hpos (q f)) =
      edgeSubdivisionFlagEmbedding ℓ hpos ((P.flagMap next).r2 (q f)) :=
    (P.edgeSubdivisionFlagEmbedding_strip ℓ hpairLength hpos σ hσ (q f)).symm
  exact h0.trans (h1.trans (h2.trans h3))

include hcarrier in
theorem edgeSubdivision_recovered_start_range :
    Set.range t.startFlagEmbedding =
      Set.range (edgeSubdivisionStartEmbedding ℓ hpos next P hpairLength σ) := by
  ext f
  calc
    f ∈ Set.range t.startFlagEmbedding ↔ f.val ∈ Set.range t.inclusion :=
      t.mem_range_startFlagEmbedding_iff f
    _ ↔ f.val ∈ Set.range (edgeSubdivisionFlagEmbedding ℓ hpos) :=
      Set.ext_iff.mp hcarrier f.val
    _ ↔ f ∈ Set.range (edgeSubdivisionStartEmbedding ℓ hpos next P hpairLength σ) := by
      constructor
      · rintro ⟨⟨a, b⟩, hg⟩
        have hb : b = false :=
          ((edgeSubdivisionFlagEmbedding_endpoint ℓ hpos (a, b)).symm.trans
            (congrArg Prod.snd hg)).trans f.property
        subst b
        exact ⟨a, Subtype.ext hg⟩
      · rintro ⟨a, ha⟩
        exact ⟨(a, false), congrArg Subtype.val ha⟩

theorem edgeSubdivisionCoreEquiv_start (f : C.orientation.StartFlag) :
    edgeSubdivisionStartEmbedding ℓ hpos next P hpairLength σ
        (edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier f.val).1 =
      t.startFlagEmbedding f := by
  apply Subtype.ext
  have hb : (edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier f.val).2 = false :=
    (edgeSubdivisionCoreEquiv_endpoint P ℓ hpairLength hpos next σ t hcarrier f.val).trans
      f.property
  have hp :
      ((edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier f.val).1, false) =
        edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier f.val :=
    Prod.ext rfl hb.symm
  change (edgeSubdivisionFirst ℓ hpos
      (edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier f.val).1, false) = _
  exact (congrArg (edgeSubdivisionFlagEmbedding ℓ hpos) hp).trans
    (edgeSubdivisionCoreEquiv_inclusion P ℓ hpairLength hpos next σ t hcarrier f.val)

theorem edgeSubdivisionCoreEquiv_boundary (ht : t.FirstReturnCompatible)
    (f : C.orientation.StartFlag) :
    edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier
        (C.map.r1 (C.map.r0 f.val)) =
      (P.flagMap next).r1 ((P.flagMap next).r0
        (edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier f.val)) := by
  have hmodel := edgeSubdivision_boundary_nextHit ℓ hpos next P hpairLength σ
    (edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier f.val).1
  rw [← edgeSubdivision_recovered_start_range P ℓ hpairLength hpos next σ t hcarrier,
    edgeSubdivisionCoreEquiv_start P ℓ hpairLength hpos next σ t hcarrier f] at hmodel
  have hend := (ht f).unique hmodel
  have hv := congrArg Subtype.val hend
  apply (edgeSubdivisionFlagEmbedding ℓ hpos).injective
  rw [edgeSubdivisionCoreEquiv_inclusion]
  have hb : (edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier f.val).2 = false :=
    (edgeSubdivisionCoreEquiv_endpoint P ℓ hpairLength hpos next σ t hcarrier f.val).trans
      f.property
  have hp : edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier f.val =
      ((edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier f.val).1, false) :=
    Prod.ext rfl hb
  rw [hp]
  exact hv

theorem edgeSubdivisionCoreEquiv_along (ht : t.FirstReturnCompatible) (f : C.Flag) :
    edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier (C.map.r0 f) =
      (P.flagMap next).r0
        (edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier f) := by
  have main : ∀ g : C.Flag, C.orientation.endpoint g = false →
      edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier (C.map.r0 g) =
        (P.flagMap next).r0
          (edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier g) := by
    intro g hg
    have h := edgeSubdivisionCoreEquiv_boundary P ℓ hpairLength hpos next σ t hcarrier ht ⟨g, hg⟩
    rw [edgeSubdivisionCoreEquiv_corner] at h
    exact (P.flagMap next).r1.injective h
  cases hf : C.orientation.endpoint f with
  | false => exact main f hf
  | true =>
    have hp : C.orientation.endpoint (C.map.r0 f) = false := by
      rw [C.orientation.along, hf]
      rfl
    have h := main (C.map.r0 f) hp
    rw [C.map.involutive0 f] at h
    have hh := congrArg (P.flagMap next).r0 h
    rw [(P.flagMap next).involutive0] at hh
    exact hh.symm

def edgeSubdivisionCoreFlagIso (ht : t.FirstReturnCompatible) : FlagIso C.map (P.flagMap next) where
  equiv := edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier
  map0 := edgeSubdivisionCoreEquiv_along P ℓ hpairLength hpos next σ t hcarrier ht
  map1 := edgeSubdivisionCoreEquiv_corner P ℓ hpairLength hpos next σ t hcarrier
  map2 := edgeSubdivisionCoreEquiv_strip P ℓ hpairLength hpos next σ hσ t hcarrier

include hσ in
theorem edgeSubdivision_exists_recovery
    (hc : (P.flagMap next).toMultigraph.Connected)
    (hmin : ∀ v, 3 ≤ (P.flagMap next).toMultigraph.degree v) :
    ∃ C : FiniteOrientedRibbon,
      ∃ t : RibbonSuppressionTransport (P.edgeSubdivisionRibbon ℓ hpairLength hpos next σ) C,
        t.IsDegreeTwoSuppression ∧ C.graph.Connected ∧ (∀ v, 3 ≤ C.graph.degree v) ∧
        ∃ e : FlagIso C.map (P.flagMap next),
          (∀ f, (e.equiv f).2 = C.orientation.endpoint f) ∧
          ∀ f, t.inclusion f = edgeSubdivisionFlagEmbedding ℓ hpos (e.equiv f) := by
  obtain ⟨C, red, hconnC, hminC⟩ :=
    P.edgeSubdivision_exists_actual_suppression ℓ hpairLength hpos next σ hσ hc hmin
  obtain ⟨t, ht⟩ := red.sideTransport_with_degree_history
  let hcarrier := P.edgeSubdivision_recovered_carrier ℓ hpairLength hpos next σ hσ t ht hmin hminC
  refine ⟨C, t, ht, hconnC, hminC,
    edgeSubdivisionCoreFlagIso P ℓ hpairLength hpos next σ hσ t hcarrier
      ht.isSuppression.firstReturnCompatible, ?_, ?_⟩
  · exact edgeSubdivisionCoreEquiv_endpoint P ℓ hpairLength hpos next σ t hcarrier
  · intro f
    exact (edgeSubdivisionCoreEquiv_inclusion P ℓ hpairLength hpos next σ t hcarrier f).symm

end

end GinibreProducts.Ribbon.SignedPairing
