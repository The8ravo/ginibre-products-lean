import GinibreProducts.Ribbon.EdgeSubdivisionVertices
import GinibreProducts.Ribbon.EdgeSubdivisionOrder
import GinibreProducts.Ribbon.MarkedFlagSuppression
import Mathlib.Logic.Equiv.Set

/-! # Subdivision recovery with marked degree-two vertices retained

Only unmarked degree-two vertices are suppressed.  The original core may
itself have marked degree-two vertices; all indexed corner flags are
preserved by the recovered three-involution isomorphism.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.SignedPairing
noncomputable section

variable {α : Type} [Fintype α] (P : SignedPairing α) (ℓ : α → ℕ)
    (hpairLength : ∀ a, ℓ (P.partner a) = ℓ a)
    (hpos : ∀ a, 0 < ℓ a) (next : Equiv.Perm α)
    (σ : EdgeSubdivisionSlots ℓ → Bool)
    (hσ : P.EdgeSubdivisionSigns ℓ hpairLength σ)

section Recovery

variable {C : FiniteOrientedRibbon}
    (t : RibbonSuppressionTransport (P.edgeSubdivisionRibbon ℓ hpairLength hpos next σ) C)

variable (hcarrier : Set.range t.inclusion = Set.range (edgeSubdivisionFlagEmbedding ℓ hpos))

def edgeSubdivisionCoreEquiv : C.Flag ≃ P.Flag :=
  ((Equiv.ofInjective t.inclusion t.inclusion.injective).trans (Equiv.setCongr hcarrier)).trans
    (Equiv.ofInjective (edgeSubdivisionFlagEmbedding ℓ hpos)
      (edgeSubdivisionFlagEmbedding ℓ hpos).injective).symm

local notation "coreEquiv" =>
  edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier

theorem edgeSubdivisionCoreEquiv_inclusion (f : C.Flag) :
    edgeSubdivisionFlagEmbedding ℓ hpos
      (coreEquiv f) = t.inclusion f :=
  Equiv.apply_ofInjective_symm (edgeSubdivisionFlagEmbedding ℓ hpos).injective _

theorem edgeSubdivisionCoreEquiv_endpoint (f : C.Flag) :
    (coreEquiv f).2 =
      C.orientation.endpoint f := by
  rw [← edgeSubdivisionFlagEmbedding_endpoint ℓ hpos
      (coreEquiv f),
    edgeSubdivisionCoreEquiv_inclusion]
  exact (t.orientation f).symm

theorem edgeSubdivisionCoreEquiv_corner (f : C.Flag) :
    coreEquiv (C.map.r1 f) =
      (P.flagMap next).r1
        (coreEquiv f) := by
  apply (edgeSubdivisionFlagEmbedding ℓ hpos).injective
  rw [edgeSubdivisionCoreEquiv_inclusion,
    P.edgeSubdivisionFlagEmbedding_corner ℓ hpairLength hpos next σ,
    edgeSubdivisionCoreEquiv_inclusion]
  exact t.corner f

include hσ in
theorem edgeSubdivisionCoreEquiv_strip (f : C.Flag) :
    coreEquiv (C.map.r2 f) =
      (P.flagMap next).r2
        (coreEquiv f) := by
  apply (edgeSubdivisionFlagEmbedding ℓ hpos).injective
  rw [edgeSubdivisionCoreEquiv_inclusion]
  change t.inclusion (C.map.r2 f) = edgeSubdivisionFlagEmbedding ℓ hpos (P.across (coreEquiv f))
  rw [P.edgeSubdivisionFlagEmbedding_strip ℓ hpairLength hpos σ hσ,
    edgeSubdivisionCoreEquiv_inclusion]
  exact t.strip f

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
        (coreEquiv f.val).1 =
      t.startFlagEmbedding f := by
  apply Subtype.ext
  have hb := (edgeSubdivisionCoreEquiv_endpoint P ℓ hpairLength hpos next σ t hcarrier
    f.val).trans f.property
  have hp : ((coreEquiv f.val).1, false) = coreEquiv f.val := Prod.ext rfl hb.symm
  change edgeSubdivisionFlagEmbedding ℓ hpos ((coreEquiv f.val).1, false) = t.inclusion f.val
  rw [hp, edgeSubdivisionCoreEquiv_inclusion]

theorem edgeSubdivisionCoreEquiv_boundary (ht : t.FirstReturnCompatible)
    (f : C.orientation.StartFlag) :
    coreEquiv
        (C.map.r1 (C.map.r0 f.val)) =
      (P.flagMap next).r1 ((P.flagMap next).r0
        (coreEquiv f.val)) := by
  have hmodel := edgeSubdivision_boundary_nextHit ℓ hpos next P hpairLength σ
    (coreEquiv f.val).1
  rw [← edgeSubdivision_recovered_start_range P ℓ hpairLength hpos next σ t hcarrier,
    edgeSubdivisionCoreEquiv_start P ℓ hpairLength hpos next σ t hcarrier f] at hmodel
  have hb := (edgeSubdivisionCoreEquiv_endpoint P ℓ hpairLength hpos next σ t hcarrier
    f.val).trans f.property
  have hp : coreEquiv f.val = ((coreEquiv f.val).1, false) := Prod.ext rfl hb
  apply (edgeSubdivisionFlagEmbedding ℓ hpos).injective
  rw [edgeSubdivisionCoreEquiv_inclusion, hp]
  exact congrArg Subtype.val ((ht f).unique hmodel)

theorem edgeSubdivisionCoreEquiv_along (ht : t.FirstReturnCompatible) (f : C.Flag) :
    coreEquiv (C.map.r0 f) =
      (P.flagMap next).r0
        (coreEquiv f) := by
  have main : ∀ g : C.Flag, C.orientation.endpoint g = false →
      coreEquiv (C.map.r0 g) =
        (P.flagMap next).r0
          (coreEquiv g) := by
    intro g hg
    have h := edgeSubdivisionCoreEquiv_boundary P ℓ hpairLength hpos next σ t hcarrier ht ⟨g, hg⟩
    rw [edgeSubdivisionCoreEquiv_corner] at h
    exact (P.flagMap next).r1.injective h
  cases hf : C.orientation.endpoint f with
  | false => exact main f hf
  | true =>
    have hp : C.orientation.endpoint (C.map.r0 f) = false := by
      simp [C.orientation.along, hf]
    have h := main (C.map.r0 f) hp
    rw [C.map.involutive0 f] at h
    have hh := congrArg (P.flagMap next).r0 h
    rw [(P.flagMap next).involutive0] at hh
    exact hh.symm

def edgeSubdivisionCoreFlagIso (ht : t.FirstReturnCompatible) : FlagIso C.map (P.flagMap next) where
  equiv := coreEquiv
  map0 := edgeSubdivisionCoreEquiv_along P ℓ hpairLength hpos next σ t hcarrier ht
  map1 := edgeSubdivisionCoreEquiv_corner P ℓ hpairLength hpos next σ t hcarrier
  map2 := edgeSubdivisionCoreEquiv_strip P ℓ hpairLength hpos next σ hσ t hcarrier

end Recovery

include hσ in
theorem edgeSubdivision_minDegree_two_of_minDegree_two
    (hmin : ∀ v, 2 ≤ (P.flagMap next).toMultigraph.degree v) :
    ∀ v, 2 ≤ (P.edgeSubdivisionRibbon ℓ hpairLength hpos next σ).graph.degree v := by
  change ∀ v, 2 ≤ (P.edgeSubdivisionMap ℓ hpairLength hpos next σ).toMultigraph.degree v
  intro v
  induction v using Quotient.inductionOn with
  | h f =>
    by_cases hf : f ∈ Set.range (edgeSubdivisionFlagEmbedding ℓ hpos)
    · obtain ⟨g, rfl⟩ := hf
      rw [← P.edgeSubdivision_endpoint_degree ℓ hpairLength hpos next σ hσ]
      exact hmin _
    · rw [P.edgeSubdivision_degree_of_not_endpoint ℓ hpairLength hpos next σ hσ f hf]

include hσ in
/-- An endpoint is exactly a high vertex or a vertex carrying an original
marked corner.  This includes every marked bivalent vertex. -/
theorem edgeSubdivision_high_or_marked_iff_endpoint {s : ℕ}
    (marks : Fin s → P.Flag)
    (hmin : ∀ v, 2 ≤ (P.flagMap next).toMultigraph.degree v)
    (htwo : ∀ v, (P.flagMap next).toMultigraph.degree v = 2 →
      ∃ j : Fin s, (Quotient.mk (P.flagMap next).vertexSetoid (marks j) :
        (P.flagMap next).Vertex) = v)
    (f : EdgeSubdivisionSlots ℓ × Bool) :
    (3 ≤ (P.edgeSubdivisionRibbon ℓ hpairLength hpos next σ).graph.degree
        (Quotient.mk (P.edgeSubdivisionMap ℓ hpairLength hpos next σ).vertexSetoid f) ∨
      ∃ j : Fin s, (Quotient.mk
        (P.edgeSubdivisionMap ℓ hpairLength hpos next σ).vertexSetoid
        (edgeSubdivisionFlagEmbedding ℓ hpos (marks j)) :
          (P.edgeSubdivisionMap ℓ hpairLength hpos next σ).Vertex) =
        Quotient.mk (P.edgeSubdivisionMap ℓ hpairLength hpos next σ).vertexSetoid f) ↔
      f ∈ Set.range (edgeSubdivisionFlagEmbedding ℓ hpos) := by
  let e := P.edgeSubdivisionCornerStripEmbedding ℓ hpairLength hpos next σ hσ
  constructor
  · rintro (hhigh | ⟨j, hj⟩)
    · by_contra hf
      change 3 ≤ (P.edgeSubdivisionMap ℓ hpairLength hpos next σ).toMultigraph.degree _
        at hhigh
      rw [P.edgeSubdivision_degree_of_not_endpoint ℓ hpairLength hpos next σ hσ f hf]
        at hhigh
      omega
    · exact (e.vertex_range_iff (Quotient.exact hj)).mp ⟨marks j, rfl⟩
  · rintro ⟨g, rfl⟩
    by_cases hdegree : (P.flagMap next).toMultigraph.degree
        (Quotient.mk (P.flagMap next).vertexSetoid g) = 2
    · right
      obtain ⟨j, hj⟩ := htwo _ hdegree
      exact ⟨j, Quotient.sound (e.vertex_map (Quotient.exact hj))⟩
    · left
      change 3 ≤ (P.edgeSubdivisionMap ℓ hpairLength hpos next σ).toMultigraph.degree _
      rw [← P.edgeSubdivision_endpoint_degree ℓ hpairLength hpos next σ hσ]
      have := hmin (Quotient.mk (P.flagMap next).vertexSetoid g)
      omega

include hσ in
/-- Every completed mark-preserving suppression has the exact original
endpoint carrier; no minimum-degree-three hypothesis is needed. -/
theorem edgeSubdivision_recovered_marked_carrier {s : ℕ}
    (marks : Fin s → P.Flag)
    (hmin : ∀ v, 2 ≤ (P.flagMap next).toMultigraph.degree v)
    (htwo : ∀ v, (P.flagMap next).toMultigraph.degree v = 2 →
      ∃ j : Fin s, (Quotient.mk (P.flagMap next).vertexSetoid (marks j) :
        (P.flagMap next).Vertex) = v)
    {C : FiniteOrientedRibbon}
    (marksC : Fin s → C.Flag)
    (t : RibbonSuppressionTransport
      (P.edgeSubdivisionRibbon ℓ hpairLength hpos next σ) C)
    (ht : t.IsDegreeTwoSuppression)
    (hmarks : ∀ j, t.inclusion (marksC j) =
      edgeSubdivisionFlagEmbedding ℓ hpos (marks j))
    (htwoC : ∀ v : C.graph.Vertex, C.graph.degree v = 2 →
      ∃ j : Fin s, (Quotient.mk C.map.vertexSetoid (marksC j) : C.map.Vertex) = v) :
    Set.range t.inclusion = Set.range (edgeSubdivisionFlagEmbedding ℓ hpos) := by
  ext f
  exact (ht.marked_flag_range_iff
    (fun j => edgeSubdivisionFlagEmbedding ℓ hpos (marks j)) marksC hmarks
    (P.edgeSubdivision_minDegree_two_of_minDegree_two ℓ hpairLength hpos next σ hσ hmin)
    htwoC f).trans
      (P.edgeSubdivision_high_or_marked_iff_endpoint ℓ hpairLength hpos next σ hσ
        marks hmin htwo f)

include hσ in
/-- Actual unmarked bivalent suppression recovers the marked original
core, including its twists, boundary directions and exact corner marks. -/
theorem edgeSubdivision_exists_marked_recovery {s : ℕ}
    (marks : Fin s → P.Flag)
    (hc : (P.flagMap next).toMultigraph.Connected)
    (hmin : ∀ v, 2 ≤ (P.flagMap next).toMultigraph.degree v)
    (hs : 0 < s)
    (htwo : ∀ v, (P.flagMap next).toMultigraph.degree v = 2 →
      ∃ j : Fin s, (Quotient.mk (P.flagMap next).vertexSetoid (marks j) :
        (P.flagMap next).Vertex) = v) :
    ∃ (C : FiniteOrientedRibbon) (marksC : Fin s → C.Flag),
      MarkedFlagSuppressionReduction
        (P.edgeSubdivisionRibbon ℓ hpairLength hpos next σ)
        (fun j => edgeSubdivisionFlagEmbedding ℓ hpos (marks j)) C marksC ∧
      C.graph.Connected ∧ (∀ v, 2 ≤ C.graph.degree v) ∧
      (∀ v : C.graph.Vertex, C.graph.degree v = 2 →
        ∃ j : Fin s, (Quotient.mk C.map.vertexSetoid (marksC j) : C.map.Vertex) = v) ∧
      ∃ (t : RibbonSuppressionTransport
          (P.edgeSubdivisionRibbon ℓ hpairLength hpos next σ) C)
        (e : FlagIso C.map (P.flagMap next)),
        t.IsDegreeTwoSuppression ∧
        (∀ j, e.equiv (marksC j) = marks j) ∧
        (∀ f, (e.equiv f).2 = C.orientation.endpoint f) ∧
        ∀ f, t.inclusion f = edgeSubdivisionFlagEmbedding ℓ hpos (e.equiv f) := by
  let B := P.edgeSubdivisionRibbon ℓ hpairLength hpos next σ
  have hminB := P.edgeSubdivision_minDegree_two_of_minDegree_two
    ℓ hpairLength hpos next σ hσ hmin
  have hconnB := P.edgeSubdivision_graph_connected ℓ hpairLength hpos next σ hσ hc
  obtain ⟨C, marksC, red, hmarkedC⟩ :=
    B.exists_markPreserving_suppression
      (fun j => edgeSubdivisionFlagEmbedding ℓ hpos (marks j)) hs hconnB
  obtain ⟨t, ht, hm⟩ := red.transport_with_degree_history
  let hcarrier := P.edgeSubdivision_recovered_marked_carrier
    ℓ hpairLength hpos next σ hσ marks hmin htwo marksC t ht hm hmarkedC
  let e := edgeSubdivisionCoreFlagIso P ℓ hpairLength hpos next σ hσ t hcarrier
    ht.isSuppression.firstReturnCompatible
  refine ⟨C, marksC, red, red.forget.connected_result hconnB,
    red.forget.minDegree_two_result hminB, hmarkedC, t, e, ht, ?_, ?_, ?_⟩
  · intro j
    apply (edgeSubdivisionFlagEmbedding ℓ hpos).injective
    exact (edgeSubdivisionCoreEquiv_inclusion
      P ℓ hpairLength hpos next σ t hcarrier (marksC j)).trans (hm j)
  · exact edgeSubdivisionCoreEquiv_endpoint P ℓ hpairLength hpos next σ t hcarrier
  · intro f
    exact (edgeSubdivisionCoreEquiv_inclusion P ℓ hpairLength hpos next σ t hcarrier f).symm

end
end GinibreProducts.Ribbon.SignedPairing
