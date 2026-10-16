import GinibreProducts.Ribbon.EdgeSubdivision
import GinibreProducts.Ribbon.FirstArrival
import GinibreProducts.Ribbon.FlagConnectivity
import GinibreProducts.Ribbon.FaceOrientation

/-! # Literal path order and connectivity in an edge subdivision

The prescribed core successor is the first positive return at the first
segment of each core side. Each segment keeps its original finite index.
Connectivity of the prescribed core implies connectivity of the explicit
subdivision, without a supplied suppression history.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SignedPairing

noncomputable section

open FirstReturn

variable {α : Type*} (ℓ : α → ℕ) (hpos : ∀ a, 0 < ℓ a) (next : Equiv.Perm α)

def edgeSubdivisionFirstEmbedding : α ↪ EdgeSubdivisionSlots ℓ where
  toFun := edgeSubdivisionFirst ℓ hpos
  inj' _ _ h := congrArg Sigma.fst h

theorem edgeSubdivisionFirst_range (s : EdgeSubdivisionSlots ℓ) :
    s ∈ Set.range (edgeSubdivisionFirstEmbedding ℓ hpos) ↔ s.2.val = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    rfl
  · intro hs
    refine ⟨s.1, ?_⟩
    apply edgeSubdivisionSlot_ext
    · rfl
    · exact hs.symm

theorem edgeSubdivisionNext_iterate_lt (a : α) (n : ℕ) (hn : n < ℓ a) :
    ((edgeSubdivisionNext ℓ hpos next)^[n]) (edgeSubdivisionFirst ℓ hpos a) =
      ⟨a, ⟨n, hn⟩⟩ := by
  have main : ∀ n : ℕ, ∀ hn : n < ℓ a,
      ((edgeSubdivisionNext ℓ hpos next)^[n]) (edgeSubdivisionFirst ℓ hpos a) =
        ⟨a, ⟨n, hn⟩⟩ := by
    intro n
    induction n with
    | zero => intro hn; rfl
    | succ n ih =>
      intro hn
      rw [Function.iterate_succ_apply', ih (by omega)]
      exact edgeSubdivisionNext_interior ℓ hpos next a ⟨n, by omega⟩ hn
  exact main n hn

theorem edgeSubdivisionNext_iterate_length (a : α) :
    ((edgeSubdivisionNext ℓ hpos next)^[ℓ a]) (edgeSubdivisionFirst ℓ hpos a) =
      edgeSubdivisionFirst ℓ hpos (next a) := by
  have hn : ℓ a - 1 < ℓ a := by have := hpos a; omega
  have he : ℓ a = (ℓ a - 1) + 1 := by have := hpos a; omega
  calc
    ((edgeSubdivisionNext ℓ hpos next)^[ℓ a]) (edgeSubdivisionFirst ℓ hpos a) =
        edgeSubdivisionNext ℓ hpos next
          (((edgeSubdivisionNext ℓ hpos next)^[ℓ a - 1])
            (edgeSubdivisionFirst ℓ hpos a)) := by
      conv_lhs => rw [he, Function.iterate_succ_apply']
    _ = edgeSubdivisionNext ℓ hpos next (edgeSubdivisionLast ℓ hpos a) :=
      congrArg (edgeSubdivisionNext ℓ hpos next)
        (edgeSubdivisionNext_iterate_lt ℓ hpos next a (ℓ a - 1) hn)
    _ = edgeSubdivisionFirst ℓ hpos (next a) := edgeSubdivisionNext_last ℓ hpos next a

theorem edgeSubdivision_firstReturn (a : α) :
    IsFirst (edgeSubdivisionNext ℓ hpos next)
      (Set.range (edgeSubdivisionFirstEmbedding ℓ hpos))
      (edgeSubdivisionFirst ℓ hpos a) (ℓ a) := by
  refine ⟨hpos a, ?_, ?_⟩
  · rw [edgeSubdivisionNext_iterate_length ℓ hpos next]
    exact ⟨next a, rfl⟩
  · intro i hi hil
    rw [edgeSubdivisionNext_iterate_lt ℓ hpos next a i hil,
      edgeSubdivisionFirst_range]
    exact Nat.ne_of_gt hi

theorem edgeSubdivision_nextHit (a : α) :
    NextHit (edgeSubdivisionNext ℓ hpos next)
      (Set.range (edgeSubdivisionFirstEmbedding ℓ hpos))
      (edgeSubdivisionFirst ℓ hpos a) (edgeSubdivisionFirst ℓ hpos (next a)) := by
  have h := (edgeSubdivision_firstReturn ℓ hpos next a).nextHit
  rwa [edgeSubdivisionNext_iterate_length ℓ hpos next] at h

section FiniteReturn

variable [Finite α]

theorem edgeSubdivision_returnTime (a : α) :
    returnTime (edgeSubdivisionNext ℓ hpos next)
      (Set.range (edgeSubdivisionFirstEmbedding ℓ hpos))
      ⟨edgeSubdivisionFirst ℓ hpos a, ⟨a, rfl⟩⟩ = ℓ a :=
  (returnTime_spec _ _ _).unique (edgeSubdivision_firstReturn ℓ hpos next a)

end FiniteReturn

variable (P : SignedPairing α)
    (hpairLength : ∀ a, ℓ (P.partner a) = ℓ a)
    (σ : EdgeSubdivisionSlots ℓ → Bool)
    (hσ : P.EdgeSubdivisionSigns ℓ hpairLength σ)

private theorem edgeSubdivision_connected_next (s : EdgeSubdivisionSlots ℓ) :
    ((P.edgeSubdivisionPairing ℓ hpairLength σ).flagMap
      (edgeSubdivisionNext ℓ hpos next)).system.Connected
        (s, false) (edgeSubdivisionNext ℓ hpos next s, false) :=
  ((P.edgeSubdivisionPairing ℓ hpairLength σ).flagMap
      (edgeSubdivisionNext ℓ hpos next)).system.connected_trans
    (((P.edgeSubdivisionPairing ℓ hpairLength σ).flagMap
      (edgeSubdivisionNext ℓ hpos next)).system.connected_generator 0 (s, false))
    (((P.edgeSubdivisionPairing ℓ hpairLength σ).flagMap
      (edgeSubdivisionNext ℓ hpos next)).system.connected_generator 1 (s, true))

/-- Every actual segment lies on the literal path starting at its core side. -/
theorem edgeSubdivision_connected_first (a : α) (i : Fin (ℓ a)) (b : Bool) :
    ((P.edgeSubdivisionPairing ℓ hpairLength σ).flagMap
      (edgeSubdivisionNext ℓ hpos next)).system.Connected
        (edgeSubdivisionFirst ℓ hpos a, false) (⟨a, i⟩, b) := by
  let M := (P.edgeSubdivisionPairing ℓ hpairLength σ).flagMap
    (edgeSubdivisionNext ℓ hpos next)
  have main : ∀ n : ℕ, M.system.Connected
      (edgeSubdivisionFirst ℓ hpos a, false)
      (((edgeSubdivisionNext ℓ hpos next)^[n]) (edgeSubdivisionFirst ℓ hpos a), false) := by
    intro n
    induction n with
    | zero => exact M.system.connected_refl _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact M.system.connected_trans ih
        (edgeSubdivision_connected_next ℓ hpos next P hpairLength σ _)
  have h := main i.val
  rw [edgeSubdivisionNext_iterate_lt ℓ hpos next a i.val i.isLt] at h
  cases b
  · exact h
  · exact M.system.connected_trans h (M.system.connected_generator 0 (⟨a, i⟩, false))

theorem edgeSubdivision_connected_core_side (a : α) (b : Bool) :
    ((P.edgeSubdivisionPairing ℓ hpairLength σ).flagMap
      (edgeSubdivisionNext ℓ hpos next)).system.Connected
        (edgeSubdivisionFlagEmbedding ℓ hpos (a, b))
        (edgeSubdivisionFlagEmbedding ℓ hpos ((P.flagMap next).r0 (a, b))) := by
  have h := edgeSubdivision_connected_first ℓ hpos next P hpairLength σ a
    (edgeSubdivisionLast ℓ hpos a).2 true
  cases b
  · exact h
  · exact ((P.edgeSubdivisionPairing ℓ hpairLength σ).flagMap
      (edgeSubdivisionNext ℓ hpos next)).system.connected_symm h

include hσ in
theorem edgeSubdivision_connected_lift {f g : P.Flag}
    (h : (P.flagMap next).system.Connected f g) :
    ((P.edgeSubdivisionPairing ℓ hpairLength σ).flagMap
      (edgeSubdivisionNext ℓ hpos next)).system.Connected
        (edgeSubdivisionFlagEmbedding ℓ hpos f) (edgeSubdivisionFlagEmbedding ℓ hpos g) := by
  let M := (P.edgeSubdivisionPairing ℓ hpairLength σ).flagMap
    (edgeSubdivisionNext ℓ hpos next)
  change Relation.EqvGen (P.flagMap next).system.Step f g at h
  induction h with
  | rel f g h =>
    rcases h with ⟨k, rfl⟩
    refine Fin.cases ?_ (Fin.cases ?_ (fun _ => ?_)) k
    · exact edgeSubdivision_connected_core_side ℓ hpos next P hpairLength σ f.1 f.2
    · change M.system.Connected (edgeSubdivisionFlagEmbedding ℓ hpos f)
        (edgeSubdivisionFlagEmbedding ℓ hpos ((P.flagMap next).r1 f))
      rw [P.edgeSubdivisionFlagEmbedding_corner ℓ hpairLength hpos next σ]
      exact M.system.connected_generator 1 _
    · change M.system.Connected (edgeSubdivisionFlagEmbedding ℓ hpos f)
        (edgeSubdivisionFlagEmbedding ℓ hpos (P.across f))
      rw [P.edgeSubdivisionFlagEmbedding_strip ℓ hpairLength hpos σ hσ]
      exact M.system.connected_generator 2 _
  | refl f => exact M.system.connected_refl _
  | symm f g _ ih => exact M.system.connected_symm ih
  | trans f g k _ _ hfg hgk => exact M.system.connected_trans hfg hgk

include hσ in
/-- Actual core connectivity implies actual subdivision connectivity. -/
theorem edgeSubdivision_system_connected
    (hc : (P.flagMap next).system.IsConnected) :
    ((P.edgeSubdivisionPairing ℓ hpairLength σ).flagMap
      (edgeSubdivisionNext ℓ hpos next)).system.IsConnected := by
  rintro ⟨⟨a, i⟩, b⟩ ⟨⟨c, j⟩, d⟩
  let M := (P.edgeSubdivisionPairing ℓ hpairLength σ).flagMap
    (edgeSubdivisionNext ℓ hpos next)
  have hfirst := edgeSubdivision_connected_first ℓ hpos next P hpairLength σ a i b
  have hlast := edgeSubdivision_connected_first ℓ hpos next P hpairLength σ c j d
  have hmiddle := edgeSubdivision_connected_lift ℓ hpos next P hpairLength σ hσ
    (hc (a, false) (c, false))
  exact M.system.connected_trans (M.system.connected_symm hfirst)
    (M.system.connected_trans hmiddle hlast)

/-- The retained start flags occupy the first literal segment positions. -/
def edgeSubdivisionStartEmbedding : α ↪
    ((P.edgeSubdivisionPairing ℓ hpairLength σ).faceOrientation
      (edgeSubdivisionNext ℓ hpos next)).StartFlag :=
  (edgeSubdivisionFirstEmbedding ℓ hpos).trans
    ((P.edgeSubdivisionPairing ℓ hpairLength σ).startFlagEquiv
      (edgeSubdivisionNext ℓ hpos next)).toEmbedding

@[simp] theorem edgeSubdivisionStartEmbedding_val (a : α) :
    (edgeSubdivisionStartEmbedding ℓ hpos next P hpairLength σ a).val =
      (edgeSubdivisionFirst ℓ hpos a, false) := rfl

theorem edgeSubdivisionStart_range (s : EdgeSubdivisionSlots ℓ) :
    (P.edgeSubdivisionPairing ℓ hpairLength σ).startFlagEquiv
        (edgeSubdivisionNext ℓ hpos next) s ∈
        Set.range (edgeSubdivisionStartEmbedding ℓ hpos next P hpairLength σ) ↔
      s.2.val = 0 := by
  constructor
  · rintro ⟨a, ha⟩
    have hs := ((P.edgeSubdivisionPairing ℓ hpairLength σ).startFlagEquiv
      (edgeSubdivisionNext ℓ hpos next)).injective ha
    exact (edgeSubdivisionFirst_range ℓ hpos s).mp ⟨a, hs⟩
  · intro hs
    obtain ⟨a, ha⟩ := (edgeSubdivisionFirst_range ℓ hpos s).mpr hs
    exact ⟨a, congrArg
      ((P.edgeSubdivisionPairing ℓ hpairLength σ).startFlagEquiv
        (edgeSubdivisionNext ℓ hpos next)) ha⟩

theorem edgeSubdivision_boundary_iterate (s : EdgeSubdivisionSlots ℓ) (n : ℕ) :
    (((P.edgeSubdivisionPairing ℓ hpairLength σ).faceOrientation
        (edgeSubdivisionNext ℓ hpos next)).boundaryStep^[n])
        ((P.edgeSubdivisionPairing ℓ hpairLength σ).startFlagEquiv
          (edgeSubdivisionNext ℓ hpos next) s) =
      (P.edgeSubdivisionPairing ℓ hpairLength σ).startFlagEquiv
        (edgeSubdivisionNext ℓ hpos next)
        (((edgeSubdivisionNext ℓ hpos next)^[n]) s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      boundaryStep_startFlag]

theorem edgeSubdivision_boundary_firstReturn (a : α) :
    IsFirst ((P.edgeSubdivisionPairing ℓ hpairLength σ).faceOrientation
        (edgeSubdivisionNext ℓ hpos next)).boundaryStep
      (Set.range (edgeSubdivisionStartEmbedding ℓ hpos next P hpairLength σ))
      (edgeSubdivisionStartEmbedding ℓ hpos next P hpairLength σ a) (ℓ a) := by
  refine ⟨hpos a, ?_, ?_⟩
  · change (((P.edgeSubdivisionPairing ℓ hpairLength σ).faceOrientation
        (edgeSubdivisionNext ℓ hpos next)).boundaryStep^[ℓ a])
        ((P.edgeSubdivisionPairing ℓ hpairLength σ).startFlagEquiv
          (edgeSubdivisionNext ℓ hpos next) (edgeSubdivisionFirst ℓ hpos a)) ∈ _
    rw [edgeSubdivision_boundary_iterate, edgeSubdivisionNext_iterate_length]
    exact ⟨next a, rfl⟩
  · intro i hi hil
    change (((P.edgeSubdivisionPairing ℓ hpairLength σ).faceOrientation
        (edgeSubdivisionNext ℓ hpos next)).boundaryStep^[i])
        ((P.edgeSubdivisionPairing ℓ hpairLength σ).startFlagEquiv
          (edgeSubdivisionNext ℓ hpos next) (edgeSubdivisionFirst ℓ hpos a)) ∉ _
    rw [edgeSubdivision_boundary_iterate, edgeSubdivisionNext_iterate_lt ℓ hpos next a i hil,
      edgeSubdivisionStart_range]
    exact Nat.ne_of_gt hi

theorem edgeSubdivision_boundary_nextHit (a : α) :
    NextHit ((P.edgeSubdivisionPairing ℓ hpairLength σ).faceOrientation
        (edgeSubdivisionNext ℓ hpos next)).boundaryStep
      (Set.range (edgeSubdivisionStartEmbedding ℓ hpos next P hpairLength σ))
      (edgeSubdivisionStartEmbedding ℓ hpos next P hpairLength σ a)
      (edgeSubdivisionStartEmbedding ℓ hpos next P hpairLength σ (next a)) := by
  have h := (edgeSubdivision_boundary_firstReturn ℓ hpos next P hpairLength σ a).nextHit
  change NextHit _ _ _
    ((((P.edgeSubdivisionPairing ℓ hpairLength σ).faceOrientation
        (edgeSubdivisionNext ℓ hpos next)).boundaryStep^[ℓ a])
      ((P.edgeSubdivisionPairing ℓ hpairLength σ).startFlagEquiv
        (edgeSubdivisionNext ℓ hpos next) (edgeSubdivisionFirst ℓ hpos a))) at h
  rwa [edgeSubdivision_boundary_iterate, edgeSubdivisionNext_iterate_length] at h

end

section FiniteGraph

variable {α : Type} [Fintype α] (P : SignedPairing α) (ℓ : α → ℕ)
    (hpairLength : ∀ a, ℓ (P.partner a) = ℓ a)
    (hpos : ∀ a, 0 < ℓ a) (next : Equiv.Perm α)
    (σ : EdgeSubdivisionSlots ℓ → Bool)
    (hσ : P.EdgeSubdivisionSigns ℓ hpairLength σ)

include hσ in
theorem edgeSubdivision_graph_connected
    (hc : (P.flagMap next).toMultigraph.Connected) :
    ((P.edgeSubdivisionPairing ℓ hpairLength σ).flagMap
      (edgeSubdivisionNext ℓ hpos next)).toMultigraph.Connected := by
  obtain ⟨v⟩ := hc.1
  obtain ⟨f, hf⟩ := Quotient.exists_rep v
  letI : Nonempty (EdgeSubdivisionSlots ℓ × Bool) :=
    ⟨edgeSubdivisionFlagEmbedding ℓ hpos f⟩
  exact ((P.edgeSubdivisionPairing ℓ hpairLength σ).flagMap
      (edgeSubdivisionNext ℓ hpos next)).toMultigraph_connected
    (edgeSubdivision_system_connected ℓ hpos next P hpairLength σ hσ
      ((P.flagMap next).system_connected_of_toMultigraph_connected hc))

end FiniteGraph

end GinibreProducts.Ribbon.SignedPairing
