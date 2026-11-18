import GinibreProducts.Ribbon.EdgeSubdivision
import GinibreProducts.Ribbon.FlagSuppressionGraph
import GinibreProducts.Ribbon.CornerStripEmbedding
import GinibreProducts.Ribbon.PruningTransport

/-! # Actual retained vertices and internal degree-two vertices of a subdivision -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FlagMap

noncomputable section

variable {α : Type*} (M : FlagMap α)

def SuppressionSquare (c f : α) : Prop :=
  f = c ∨ f = M.r1 c ∨ f = M.r2 c ∨ f = M.r1 (M.r2 c)

theorem suppressionSquare_r1 (c f : α) (hf : M.SuppressionSquare c f) :
    M.SuppressionSquare c (M.r1 f) := by
  have hinv (x : α) : M.r1 (M.r1 x) = x := M.involutive1 x
  rcases hf with rfl | rfl | rfl | rfl <;> simp [SuppressionSquare, hinv]

theorem suppressionSquare_r2 (c : α) (hc : M.r1 (M.r2 c) = M.r2 (M.r1 c))
    (f : α) (hf : M.SuppressionSquare c f) : M.SuppressionSquare c (M.r2 f) := by
  have hinv (x : α) : M.r2 (M.r2 x) = x := M.involutive2 x
  rcases hf with rfl | rfl | rfl | rfl <;> simp [SuppressionSquare, hc, hinv]

theorem suppressionSquare_iff_vertex (c : α)
    (hc : M.r1 (M.r2 c) = M.r2 (M.r1 c)) (f : α) :
    M.SuppressionSquare c f ↔ M.vertexSetoid c f := by
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact M.vertexSetoid.refl _
    · exact M.vertex_r1 c
    · exact M.vertex_r2 c
    · exact M.vertexSetoid.trans (M.vertex_r2 c) (M.vertex_r1 (M.r2 c))
  · intro h
    have hs : Setoid.ker (M.SuppressionSquare c) c f := by
      refine Setoid.eqvGen_le ?_ h
      rintro x y (rfl | rfl) <;> apply propext
      · exact ⟨M.suppressionSquare_r1 c x, fun hx => by
          simpa only [M.involutive1 x] using M.suppressionSquare_r1 _ _ hx⟩
      · exact ⟨M.suppressionSquare_r2 c hc x, fun hx => by
          simpa only [M.involutive2 x] using M.suppressionSquare_r2 _ hc _ hx⟩
    exact (Iff.of_eq hs).mp (Or.inl rfl)

theorem suppressionSquare_iff_mk (c : α)
    (hc : M.r1 (M.r2 c) = M.r2 (M.r1 c)) (f : α) :
    M.SuppressionSquare c f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = Quotient.mk M.vertexSetoid c := by
  rw [M.suppressionSquare_iff_vertex c hc f]
  exact ⟨fun h => (Quotient.sound h).symm, fun h => M.vertexSetoid.symm (Quotient.exact h)⟩

/-- Four different original side occurrences make every opposite flag
external to the square. -/
theorem suppressionSquare_external_of_label {β : Type*} (label : α → β)
    (h0 : ∀ f, label (M.r0 f) = label f) (c : α)
    (hinj : ∀ f, M.SuppressionSquare c f → ∀ g, M.SuppressionSquare c g →
      label f = label g → f = g) :
    ∀ f, M.SuppressionSquare c f → ¬ M.SuppressionSquare c (M.r0 f) := by
  intro f hf hg
  exact M.free0 f (hinj (M.r0 f) hg f hf (h0 f))

end

section Finite

variable {α : Type} (M : FlagMap α) [Fintype α]
    (c : α) (hc : M.r1 (M.r2 c) = M.r2 (M.r1 c)) (hs : M.r1 c ≠ M.r2 c)
    (he : ∀ f, M.SuppressionSquare c f → ¬ M.SuppressionSquare c (M.r0 f))

/-- The same square supplies the literal incidence splice, with its two
distinct incident halfedges and actual external ports. -/
noncomputable def squareSuppressionIncidence : FiniteMultigraph.SuppressionData M.toMultigraph where
  center := Quotient.mk M.vertexSetoid c
  left := Quotient.mk M.halfedgeSetoid c
  right := Quotient.mk M.halfedgeSetoid (M.r1 c)
  distinct h := by
    rcases (M.halfedge_mk_eq_iff c (M.r1 c)).mp h with h | h
    · exact M.free1 c h.symm
    · exact hs h.symm
  incident d := by
    induction d using Quotient.inductionOn with
    | h f =>
      constructor
      · intro hv
        have hf := (M.suppressionSquare_iff_mk c hc f).mpr hv
        rcases hf with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl (Quotient.sound (Or.inr (M.involutive2 c)))
        · exact Or.inr (Quotient.sound (Or.inr (by rw [hc, M.involutive2])))
      · rintro (h | h)
        · rw [h]
          rfl
        · rw [h]
          exact (Quotient.sound (M.vertex_r1 c)).symm
  left_external h := he c (Or.inl rfl) ((M.suppressionSquare_iff_mk c hc (M.r0 c)).mpr h)
  right_external h := he (M.r1 c) (Or.inr (Or.inl rfl))
    ((M.suppressionSquare_iff_mk c hc (M.r0 (M.r1 c))).mpr h)

include hc hs he in
theorem squareSuppression_degree :
    M.toMultigraph.degree (Quotient.mk M.vertexSetoid c) = 2 := by
  classical
  let E := M.squareSuppressionIncidence c hc hs he
  unfold FiniteMultigraph.degree
  rw [← Fintype.card_subtype]
  exact M.toMultigraph.card_incident_eq_two E.center E.left E.right E.distinct E.incident

end Finite

end GinibreProducts.Ribbon.FlagMap

namespace GinibreProducts.Ribbon.SignedPairing

noncomputable section

variable {α : Type*}

/-- A commuting corner-strip square on four different original side
occurrences is a nonisolated actual degree-two vertex. -/
theorem endSquare_side_injective (P : SignedPairing α) (next : Equiv.Perm α) (c : P.Flag)
    (hcomm : (P.flagMap next).r1 ((P.flagMap next).r2 c) =
      (P.flagMap next).r2 ((P.flagMap next).r1 c))
    (hturn : c.1 ≠ ((P.flagMap next).r1 c).1)
    (hcross : P.partner c.1 ≠ ((P.flagMap next).r1 c).1) :
    ∀ f, (P.flagMap next).SuppressionSquare c f →
      ∀ g, (P.flagMap next).SuppressionSquare c g → f.1 = g.1 → f = g := by
  let M := P.flagMap next
  have hs2 : (M.r2 c).1 = P.partner c.1 := rfl
  have hs3 : (M.r1 (M.r2 c)).1 = P.partner (M.r1 c).1 := congrArg Prod.fst hcomm
  have h01 : c.1 ≠ (M.r1 c).1 := hturn
  have h02 : c.1 ≠ (M.r2 c).1 := fun h => P.free c.1 (h.trans hs2).symm
  have h03 : c.1 ≠ (M.r1 (M.r2 c)).1 := by
    intro h
    have hh := congrArg P.partner (h.trans hs3)
    rw [P.involutive] at hh
    exact hcross hh
  have h12 : (M.r1 c).1 ≠ (M.r2 c).1 := fun h => hcross (h.trans hs2).symm
  have h13 : (M.r1 c).1 ≠ (M.r1 (M.r2 c)).1 :=
    fun h => P.free (M.r1 c).1 (h.trans hs3).symm
  have h23 : (M.r2 c).1 ≠ (M.r1 (M.r2 c)).1 := by
    intro h
    exact hturn (P.partner.injective (hs2.symm.trans (h.trans hs3)))
  intro f hf g hg hfg
  rcases hf with rfl | rfl | rfl | rfl <;>
    rcases hg with rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | exact False.elim (h01 hfg)
    | exact False.elim (h01 hfg.symm)
    | exact False.elim (h02 hfg)
    | exact False.elim (h02 hfg.symm)
    | exact False.elim (h03 hfg)
    | exact False.elim (h03 hfg.symm)
    | exact False.elim (h12 hfg)
    | exact False.elim (h12 hfg.symm)
    | exact False.elim (h13 hfg)
    | exact False.elim (h13 hfg.symm)
    | exact False.elim (h23 hfg)
    | exact False.elim (h23 hfg.symm)

variable (P : SignedPairing α) (ℓ : α → ℕ)
    (hpairLength : ∀ a, ℓ (P.partner a) = ℓ a)
    (hpos : ∀ a, 0 < ℓ a) (next : Equiv.Perm α)
    (σ : EdgeSubdivisionSlots ℓ → Bool)
    (hσ : P.EdgeSubdivisionSigns ℓ hpairLength σ)

def edgeSubdivisionMap : FlagMap (EdgeSubdivisionSlots ℓ × Bool) :=
  (P.edgeSubdivisionPairing ℓ hpairLength σ).flagMap (edgeSubdivisionNext ℓ hpos next)

/-- The expanded ribbon with the literal face orientation of its subdivision word. -/
def edgeSubdivisionRibbon {α : Type} [Fintype α] (P : SignedPairing α) (ℓ : α → ℕ)
    (hpairLength : ∀ a, ℓ (P.partner a) = ℓ a)
    (hpos : ∀ a, 0 < ℓ a) (next : Equiv.Perm α)
    (σ : EdgeSubdivisionSlots ℓ → Bool) : FiniteOrientedRibbon :=
  FiniteOrientedRibbon.ofMap
    (P.edgeSubdivisionMap ℓ hpairLength hpos next σ)
    ((P.edgeSubdivisionPairing ℓ hpairLength σ).faceOrientation
      (edgeSubdivisionNext ℓ hpos next))

def edgeSubdivisionCornerStripEmbedding : CornerStripEmbedding (P.flagMap next)
    (P.edgeSubdivisionMap ℓ hpairLength hpos next σ) where
  embedding := edgeSubdivisionFlagEmbedding ℓ hpos
  corner := P.edgeSubdivisionFlagEmbedding_corner ℓ hpairLength hpos next σ
  strip := P.edgeSubdivisionFlagEmbedding_strip ℓ hpairLength hpos σ hσ

theorem edgeSubdivisionNext_symm_interior (a : α) (i : Fin (ℓ a)) (hi : 0 < i.val) :
    (edgeSubdivisionNext ℓ hpos next).symm ⟨a, i⟩ =
      ⟨a, ⟨i.val - 1, by have := i.isLt; omega⟩⟩ := by
  let j : Fin (ℓ a) := ⟨i.val - 1, by have := i.isLt; omega⟩
  have hj : j.val + 1 < ℓ a := by have := i.isLt; change i.val - 1 + 1 < ℓ a; omega
  apply (edgeSubdivisionNext ℓ hpos next).injective
  rw [Equiv.apply_symm_apply, edgeSubdivisionNext_interior ℓ hpos next a j hj]
  apply edgeSubdivisionSlot_ext
  · rfl
  · change i.val = i.val - 1 + 1
    omega

include hσ in
theorem edgeSubdivision_internal_commute (a : α) (i : Fin (ℓ a))
    (hi : i.val + 1 < ℓ a) :
    (P.edgeSubdivisionMap ℓ hpairLength hpos next σ).r1
        ((P.edgeSubdivisionMap ℓ hpairLength hpos next σ).r2 (⟨a, i⟩, true)) =
      (P.edgeSubdivisionMap ℓ hpairLength hpos next σ).r2
        ((P.edgeSubdivisionMap ℓ hpairLength hpos next σ).r1 (⟨a, i⟩, true)) := by
  let M := P.edgeSubdivisionMap ℓ hpairLength hpos next σ
  let R := P.edgeSubdivisionPairing ℓ hpairLength σ
  let s : EdgeSubdivisionSlots ℓ := ⟨a, i⟩
  let t : EdgeSubdivisionSlots ℓ := ⟨a, ⟨i.val + 1, hi⟩⟩
  let m0 := P.edgeSubdivisionMate ℓ hpairLength s
  let m1 := P.edgeSubdivisionMate ℓ hpairLength t
  have hturn : M.r1 (s, true) = (t, false) := by
    change (edgeSubdivisionNext ℓ hpos next s, false) = (t, false)
    rw [edgeSubdivisionNext_interior ℓ hpos next a i hi]
  change M.r1 (R.across (s, true)) = R.across (M.r1 (s, true))
  rw [P.edgeSubdivisionPairing_across ℓ hpairLength σ hσ s true, hturn,
    P.edgeSubdivisionPairing_across ℓ hpairLength σ hσ t false]
  cases hd : P.edgeHolonomy a with
  | false =>
      simp only [Bool.xor_false]
      change (edgeSubdivisionNext ℓ hpos next m0, false) = (m1, false)
      have hv0 : m0.2.val = i.val := by simp [m0, s, edgeSubdivisionMate_val, hd]
      have hv1 : m1.2.val = i.val + 1 := by simp [m1, t, edgeSubdivisionMate_val, hd]
      have hb : m0.2.val + 1 < ℓ m0.1 := by
        rw [hv0]
        change i.val + 1 < ℓ (P.partner a)
        rw [hpairLength a]
        exact hi
      rw [edgeSubdivisionNext_interior ℓ hpos next m0.1 m0.2 hb]
      apply Prod.ext
      · apply edgeSubdivisionSlot_ext
        · rfl
        · change m0.2.val + 1 = m1.2.val
          rw [hv0, hv1]
      · rfl
  | true =>
      simp only [Bool.xor_true, Bool.not_true, Bool.not_false]
      change ((edgeSubdivisionNext ℓ hpos next).symm m0, true) = (m1, true)
      have hv0 : m0.2.val = ℓ a - 1 - i.val := by simp [m0, s, edgeSubdivisionMate_val, hd]
      have hv1 : m1.2.val = ℓ a - 1 - (i.val + 1) := by
        simp [m1, t, edgeSubdivisionMate_val, hd]
      have hb : 0 < m0.2.val := by rw [hv0]; omega
      rw [edgeSubdivisionNext_symm_interior ℓ hpos next m0.1 m0.2 hb]
      apply Prod.ext
      · apply edgeSubdivisionSlot_ext
        · rfl
        · change m0.2.val - 1 = m1.2.val
          rw [hv0, hv1]
          omega
      · rfl

end

noncomputable section Finite

variable {γ : Type} [Fintype γ]

theorem endSquare_degree (R : SignedPairing γ) (p : Equiv.Perm γ) (c : R.Flag)
    (hc : (R.flagMap p).r1 ((R.flagMap p).r2 c) =
      (R.flagMap p).r2 ((R.flagMap p).r1 c))
    (ht : c.1 ≠ ((R.flagMap p).r1 c).1)
    (hp : R.partner c.1 ≠ ((R.flagMap p).r1 c).1) :
    (R.flagMap p).toMultigraph.degree (Quotient.mk (R.flagMap p).vertexSetoid c) = 2 :=
  (R.flagMap p).squareSuppression_degree c hc
    (fun h => hp (congrArg Prod.fst h).symm)
    ((R.flagMap p).suppressionSquare_external_of_label Prod.fst (fun _ => rfl) c
      (R.endSquare_side_injective p c hc ht hp))

variable {β : Type} [Fintype β] (P : SignedPairing β) (ℓ : β → ℕ)
    (hpairLength : ∀ a, ℓ (P.partner a) = ℓ a)
    (hpos : ∀ a, 0 < ℓ a) (next : Equiv.Perm β)
    (σ : EdgeSubdivisionSlots ℓ → Bool)
    (hσ : P.EdgeSubdivisionSigns ℓ hpairLength σ)

include hσ in
/-- The original degree is retained at its literal core endpoint flags. -/
theorem edgeSubdivision_endpoint_degree (f : P.Flag) :
    (P.flagMap next).toMultigraph.degree (Quotient.mk (P.flagMap next).vertexSetoid f) =
      (P.edgeSubdivisionMap ℓ hpairLength hpos next σ).toMultigraph.degree
        (Quotient.mk (P.edgeSubdivisionMap ℓ hpairLength hpos next σ).vertexSetoid
          (edgeSubdivisionFlagEmbedding ℓ hpos f)) :=
  (P.edgeSubdivisionCornerStripEmbedding ℓ hpairLength hpos next σ hσ).degree_mk_eq f

include hσ in
theorem edgeSubdivision_internal_degree (a : β) (i : Fin (ℓ a))
    (hi : i.val + 1 < ℓ a) :
    (P.edgeSubdivisionMap ℓ hpairLength hpos next σ).toMultigraph.degree
      (Quotient.mk (P.edgeSubdivisionMap ℓ hpairLength hpos next σ).vertexSetoid
        (⟨a, i⟩, true)) = 2 := by
  apply (P.edgeSubdivisionPairing ℓ hpairLength σ).endSquare_degree
    (edgeSubdivisionNext ℓ hpos next) (⟨a, i⟩, true)
    (P.edgeSubdivision_internal_commute ℓ hpairLength hpos next σ hσ a i hi)
  · change (⟨a, i⟩ : EdgeSubdivisionSlots ℓ) ≠
      edgeSubdivisionNext ℓ hpos next ⟨a, i⟩
    rw [edgeSubdivisionNext_interior ℓ hpos next a i hi]
    intro h
    have hv := congrArg (fun s : EdgeSubdivisionSlots ℓ => s.2.val) h
    change i.val = i.val + 1 at hv
    omega
  · change P.edgeSubdivisionMate ℓ hpairLength ⟨a, i⟩ ≠
      edgeSubdivisionNext ℓ hpos next ⟨a, i⟩
    rw [edgeSubdivisionNext_interior ℓ hpos next a i hi]
    intro h
    exact P.free a (congrArg Sigma.fst h)

omit [Fintype β] in
/-- The endpoint carrier records the two different ends of each core side. -/
theorem edgeSubdivision_endpoint_range (s : EdgeSubdivisionSlots ℓ) (b : Bool) :
    (s, b) ∈ Set.range (edgeSubdivisionFlagEmbedding ℓ hpos) ↔
      (b = false ∧ s.2.val = 0) ∨ (b = true ∧ s.2.val = ℓ s.1 - 1) := by
  constructor
  · rintro ⟨⟨a, c⟩, h⟩
    cases c
    · have hb : false = (s, b).2 := congrArg Prod.snd h
      have hs : edgeSubdivisionFirst ℓ hpos a = s := congrArg Prod.fst h
      left
      refine ⟨hb.symm, ?_⟩
      exact (congrArg (fun t : EdgeSubdivisionSlots ℓ => t.2.val) hs).symm
    · have hb : true = (s, b).2 := congrArg Prod.snd h
      have hs : edgeSubdivisionLast ℓ hpos a = s := congrArg Prod.fst h
      right
      refine ⟨hb.symm, ?_⟩
      have ha : a = s.1 := congrArg Sigma.fst hs
      have hv := congrArg (fun t : EdgeSubdivisionSlots ℓ => t.2.val) hs
      change ℓ a - 1 = s.2.val at hv
      simpa only [ha] using hv.symm
  · rintro (⟨rfl, hv⟩ | ⟨rfl, hv⟩)
    · refine ⟨(s.1, false), ?_⟩
      apply Prod.ext
      · apply edgeSubdivisionSlot_ext
        · rfl
        · exact hv.symm
      · rfl
    · refine ⟨(s.1, true), ?_⟩
      apply Prod.ext
      · apply edgeSubdivisionSlot_ext
        · rfl
        · exact hv.symm
      · rfl

include hσ in
/-- Every flag outside the literal endpoint carrier has degree two. -/
theorem edgeSubdivision_degree_of_not_endpoint (f : EdgeSubdivisionSlots ℓ × Bool)
    (hf : f ∉ Set.range (edgeSubdivisionFlagEmbedding ℓ hpos)) :
    (P.edgeSubdivisionMap ℓ hpairLength hpos next σ).toMultigraph.degree
      (Quotient.mk (P.edgeSubdivisionMap ℓ hpairLength hpos next σ).vertexSetoid f) = 2 := by
  let M := P.edgeSubdivisionMap ℓ hpairLength hpos next σ
  rcases f with ⟨⟨a, i⟩, b⟩
  cases b
  · have hi : 0 < i.val := Nat.pos_of_ne_zero (fun hz =>
      hf ((edgeSubdivision_endpoint_range ℓ hpos ⟨a, i⟩ false).2 (.inl ⟨rfl, hz⟩)))
    have he := Quotient.sound (M.vertex_r1 (⟨a, i⟩, false))
    change (Quotient.mk M.vertexSetoid (⟨a, i⟩, false) : M.Vertex) =
      Quotient.mk M.vertexSetoid ((edgeSubdivisionNext ℓ hpos next).symm ⟨a, i⟩, true) at he
    rw [edgeSubdivisionNext_symm_interior ℓ hpos next a i hi] at he
    change M.toMultigraph.degree (Quotient.mk M.vertexSetoid (⟨a, i⟩, false)) = 2
    rw [he]
    exact P.edgeSubdivision_internal_degree ℓ hpairLength hpos next σ hσ a _
      (by have := i.isLt; change i.val - 1 + 1 < ℓ a; omega)
  · have hn : i.val ≠ ℓ a - 1 := fun hz =>
      hf ((edgeSubdivision_endpoint_range ℓ hpos ⟨a, i⟩ true).2 (.inr ⟨rfl, hz⟩))
    exact P.edgeSubdivision_internal_degree ℓ hpairLength hpos next σ hσ a i
      (by have := i.isLt; omega)

end Finite

end GinibreProducts.Ribbon.SignedPairing
