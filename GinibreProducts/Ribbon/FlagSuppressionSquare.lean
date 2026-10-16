import GinibreProducts.Ribbon.FlagSuppressionGraph

/-! # A literal four-flag square gives an actual degree-two splice -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FlagMap

noncomputable section

variable {α : Type*} (M : FlagMap α)

def SuppressionSquare (c f : α) : Prop :=
  f = c ∨ f = M.r1 c ∨ f = M.r2 c ∨ f = M.r1 (M.r2 c)

theorem suppressionSquare_r1 (c f : α) (hf : M.SuppressionSquare c f) :
    M.SuppressionSquare c (M.r1 f) := by
  rcases hf with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (M.involutive1 c)
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inr (Or.inl (M.involutive1 (M.r2 c))))

theorem suppressionSquare_r2 (c : α) (hc : M.r1 (M.r2 c) = M.r2 (M.r1 c))
    (f : α) (hf : M.SuppressionSquare c f) : M.SuppressionSquare c (M.r2 f) := by
  rcases hf with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr hc.symm))
  · exact Or.inl (M.involutive2 c)
  · exact Or.inr (Or.inl (by rw [hc, M.involutive2]))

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
    have h1 : ∀ x, M.SuppressionSquare c x ↔ M.SuppressionSquare c (M.r1 x) := by
      intro x
      refine ⟨M.suppressionSquare_r1 c x, ?_⟩
      intro hx
      have hh := M.suppressionSquare_r1 c (M.r1 x) hx
      rw [M.involutive1 x] at hh
      exact hh
    have h2 : ∀ x, M.SuppressionSquare c x ↔ M.SuppressionSquare c (M.r2 x) := by
      intro x
      refine ⟨M.suppressionSquare_r2 c hc x, ?_⟩
      intro hx
      have hh := M.suppressionSquare_r2 c hc (M.r2 x) hx
      rw [M.involutive2 x] at hh
      exact hh
    have horbit {x y : α} (hxy : M.vertexSetoid x y) :
        M.SuppressionSquare c x ↔ M.SuppressionSquare c y := by
      change Relation.EqvGen (fun a b => M.r1 a = b ∨ M.r2 a = b) x y at hxy
      induction hxy with
      | rel x y hxy =>
        rcases hxy with rfl | rfl
        · exact h1 x
        · exact h2 x
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ hxy hyz => exact hxy.trans hyz
    exact (horbit h).mp (Or.inl rfl)

theorem suppressionSquare_iff_mk (c : α)
    (hc : M.r1 (M.r2 c) = M.r2 (M.r1 c)) (f : α) :
    M.SuppressionSquare c f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = Quotient.mk M.vertexSetoid c := by
  rw [M.suppressionSquare_iff_vertex c hc f]
  exact ⟨fun h => (Quotient.sound h).symm, fun h => M.vertexSetoid.symm (Quotient.exact h)⟩

private theorem commute_at_r1 (f : α) (h : M.r1 (M.r2 f) = M.r2 (M.r1 f)) :
    M.r1 (M.r2 (M.r1 f)) = M.r2 (M.r1 (M.r1 f)) := by
  rw [← h, M.involutive1, M.involutive1]

private theorem commute_at_r2 (f : α) (h : M.r1 (M.r2 f) = M.r2 (M.r1 f)) :
    M.r1 (M.r2 (M.r2 f)) = M.r2 (M.r1 (M.r2 f)) := by
  rw [M.involutive2, h, M.involutive2]

private theorem separated_at_r1 (f : α)
    (hc : M.r1 (M.r2 f) = M.r2 (M.r1 f)) (hs : M.r1 f ≠ M.r2 f) :
    M.r1 (M.r1 f) ≠ M.r2 (M.r1 f) := by
  intro h
  apply hs
  have hh := congrArg M.r1 h
  rw [← hc, M.involutive1, M.involutive1] at hh
  exact hh

private theorem separated_at_r2 (f : α)
    (hc : M.r1 (M.r2 f) = M.r2 (M.r1 f)) (hs : M.r1 f ≠ M.r2 f) :
    M.r1 (M.r2 f) ≠ M.r2 (M.r2 f) := by
  intro h
  apply hs
  have hh := congrArg M.r2 h
  rw [hc, M.involutive2, M.involutive2] at hh
  exact hh

/-- Four different original side occurrences make every opposite flag
external to the square. -/
theorem suppressionSquare_external_of_label {β : Type*} (label : α → β)
    (h0 : ∀ f, label (M.r0 f) = label f) (c : α)
    (hinj : ∀ f, M.SuppressionSquare c f → ∀ g, M.SuppressionSquare c g →
      label f = label g → f = g) :
    ∀ f, M.SuppressionSquare c f → ¬ M.SuppressionSquare c (M.r0 f) := by
  intro f hf hg
  exact M.free0 f (hinj (M.r0 f) hg f hf (h0 f))

/-- The whole alternating square is removed. Its external opposite flags
are supplied in their actual original positions. -/
def squareSuppressionData (c : α)
    (hc : M.r1 (M.r2 c) = M.r2 (M.r1 c)) (hs : M.r1 c ≠ M.r2 c)
    (he : ∀ f, M.SuppressionSquare c f → ¬ M.SuppressionSquare c (M.r0 f)) :
    M.LocalSuppressionData where
  center := M.SuppressionSquare c
  stable1 f := by
    constructor
    · intro h
      have hh := M.suppressionSquare_r1 c (M.r1 f) h
      rw [M.involutive1 f] at hh
      exact hh
    · exact M.suppressionSquare_r1 c f
  stable2 f := by
    constructor
    · intro h
      have hh := M.suppressionSquare_r2 c hc (M.r2 f) h
      rw [M.involutive2 f] at hh
      exact hh
    · exact M.suppressionSquare_r2 c hc f
  external := he
  commute12 f hf := by
    rcases hf with rfl | rfl | rfl | rfl
    · exact hc
    · exact M.commute_at_r1 c hc
    · exact M.commute_at_r2 c hc
    · exact M.commute_at_r1 (M.r2 c) (M.commute_at_r2 c hc)
  separated12 f hf := by
    rcases hf with rfl | rfl | rfl | rfl
    · exact hs
    · exact M.separated_at_r1 c hc hs
    · exact M.separated_at_r2 c hc hs
    · exact M.separated_at_r1 (M.r2 c) (M.commute_at_r2 c hc)
        (M.separated_at_r2 c hc hs)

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

theorem squareSuppressionIncidence_center (f : α) :
    (M.squareSuppressionData c hc hs he).center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) =
        (M.squareSuppressionIncidence c hc hs he).center :=
  M.suppressionSquare_iff_mk c hc f

include hc hs he in
theorem squareSuppression_degree :
    M.toMultigraph.degree (Quotient.mk M.vertexSetoid c) = 2 := by
  classical
  let E := M.squareSuppressionIncidence c hc hs he
  have hset : (Finset.univ.filter fun d => M.toMultigraph.vertex d = E.center) =
      {E.left, E.right} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    exact E.incident d
  change (Finset.univ.filter fun d => M.toMultigraph.vertex d = E.center).card = 2
  rw [hset]
  simp [E.distinct]

end Finite

end GinibreProducts.Ribbon.FlagMap
