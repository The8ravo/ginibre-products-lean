import GinibreProducts.Ribbon.FlagMultigraph

/-! # Endpoint embeddings preserve the full retained vertex incidence

The corner and strip moves determine vertices and their incident halfedges.
An injective map intertwining these moves therefore preserves degrees even
when the side move traverses a subdivided path.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

structure CornerStripEmbedding {α β : Type*} (M : FlagMap α) (N : FlagMap β) where
  embedding : α ↪ β
  corner : ∀ f, embedding (M.r1 f) = N.r1 (embedding f)
  strip : ∀ f, embedding (M.r2 f) = N.r2 (embedding f)

namespace CornerStripEmbedding

variable {α β : Type*} {M : FlagMap α} {N : FlagMap β} (e : CornerStripEmbedding M N)

theorem vertex_map {f g : α} (h : M.vertexSetoid f g) :
    N.vertexSetoid (e.embedding f) (e.embedding g) := by
  change Relation.EqvGen (fun a b => M.r1 a = b ∨ M.r2 a = b) f g at h
  induction h with
  | rel f g h =>
    rcases h with rfl | rfl
    · rw [e.corner]
      exact N.vertex_r1 (e.embedding f)
    · rw [e.strip]
      exact N.vertex_r2 (e.embedding f)
  | refl _ => exact N.vertexSetoid.refl _
  | symm _ _ _ ih => exact N.vertexSetoid.symm ih
  | trans _ _ _ _ _ hfg hgh => exact N.vertexSetoid.trans hfg hgh

theorem range_corner_iff (f : β) :
    N.r1 f ∈ Set.range e.embedding ↔ f ∈ Set.range e.embedding := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨M.r1 g, ?_⟩
    rw [e.corner, hg, N.involutive1]
  · rintro ⟨g, rfl⟩
    exact ⟨M.r1 g, e.corner g⟩

theorem range_strip_iff (f : β) :
    N.r2 f ∈ Set.range e.embedding ↔ f ∈ Set.range e.embedding := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨M.r2 g, ?_⟩
    rw [e.strip, hg, N.involutive2]
  · rintro ⟨g, rfl⟩
    exact ⟨M.r2 g, e.strip g⟩

private theorem vertex_lift {x y : β} (h : N.vertexSetoid x y) :
    (x ∈ Set.range e.embedding ↔ y ∈ Set.range e.embedding) ∧
      ∀ f g, e.embedding f = x → e.embedding g = y → M.vertexSetoid f g := by
  change Relation.EqvGen (fun a b => N.r1 a = b ∨ N.r2 a = b) x y at h
  induction h with
  | rel x y h =>
    rcases h with rfl | rfl
    · refine ⟨(e.range_corner_iff x).symm, ?_⟩
      intro f g hf hg
      have hfg : M.r1 f = g := e.embedding.injective
        ((e.corner f).trans ((congrArg N.r1 hf).trans hg.symm))
      rw [← hfg]
      exact M.vertex_r1 f
    · refine ⟨(e.range_strip_iff x).symm, ?_⟩
      intro f g hf hg
      have hfg : M.r2 f = g := e.embedding.injective
        ((e.strip f).trans ((congrArg N.r2 hf).trans hg.symm))
      rw [← hfg]
      exact M.vertex_r2 f
  | refl x =>
    refine ⟨Iff.rfl, ?_⟩
    intro f g hf hg
    have hfg := e.embedding.injective (hf.trans hg.symm)
    rw [hfg]
  | symm x y _ ih =>
    exact ⟨ih.1.symm, fun f g hf hg => M.vertexSetoid.symm (ih.2 g f hg hf)⟩
  | trans x y z _ _ hxy hyz =>
    refine ⟨hxy.1.trans hyz.1, ?_⟩
    intro f g hf hg
    obtain ⟨k, hk⟩ := hxy.1.mp (show x ∈ Set.range e.embedding from ⟨f, hf⟩)
    exact M.vertexSetoid.trans (hxy.2 f k hf hk) (hyz.2 k g hk hg)

theorem vertex_range_iff {x y : β} (h : N.vertexSetoid x y) :
    x ∈ Set.range e.embedding ↔ y ∈ Set.range e.embedding := (e.vertex_lift h).1

theorem vertex_reflect {f g : α} (h : N.vertexSetoid (e.embedding f) (e.embedding g)) :
    M.vertexSetoid f g := (e.vertex_lift h).2 f g rfl rfl

theorem vertex_iff (f g : α) :
    M.vertexSetoid f g ↔ N.vertexSetoid (e.embedding f) (e.embedding g) :=
  ⟨e.vertex_map, e.vertex_reflect⟩

def vertexEmbedding : M.Vertex ↪ N.Vertex :=
  ⟨Quotient.lift (fun f => Quotient.mk N.vertexSetoid (e.embedding f))
    (fun _ _ h => Quotient.sound (e.vertex_map h)), by
    intro v w h
    induction v using Quotient.inductionOn with
    | h f =>
      induction w using Quotient.inductionOn with
      | h g => exact Quotient.sound (e.vertex_reflect (Quotient.exact h))⟩

def halfedgeEmbedding : M.Halfedge ↪ N.Halfedge :=
  ⟨Quotient.lift (fun f => Quotient.mk N.halfedgeSetoid (e.embedding f))
    (by
      intro f g h
      apply Quotient.sound
      rcases h with h | h
      · exact Or.inl (congrArg e.embedding h)
      · exact Or.inr ((e.strip f).symm.trans (congrArg e.embedding h))), by
    intro d q h
    induction d using Quotient.inductionOn with
    | h f =>
      induction q using Quotient.inductionOn with
      | h g =>
        apply Quotient.sound
        rcases Quotient.exact h with h | h
        · exact Or.inl (e.embedding.injective h)
        · exact Or.inr (e.embedding.injective ((e.strip f).trans h))⟩

@[simp] theorem vertexEmbedding_mk (f : α) :
    e.vertexEmbedding (Quotient.mk M.vertexSetoid f) =
      Quotient.mk N.vertexSetoid (e.embedding f) := rfl

@[simp] theorem halfedgeEmbedding_mk (f : α) :
    e.halfedgeEmbedding (Quotient.mk M.halfedgeSetoid f) =
      Quotient.mk N.halfedgeSetoid (e.embedding f) := rfl

theorem vertex_incidence (d : M.Halfedge) :
    N.halfedgeVertex (e.halfedgeEmbedding d) = e.vertexEmbedding (M.halfedgeVertex d) := by
  induction d using Quotient.inductionOn with
  | h f => rfl

end CornerStripEmbedding

namespace CornerStripEmbedding

variable {α β : Type} [Fintype α] [Fintype β]
    {M : FlagMap α} {N : FlagMap β} (e : CornerStripEmbedding M N)

/-- Every incident halfedge of the retained original vertex is represented,
including the two distinct incidences contributed by a loop. -/
theorem degree_mk_eq (f : α) :
    M.toMultigraph.degree (Quotient.mk M.vertexSetoid f) =
      N.toMultigraph.degree (Quotient.mk N.vertexSetoid (e.embedding f)) := by
  classical
  unfold FiniteMultigraph.degree
  apply Finset.card_bij (fun d _ => e.halfedgeEmbedding d)
  · intro d hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change N.halfedgeVertex (e.halfedgeEmbedding d) = _
    have hv : M.halfedgeVertex d = Quotient.mk M.vertexSetoid f :=
      (Finset.mem_filter.mp hd).2
    rw [e.vertex_incidence, hv]
    rfl
  · intro d _ q _ h
    exact e.halfedgeEmbedding.injective h
  · intro d hd
    induction d using Quotient.inductionOn with
    | h g =>
      have hv : (Quotient.mk N.vertexSetoid g : N.Vertex) =
          Quotient.mk N.vertexSetoid (e.embedding f) := (Finset.mem_filter.mp hd).2
      have hrel : N.vertexSetoid (e.embedding f) g := N.vertexSetoid.symm (Quotient.exact hv)
      obtain ⟨k, hk⟩ := (e.vertex_range_iff hrel).mp
        (show e.embedding f ∈ Set.range e.embedding from ⟨f, rfl⟩)
      have hN : N.vertexSetoid (e.embedding k) (e.embedding f) := by
        apply Quotient.exact
        simpa only [hk] using hv
      refine ⟨Quotient.mk M.halfedgeSetoid k,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.sound (e.vertex_reflect hN)⟩, ?_⟩
      exact congrArg (fun x => Quotient.mk N.halfedgeSetoid x) hk

end CornerStripEmbedding

end GinibreProducts.Ribbon
