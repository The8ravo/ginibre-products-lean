import GinibreProducts.Ribbon.FlagLeafPredicates
import GinibreProducts.Ribbon.IncidenceEquiv

/-! The incidence graph of an actual ribbon leaf deletion.  The vertex
bijection is induced by inclusion of surviving flags; the removed outside
halfedge is bypassed in its old vertex orbit by the new corner involution. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FlagMap.LocalLeafData

variable {α : Type*} {M : FlagMap α} (D : M.LocalLeafData)

theorem old_vertex_of_new_vertex {f g : D.Alive}
    (h : D.map.vertexSetoid f g) : M.vertexSetoid f.val g.val := by
  have hraw (f : D.Alive) : M.vertexSetoid f.val (D.raw1 f.val) := by
    by_cases hx : f.val = D.x
    · rw [hx, D.raw1_x]
      exact M.vertexSetoid.trans (M.vertexSetoid.symm (M.vertex_r1 D.a))
        (M.vertexSetoid.trans (M.vertex_r2 D.a) (M.vertex_r1 D.b))
    · by_cases hy : f.val = D.y
      · rw [hy, D.raw1_y]
        exact M.vertexSetoid.symm
          (M.vertexSetoid.trans (M.vertexSetoid.symm (M.vertex_r1 D.a))
            (M.vertexSetoid.trans (M.vertex_r2 D.a) (M.vertex_r1 D.b)))
      · rw [D.raw1_eq_r1_of_ne f.property hx hy]
        exact M.vertex_r1 f.val
  change Relation.EqvGen
    (fun a b : D.Alive => D.map.r1 a = b ∨ D.map.r2 a = b) f g at h
  induction h with
  | rel f g h =>
      rcases h with rfl | rfl
      · exact hraw f
      · exact M.vertex_r2 f.val
  | refl f => exact M.vertexSetoid.refl _
  | symm f g _ ih => exact M.vertexSetoid.symm ih
  | trans f g h _ _ hfg hgh => exact M.vertexSetoid.trans hfg hgh

private theorem retract_r1_related (f : α)
    (hc : f ≠ D.c) (ht : f ≠ D.tip) :
    D.map.vertexSetoid (D.retract f) (D.retract (M.r1 f)) := by
  by_cases ha : f = D.a
  · subst f
    have he : D.retract D.a = D.retract (M.r1 D.a) := by
      apply Subtype.ext
      rw [D.retract_val_a]
      exact (D.retract_val_of_alive D.x_alive).symm
    simpa only [he] using
      D.map.vertexSetoid.refl (D.retract (M.r1 D.a))
  · by_cases hb : f = D.b
    · subst f
      have he : D.retract D.b = D.retract (M.r1 D.b) := by
        apply Subtype.ext
        rw [D.retract_val_b]
        exact (D.retract_val_of_alive D.y_alive).symm
      simpa only [he] using
        D.map.vertexSetoid.refl (D.retract (M.r1 D.b))
    · by_cases hx : f = D.x
      · subst f
        rw [D.r1_x]
        have he : D.retract D.x = D.retract D.a := by
          apply Subtype.ext
          rw [D.retract_val_a, D.retract_val_of_alive D.x_alive]
        simpa only [he] using D.map.vertexSetoid.refl (D.retract D.a)
      · by_cases hy : f = D.y
        · subst f
          rw [D.r1_y]
          have he : D.retract D.y = D.retract D.b := by
            apply Subtype.ext
            rw [D.retract_val_b, D.retract_val_of_alive D.y_alive]
          simpa only [he] using D.map.vertexSetoid.refl (D.retract D.b)
        · have hf : ¬ D.removed f := by
            rintro (h | h | h | h)
            · exact hc h
            · exact ht h
            · exact ha h
            · exact hb h
          have hr : ¬ D.removed (M.r1 f) := by
            rw [← D.raw1_eq_r1_of_ne hf hx hy]
            exact fun h => hf ((D.removed_raw1_iff f).mp h)
          have he₁ : D.retract f = (⟨f, hf⟩ : D.Alive) :=
            Subtype.ext (D.retract_val_of_alive hf)
          have he₂ : D.retract (M.r1 f) = D.map.r1 ⟨f, hf⟩ := by
            apply Subtype.ext
            change (D.retract (M.r1 f)).val = D.raw1 f
            rw [D.retract_val_of_alive hr, D.raw1_eq_r1_of_ne hf hx hy]
          rw [he₁, he₂]
          exact D.map.vertex_r1 ⟨f, hf⟩

private theorem retract_r2_related (f : α)
    (hc : f ≠ D.c) (ht : f ≠ D.tip) :
    D.map.vertexSetoid (D.retract f) (D.retract (M.r2 f)) := by
  have hxy : D.map.vertexSetoid (D.retract D.a) (D.retract D.b) := by
    have he₁ : D.retract D.a = (⟨D.x, D.x_alive⟩ : D.Alive) :=
      Subtype.ext D.retract_val_a
    have he₂ : D.retract D.b = D.map.r1 ⟨D.x, D.x_alive⟩ := by
      apply Subtype.ext
      change (D.retract D.b).val = D.raw1 D.x
      rw [D.retract_val_b, D.raw1_x]
    rw [he₁, he₂]
    exact D.map.vertex_r1 ⟨D.x, D.x_alive⟩
  by_cases ha : f = D.a
  · subst f
    exact hxy
  · by_cases hb : f = D.b
    · subst f
      rw [D.r2_b]
      exact D.map.vertexSetoid.symm hxy
    · have hf : ¬ D.removed f := by
        rintro (h | h | h | h)
        · exact hc h
        · exact ht h
        · exact ha h
        · exact hb h
      have hr : ¬ D.removed (M.r2 f) :=
        fun h => hf ((D.removed_r2_iff f).mp h)
      have he₁ : D.retract f = (⟨f, hf⟩ : D.Alive) :=
        Subtype.ext (D.retract_val_of_alive hf)
      have he₂ : D.retract (M.r2 f) = D.map.r2 ⟨f, hf⟩ :=
        Subtype.ext (D.retract_val_of_alive hr)
      rw [he₁, he₂]
      exact D.map.vertex_r2 ⟨f, hf⟩

theorem new_vertex_of_old_vertex {f g : D.Alive}
    (h : M.vertexSetoid f.val g.val) : D.map.vertexSetoid f g := by
  have aux : ∀ {a b : α}, M.vertexSetoid a b →
      ∀ (ha : ¬ D.tipFlags a),
        D.map.vertexSetoid (D.retract a) (D.retract b) := by
    intro a b hab
    change Relation.EqvGen
      (fun x y => M.r1 x = y ∨ M.r2 x = y) a b at hab
    induction hab with
    | rel a b hab =>
        intro ha
        rcases hab with rfl | rfl
        · exact D.retract_r1_related a (fun h => ha (Or.inl h))
            (fun h => ha (Or.inr h))
        · exact D.retract_r2_related a (fun h => ha (Or.inl h))
            (fun h => ha (Or.inr h))
    | refl a =>
        intro _
        exact D.map.vertexSetoid.refl _
    | symm a b hab ih =>
        intro hb
        have ha : ¬ D.tipFlags a :=
          fun ha => hb ((D.tipFlags_iff_of_vertexSetoid hab).mp ha)
        exact D.map.vertexSetoid.symm (ih ha)
    | trans a b c hab hbc ihab ihbc =>
        intro ha
        have hb : ¬ D.tipFlags b :=
          fun hb => ha ((D.tipFlags_iff_of_vertexSetoid hab).mpr hb)
        exact D.map.vertexSetoid.trans (ihab ha) (ihbc hb)
  have hf : ¬ D.tipFlags f.val := by
    rintro (h | h)
    · exact f.property (Or.inl h)
    · exact f.property (Or.inr (Or.inl h))
  have hh := aux h hf
  simpa only [D.retract_alive] using hh

theorem vertex_relation_iff (f g : D.Alive) :
    D.map.vertexSetoid f g ↔ M.vertexSetoid f.val g.val :=
  ⟨D.old_vertex_of_new_vertex, D.new_vertex_of_old_vertex⟩

theorem halfedge_relation_iff (f g : D.Alive) :
    D.map.halfedgeSetoid f g ↔ M.halfedgeSetoid f.val g.val := by
  change (f = g ∨ D.map.r2 f = g) ↔
    (f.val = g.val ∨ M.r2 f.val = g.val)
  constructor
  · rintro (h | h)
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  · rintro (h | h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

theorem old_vertex_retract {f : α} (hf : ¬ D.tipFlags f) :
    M.vertexSetoid f (D.retract f).val := by
  by_cases ha : f = D.a
  · subst f
    rw [D.retract_val_a]
    exact M.vertex_r1 D.a
  · by_cases hb : f = D.b
    · subst f
      rw [D.retract_val_b]
      exact M.vertex_r1 D.b
    · have halive : ¬ D.removed f := by
        rintro (h | h | h | h)
        · exact hf (Or.inl h)
        · exact hf (Or.inr h)
        · exact ha h
        · exact hb h
      rw [D.retract_val_of_alive halive]

/-- Inclusion of flags defines the surviving old vertex without choosing
an incidence or deleting the removed outside halfedge from its orbit. -/
noncomputable def survivingVertex : D.map.Vertex →
    {v : M.Vertex // v ≠ Quotient.mk M.vertexSetoid D.c} :=
  Quotient.lift
    (fun f : D.Alive => ⟨Quotient.mk M.vertexSetoid f.val,
      D.vertex_ne_leaf_of_alive f.property⟩)
    (by
      intro f g h
      apply Subtype.ext
      exact Quotient.sound (D.old_vertex_of_new_vertex h))

theorem survivingVertex_injective : Function.Injective D.survivingVertex := by
  intro v w h
  induction v using Quotient.inductionOn with
  | h f =>
    induction w using Quotient.inductionOn with
    | h g =>
      apply Quotient.sound
      apply D.new_vertex_of_old_vertex
      exact Quotient.exact (congrArg Subtype.val h)

theorem survivingVertex_surjective : Function.Surjective D.survivingVertex := by
  rintro ⟨v, hv⟩
  induction v using Quotient.inductionOn with
  | h f =>
    have hf : ¬ D.tipFlags f :=
      fun h => hv ((D.tipFlags_iff_vertex_eq_leaf f).mp h)
    refine ⟨Quotient.mk D.map.vertexSetoid (D.retract f), ?_⟩
    apply Subtype.ext
    exact (Quotient.sound (D.old_vertex_retract hf)).symm

noncomputable def survivingVertexEquiv :
    D.map.Vertex ≃ {v : M.Vertex // v ≠ Quotient.mk M.vertexSetoid D.c} :=
  Equiv.ofBijective D.survivingVertex
    ⟨D.survivingVertex_injective, D.survivingVertex_surjective⟩

@[simp] theorem survivingVertexEquiv_mk (f : D.Alive) :
    (D.survivingVertexEquiv (Quotient.mk D.map.vertexSetoid f)).val =
      Quotient.mk M.vertexSetoid f.val := rfl

end GinibreProducts.Ribbon.FlagMap.LocalLeafData

namespace GinibreProducts.Ribbon.FlagMap.LocalLeafData

variable {α : Type} {M : FlagMap α} [Fintype α] (D : M.LocalLeafData)

noncomputable local instance : Fintype M.Vertex := M.toMultigraph.vertexFintype
noncomputable local instance : DecidableEq M.Vertex := M.toMultigraph.vertexDecidableEq

/-- The literal old induced graph after removing the leaf vertex. -/
noncomputable def graph : FiniteMultigraph := by
  exact M.toMultigraph.inducedGraph
    (Finset.univ.erase (Quotient.mk M.vertexSetoid D.c))

noncomputable def graphVertexEquiv : D.map.Vertex ≃ D.graph.Vertex := by
  exact D.survivingVertexEquiv.trans
    ((Equiv.refl M.Vertex).subtypeEquiv (by
      intro v
      change (v ≠ Quotient.mk M.vertexSetoid D.c) ↔
        v ∈ Finset.univ.erase (Quotient.mk M.vertexSetoid D.c)
      exact (Finset.mem_erase.trans (and_iff_left (Finset.mem_univ v))).symm))

noncomputable def graphDartEquiv : D.map.Halfedge ≃ D.graph.Dart := by
  exact (Equiv.subtypeQuotientEquivQuotientSubtype
    (fun f : α => ¬ D.removed f)
    (s₁ := M.halfedgeSetoid) (s₂ := D.map.halfedgeSetoid)
    (fun h : M.Halfedge =>
      M.toMultigraph.vertex h ∈
          Finset.univ.erase (Quotient.mk M.vertexSetoid D.c) ∧
      M.toMultigraph.vertex (M.toMultigraph.edgeFlip h) ∈
          Finset.univ.erase (Quotient.mk M.vertexSetoid D.c))
    (fun f => by
      constructor
      · intro hf
        have h := (D.alive_iff_toMultigraph_endpoint_ne_leaf f).mp hf
        exact ⟨Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ _⟩,
          Finset.mem_erase.mpr ⟨h.2, Finset.mem_univ _⟩⟩
      · intro hf
        exact (D.alive_iff_toMultigraph_endpoint_ne_leaf f).mpr
          ⟨(Finset.mem_erase.mp hf.1).1, (Finset.mem_erase.mp hf.2).1⟩)
    (fun f g => D.halfedge_relation_iff f g)).symm

@[simp] theorem graphVertexEquiv_mk (f : D.Alive) :
    (D.graphVertexEquiv (Quotient.mk D.map.vertexSetoid f)).val =
      Quotient.mk M.vertexSetoid f.val := rfl

@[simp] theorem graphDartEquiv_mk (f : D.Alive) :
    (D.graphDartEquiv (Quotient.mk D.map.halfedgeSetoid f)).val =
      Quotient.mk M.halfedgeSetoid f.val := rfl

theorem graphDartEquiv_flip (h : D.map.Halfedge) :
    D.graphDartEquiv (D.map.halfedgeFlip h) =
      D.graph.edgeFlip (D.graphDartEquiv h) := by
  induction h using Quotient.inductionOn with
  | h f =>
      apply Subtype.ext
      rfl

theorem graph_incidence_compat (h : D.map.Halfedge) :
    D.graphVertexEquiv (D.map.halfedgeVertex h) =
      D.graph.vertex (D.graphDartEquiv h) := by
  induction h using Quotient.inductionOn with
  | h f =>
      apply Subtype.ext
      rfl

/-- The actual corner splice induces exactly deletion of the leaf vertex
and its incident edge in the finite incidence graph. -/
noncomputable def graphEquiv :
    FiniteMultigraph.IncidenceEquiv D.map.toMultigraph D.graph where
  vertices := D.graphVertexEquiv
  darts := D.graphDartEquiv
  vertex_commutes := D.graph_incidence_compat
  flip_commutes := D.graphDartEquiv_flip

theorem map_card_vertex_add_one :
    Fintype.card D.map.toMultigraph.Vertex + 1 =
      Fintype.card M.toMultigraph.Vertex := by
  rw [D.graphEquiv.card_vertex_eq]
  change Fintype.card
    (M.toMultigraph.inducedGraph
      (Finset.univ.erase (Quotient.mk M.vertexSetoid D.c))).Vertex + 1 = _
  rw [M.toMultigraph.inducedGraph_vertexCard]
  rw [← Finset.card_univ]
  exact Finset.card_erase_add_one
    (Finset.mem_univ (Quotient.mk M.vertexSetoid D.c))

end GinibreProducts.Ribbon.FlagMap.LocalLeafData
