import GinibreProducts.Ribbon.FlagLeafPruning
import GinibreProducts.Ribbon.FlagMultigraph
import GinibreProducts.Ribbon.IncidenceEquiv

set_option autoImplicit false

/-!
# The vertex removed by a ribbon leaf deletion

The two flags at the leaf form one whole old vertex class.  An old flag is
deleted precisely when either endpoint of its old edge lies at this vertex.
These statements use the actual generated vertex relation and do not assume
that distinct surviving vertices carry different numerical labels.
-/


namespace GinibreProducts.Ribbon.FlagMap.LocalLeafData

variable {α : Type*} {M : FlagMap α} (D : M.LocalLeafData)

/-- The two flags supported at the removed leaf vertex. -/
def tipFlags (f : α) : Prop := f = D.c ∨ f = D.tip

theorem tipFlags_c : D.tipFlags D.c := Or.inl rfl

theorem tipFlags_tip : D.tipFlags D.tip := Or.inr rfl

theorem tipFlags_r1_of {f : α} (hf : D.tipFlags f) :
    D.tipFlags (M.r1 f) := by
  rcases hf with rfl | rfl
  · exact Or.inr D.r1_c
  · exact Or.inl D.r1_tip

theorem tipFlags_r2_of {f : α} (hf : D.tipFlags f) :
    D.tipFlags (M.r2 f) := by
  rcases hf with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl D.r2_tip

theorem tipFlags_r1_iff (f : α) :
    D.tipFlags (M.r1 f) ↔ D.tipFlags f :=
  ⟨fun h => M.involutive1 f ▸ D.tipFlags_r1_of h, D.tipFlags_r1_of⟩

theorem tipFlags_r2_iff (f : α) :
    D.tipFlags (M.r2 f) ↔ D.tipFlags f :=
  ⟨fun h => M.involutive2 f ▸ D.tipFlags_r2_of h, D.tipFlags_r2_of⟩

/-- The leaf predicate is invariant under the full old vertex relation. -/
theorem tipFlags_iff_of_vertexSetoid {f g : α} (h : M.vertexSetoid f g) :
    D.tipFlags f ↔ D.tipFlags g := by
  apply Iff.of_eq
  refine Setoid.eqvGen_le (s := Setoid.ker D.tipFlags) ?_ h
  rintro f g (rfl | rfl)
  · exact propext (D.tipFlags_r1_iff f).symm
  · exact propext (D.tipFlags_r2_iff f).symm

/-- The leaf vertex consists of exactly its two displayed flags. -/
theorem tipFlags_iff_vertex_eq_leaf (f : α) :
    D.tipFlags f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) =
        Quotient.mk M.vertexSetoid D.c := by
  constructor
  · intro hf
    rcases hf with rfl | rfl
    · rfl
    · exact Quotient.sound (M.vertexSetoid.symm (M.vertex_r2 D.c))
  · intro hf
    exact (D.tipFlags_iff_of_vertexSetoid (Quotient.exact hf)).mpr D.tipFlags_c

/-- Deleting a leaf deletes precisely the flags of edges meeting its vertex. -/
theorem removed_iff_tipFlags (f : α) :
    D.removed f ↔ D.tipFlags f ∨ D.tipFlags (M.r0 f) := by
  simp only [removed, tipFlags, M.involutive0.eq_iff, D.r0_tip]
  exact or_assoc.symm

theorem removed_iff_endpoint_vertex_eq_leaf (f : α) :
    D.removed f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) =
          Quotient.mk M.vertexSetoid D.c ∨
      (Quotient.mk M.vertexSetoid (M.r0 f) : M.Vertex) =
          Quotient.mk M.vertexSetoid D.c := by
  rw [D.removed_iff_tipFlags, D.tipFlags_iff_vertex_eq_leaf,
    D.tipFlags_iff_vertex_eq_leaf]

/-- Both endpoint vertices of every surviving edge differ from the leaf. -/
theorem alive_iff_endpoint_vertex_ne_leaf (f : α) :
    ¬ D.removed f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) ≠
          Quotient.mk M.vertexSetoid D.c ∧
      (Quotient.mk M.vertexSetoid (M.r0 f) : M.Vertex) ≠
          Quotient.mk M.vertexSetoid D.c := by
  rw [D.removed_iff_endpoint_vertex_eq_leaf, not_or]

theorem vertex_ne_leaf_of_alive {f : α} (hf : ¬ D.removed f) :
    (Quotient.mk M.vertexSetoid f : M.Vertex) ≠
      Quotient.mk M.vertexSetoid D.c :=
  ((D.alive_iff_endpoint_vertex_ne_leaf f).mp hf).1

section FiniteMultigraph

variable {α₀ : Type} {M₀ : FlagMap α₀} [Fintype α₀]
    (D₀ : M₀.LocalLeafData)

/-- The same deletion predicate expressed in the actual finite graph. -/
theorem removed_iff_toMultigraph_endpoint_eq_leaf (f : α₀) :
    D₀.removed f ↔
      M₀.toMultigraph.vertex (Quotient.mk M₀.halfedgeSetoid f) =
          Quotient.mk M₀.vertexSetoid D₀.c ∨
      M₀.toMultigraph.vertex
          (M₀.toMultigraph.edgeFlip (Quotient.mk M₀.halfedgeSetoid f)) =
          Quotient.mk M₀.vertexSetoid D₀.c := by
  exact D₀.removed_iff_endpoint_vertex_eq_leaf f

theorem alive_iff_toMultigraph_endpoint_ne_leaf (f : α₀) :
    ¬ D₀.removed f ↔
      M₀.toMultigraph.vertex (Quotient.mk M₀.halfedgeSetoid f) ≠
          Quotient.mk M₀.vertexSetoid D₀.c ∧
      M₀.toMultigraph.vertex
          (M₀.toMultigraph.edgeFlip (Quotient.mk M₀.halfedgeSetoid f)) ≠
          Quotient.mk M₀.vertexSetoid D₀.c := by
  rw [D₀.removed_iff_toMultigraph_endpoint_eq_leaf, not_or]

end FiniteMultigraph

end GinibreProducts.Ribbon.FlagMap.LocalLeafData

section

/-! The incidence graph of an actual ribbon leaf deletion.  The vertex
bijection is induced by inclusion of surviving flags; the removed outside
halfedge is bypassed in its old vertex orbit by the new corner involution. -/


namespace GinibreProducts.Ribbon.FlagMap.LocalLeafData

variable {α : Type*} {M : FlagMap α} (D : M.LocalLeafData)

theorem old_vertex_of_new_vertex {f g : D.Alive}
    (h : D.map.vertexSetoid f g) : M.vertexSetoid f.val g.val := by
  have hxy : M.vertexSetoid D.x D.y :=
    M.vertexSetoid.trans (M.vertexSetoid.symm (M.vertex_r1 D.a))
      (M.vertexSetoid.trans (M.vertex_r2 D.a) (M.vertex_r1 D.b))
  refine Setoid.eqvGen_le (s := Setoid.comap Subtype.val M.vertexSetoid) ?_ h
  rintro a b (rfl | rfl)
  · change M.vertexSetoid a.val (D.raw1 a.val)
    by_cases hx : a.val = D.x
    · rw [hx, D.raw1_x]
      exact hxy
    by_cases hy : a.val = D.y
    · rw [hy, D.raw1_y]
      exact M.vertexSetoid.symm hxy
    rw [D.raw1_eq_r1_of_ne a.property hx hy]
    exact M.vertex_r1 a.val
  · exact M.vertex_r2 a.val

private theorem retract_vertex_r1 (f : α) :
    D.map.vertexSetoid (D.retract f) (D.retract (M.r1 f)) := by
  rcases D.retract_corner_r1 f with h | h
  · exact h ▸ D.map.vertexSetoid.refl _
  · exact h ▸ D.map.vertex_r1 _

private theorem retract_vertex_r2 (f : α) :
    D.map.vertexSetoid (D.retract f) (D.retract (M.r2 f)) := by
  have ha : D.retract D.a = D.retract D.c :=
    Subtype.ext (D.retract_val_a.trans D.retract_val_c.symm)
  have hb : D.retract D.b = D.retract D.tip :=
    Subtype.ext (D.retract_val_b.trans D.retract_val_tip.symm)
  have hct : D.map.vertexSetoid (D.retract D.c) (D.retract D.tip) := by
    simpa only [D.r1_c] using D.retract_vertex_r1 D.c
  by_cases hf : D.removed f
  · rcases hf with rfl | rfl | rfl | rfl
    · exact hct
    · rw [D.r2_tip]
      exact D.map.vertexSetoid.symm hct
    · simpa only [show M.r2 D.a = D.b from rfl, ha, hb] using hct
    · simpa only [D.r2_b, ha, hb] using D.map.vertexSetoid.symm hct
  let g : D.Alive := ⟨f, hf⟩
  have hret : D.retract f = g := D.retract_alive g
  have hr2 : D.retract (M.r2 f) = D.map.r2 g :=
    Subtype.ext (D.retract_val_of_alive (mt (D.removed_r2_iff f).mp hf))
  rw [hret, hr2]
  exact D.map.vertex_r2 g

theorem new_vertex_of_old_vertex {f g : D.Alive}
    (h : M.vertexSetoid f.val g.val) : D.map.vertexSetoid f g := by
  have aux : D.map.vertexSetoid (D.retract f.val) (D.retract g.val) := by
    refine Setoid.eqvGen_le (s := Setoid.comap D.retract D.map.vertexSetoid) ?_ h
    rintro a b (rfl | rfl)
    · exact D.retract_vertex_r1 a
    · exact D.retract_vertex_r2 a
  simpa only [D.retract_alive] using aux

theorem vertex_relation_iff (f g : D.Alive) :
    D.map.vertexSetoid f g ↔ M.vertexSetoid f.val g.val :=
  ⟨D.old_vertex_of_new_vertex, D.new_vertex_of_old_vertex⟩

theorem halfedge_relation_iff (f g : D.Alive) :
    D.map.halfedgeSetoid f g ↔ M.halfedgeSetoid f.val g.val := by
  change (f = g ∨ D.map.r2 f = g) ↔
    (f.val = g.val ∨ M.r2 f.val = g.val)
  exact or_congr Subtype.ext_iff Subtype.ext_iff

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

    (fun f =>
      (D.alive_iff_toMultigraph_endpoint_ne_leaf f).trans (and_congr
        (Finset.mem_erase.trans (and_iff_left (Finset.mem_univ _))).symm
        (Finset.mem_erase.trans (and_iff_left (Finset.mem_univ _))).symm))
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

end
