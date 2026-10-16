import GinibreProducts.Ribbon.FlagLeafPruning
import GinibreProducts.Ribbon.FlagMultigraph

/-!
# The vertex removed by a ribbon leaf deletion

The two flags at the leaf form one whole old vertex class.  An old flag is
deleted precisely when either endpoint of its old edge lies at this vertex.
These statements use the actual generated vertex relation and do not assume
that distinct surviving vertices carry different numerical labels.
-/

set_option autoImplicit false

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
    D.tipFlags (M.r1 f) ↔ D.tipFlags f := by
  constructor
  · intro hf
    have hh := D.tipFlags_r1_of hf
    rw [M.involutive1 f] at hh
    exact hh
  · exact D.tipFlags_r1_of

theorem tipFlags_r2_iff (f : α) :
    D.tipFlags (M.r2 f) ↔ D.tipFlags f := by
  constructor
  · intro hf
    have hh := D.tipFlags_r2_of hf
    rw [M.involutive2 f] at hh
    exact hh
  · exact D.tipFlags_r2_of

/-- The leaf predicate is invariant under the full old vertex relation. -/
theorem tipFlags_iff_of_vertexSetoid {f g : α} (h : M.vertexSetoid f g) :
    D.tipFlags f ↔ D.tipFlags g := by
  change Relation.EqvGen (fun f g => M.r1 f = g ∨ M.r2 f = g) f g at h
  induction h with
  | rel f g h =>
      rcases h with rfl | rfl
      · exact (D.tipFlags_r1_iff f).symm
      · exact (D.tipFlags_r2_iff f).symm
  | refl f => exact Iff.rfl
  | symm f g _ ih => exact ih.symm
  | trans f g h _ _ ihfg ihgh => exact ihfg.trans ihgh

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

theorem vertex_eq_leaf_iff_tipFlags (f : α) :
    (Quotient.mk M.vertexSetoid f : M.Vertex) =
        Quotient.mk M.vertexSetoid D.c ↔ D.tipFlags f :=
  (D.tipFlags_iff_vertex_eq_leaf f).symm

/-- Deleting a leaf deletes precisely the flags of edges meeting its vertex. -/
theorem removed_iff_tipFlags (f : α) :
    D.removed f ↔ D.tipFlags f ∨ D.tipFlags (M.r0 f) := by
  constructor
  · intro hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact Or.inl D.tipFlags_c
    · exact Or.inl D.tipFlags_tip
    · exact Or.inr (Or.inl D.r0_a)
    · exact Or.inr (Or.inr D.r0_b)
  · intro hf
    rcases hf with hf | hf
    · rcases hf with hf | hf
      · exact Or.inl hf
      · exact Or.inr (Or.inl hf)
    · rcases hf with hf | hf
      · have hfa : f = D.a := by
          have hh := congrArg M.r0 hf
          rw [M.involutive0 f] at hh
          exact hh
        exact Or.inr (Or.inr (Or.inl hfa))
      · have hfb : f = D.b := by
          have hh := congrArg M.r0 hf
          rw [M.involutive0 f, D.r0_tip] at hh
          exact hh
        exact Or.inr (Or.inr (Or.inr hfb))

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

theorem opposite_vertex_ne_leaf_of_alive {f : α} (hf : ¬ D.removed f) :
    (Quotient.mk M.vertexSetoid (M.r0 f) : M.Vertex) ≠
      Quotient.mk M.vertexSetoid D.c :=
  ((D.alive_iff_endpoint_vertex_ne_leaf f).mp hf).2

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
