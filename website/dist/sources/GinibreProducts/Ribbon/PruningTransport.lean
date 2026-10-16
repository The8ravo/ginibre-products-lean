import GinibreProducts.Ribbon.FaceOrientation
import GinibreProducts.Ribbon.FlagMultigraph
import GinibreProducts.Ribbon.IncidenceEquiv

/-!
# Data transported by actual ribbon pruning

The surviving flags retain their old strip and side involutions.  Face
orientations restrict to these flags, while every old corner contracts to
an actual surviving corner.  The compatibility equations below keep these
maps tied to the flag quotients; an arbitrary bijection of face sets would
not suffice.

The last construction flattens two honest induced incidence graphs.  It is
used when a ribbon leaf deletion is transported through the current
incidence equivalence in the pruning fold.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

structure FiniteOrientedRibbon where
  Flag : Type
  [flagFintype : Fintype Flag]
  map : FlagMap Flag
  orientation : FaceOrientation map

namespace FiniteOrientedRibbon

instance (F : FiniteOrientedRibbon) : Fintype F.Flag := F.flagFintype

noncomputable def graph (F : FiniteOrientedRibbon) : FiniteMultigraph :=
  F.map.toMultigraph

def ofMap {α : Type} [Fintype α] (M : FlagMap α) (O : FaceOrientation M) :
    FiniteOrientedRibbon where
  Flag := α
  flagFintype := inferInstance
  map := M
  orientation := O

end FiniteOrientedRibbon

/-- The concrete maps carried through an iterated ribbon pruning. -/
structure RibbonPruningTransport (F H : FiniteOrientedRibbon) where
  inclusion : H.Flag ↪ F.Flag
  along : ∀ f, inclusion (H.map.r0 f) = F.map.r0 (inclusion f)
  strip : ∀ f, inclusion (H.map.r2 f) = F.map.r2 (inclusion f)
  orientation : ∀ f,
    H.orientation.endpoint f = F.orientation.endpoint (inclusion f)
  vertex_relation : ∀ f g,
    H.map.vertexSetoid f g ↔
      F.map.vertexSetoid (inclusion f) (inclusion g)
  faces : F.map.Face ≃ H.map.Face
  corners : F.map.Corner → H.map.Corner
  corner_face : ∀ c,
    faces (F.map.cornerFace c) = H.map.cornerFace (corners c)
  face_inclusion : ∀ f,
    faces (Quotient.mk F.map.faceSetoid (inclusion f)) =
      Quotient.mk H.map.faceSetoid f
  corner_inclusion : ∀ f,
    corners (Quotient.mk F.map.cornerSetoid (inclusion f)) =
      Quotient.mk H.map.cornerSetoid f

namespace RibbonPruningTransport

variable {F H J : FiniteOrientedRibbon}

def refl (F : FiniteOrientedRibbon) : RibbonPruningTransport F F where
  inclusion := Function.Embedding.refl _
  along _ := rfl
  strip _ := rfl
  orientation _ := rfl
  vertex_relation _ _ := Iff.rfl
  faces := Equiv.refl _
  corners := id
  corner_face _ := rfl
  face_inclusion _ := rfl
  corner_inclusion _ := rfl

/-- Composition is performed on the actual flags and corner occurrences. -/
def trans (a : RibbonPruningTransport F H) (b : RibbonPruningTransport H J) :
    RibbonPruningTransport F J where
  inclusion :=
    ⟨fun f => a.inclusion (b.inclusion f),
      fun _ _ h => b.inclusion.injective (a.inclusion.injective h)⟩
  along f := by
    change a.inclusion (b.inclusion (J.map.r0 f)) = F.map.r0 (a.inclusion (b.inclusion f))
    rw [b.along, a.along]
  strip f := by
    change a.inclusion (b.inclusion (J.map.r2 f)) = F.map.r2 (a.inclusion (b.inclusion f))
    rw [b.strip, a.strip]
  orientation f := by
    change J.orientation.endpoint f = F.orientation.endpoint (a.inclusion (b.inclusion f))
    rw [b.orientation, a.orientation]
  vertex_relation f g :=
    (b.vertex_relation f g).trans (a.vertex_relation _ _)
  faces := a.faces.trans b.faces
  corners := b.corners ∘ a.corners
  corner_face c := by
    change b.faces (a.faces (F.map.cornerFace c)) =
      J.map.cornerFace (b.corners (a.corners c))
    rw [a.corner_face, b.corner_face]
  face_inclusion f := by
    change b.faces (a.faces (Quotient.mk F.map.faceSetoid
      (a.inclusion (b.inclusion f)))) = Quotient.mk J.map.faceSetoid f
    rw [a.face_inclusion, b.face_inclusion]
  corner_inclusion f := by
    change b.corners (a.corners (Quotient.mk F.map.cornerSetoid
      (a.inclusion (b.inclusion f)))) = Quotient.mk J.map.cornerSetoid f
    rw [a.corner_inclusion, b.corner_inclusion]

/-- Every surviving corner has an original occurrence mapping to it. -/
theorem corners_surjective (a : RibbonPruningTransport F H) :
    Function.Surjective a.corners := by
  intro c
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  exact ⟨Quotient.mk F.map.cornerSetoid (a.inclusion f), a.corner_inclusion f⟩

/-- The retained strip pairs are precisely their old pairs.  Injectivity of
the flag inclusion prevents a new halfedge from being identified with another. -/
theorem halfedge_relation_iff (a : RibbonPruningTransport F H) (f g : H.Flag) :
    H.map.halfedgeSetoid f g ↔
      F.map.halfedgeSetoid (a.inclusion f) (a.inclusion g) := by
  change (f = g ∨ H.map.r2 f = g) ↔
    (a.inclusion f = a.inclusion g ∨ F.map.r2 (a.inclusion f) = a.inclusion g)
  constructor
  · rintro (h | h)
    · exact Or.inl (congrArg a.inclusion h)
    · exact Or.inr ((a.strip f).symm.trans (congrArg a.inclusion h))
  · rintro (h | h)
    · exact Or.inl (a.inclusion.injective h)
    · exact Or.inr (a.inclusion.injective ((a.strip f).trans h))

/-- The actual old vertex occupied by a surviving flag. -/
def vertexEmbedding (a : RibbonPruningTransport F H) : H.map.Vertex ↪ F.map.Vertex :=
  ⟨Quotient.lift (fun f => Quotient.mk F.map.vertexSetoid (a.inclusion f))
    (by
      intro f g h
      exact Quotient.sound ((a.vertex_relation f g).mp h)), by
    intro v w h
    induction v using Quotient.inductionOn with
    | h f =>
      induction w using Quotient.inductionOn with
      | h g =>
        exact Quotient.sound ((a.vertex_relation f g).mpr (Quotient.exact h))⟩

/-- The old halfedge represented by each surviving strip pair. -/
def halfedgeEmbedding (a : RibbonPruningTransport F H) :
    H.map.Halfedge ↪ F.map.Halfedge :=
  ⟨Quotient.lift (fun f => Quotient.mk F.map.halfedgeSetoid (a.inclusion f))
    (by
      intro f g h
      exact Quotient.sound ((a.halfedge_relation_iff f g).mp h)), by
    intro v w h
    induction v using Quotient.inductionOn with
    | h f =>
      induction w using Quotient.inductionOn with
      | h g =>
        exact Quotient.sound ((a.halfedge_relation_iff f g).mpr (Quotient.exact h))⟩

@[simp] theorem vertexEmbedding_mk (a : RibbonPruningTransport F H) (f : H.Flag) :
    a.vertexEmbedding (Quotient.mk H.map.vertexSetoid f) =
      Quotient.mk F.map.vertexSetoid (a.inclusion f) := rfl

@[simp] theorem halfedgeEmbedding_mk (a : RibbonPruningTransport F H) (f : H.Flag) :
    a.halfedgeEmbedding (Quotient.mk H.map.halfedgeSetoid f) =
      Quotient.mk F.map.halfedgeSetoid (a.inclusion f) := rfl

theorem halfedgeEmbedding_vertex (a : RibbonPruningTransport F H)
    (h : H.map.Halfedge) :
    F.map.halfedgeVertex (a.halfedgeEmbedding h) =
      a.vertexEmbedding (H.map.halfedgeVertex h) := by
  induction h using Quotient.inductionOn with
  | h f => rfl

theorem halfedgeEmbedding_flip (a : RibbonPruningTransport F H)
    (h : H.map.Halfedge) :
    a.halfedgeEmbedding (H.map.halfedgeFlip h) =
      F.map.halfedgeFlip (a.halfedgeEmbedding h) := by
  induction h using Quotient.inductionOn with
  | h f =>
      change Quotient.mk F.map.halfedgeSetoid (a.inclusion (H.map.r0 f)) =
        Quotient.mk F.map.halfedgeSetoid (F.map.r0 (a.inclusion f))
      rw [a.along]

@[simp] theorem vertexEmbedding_trans (a : RibbonPruningTransport F H)
    (b : RibbonPruningTransport H J) (v : J.map.Vertex) :
    (a.trans b).vertexEmbedding v = a.vertexEmbedding (b.vertexEmbedding v) := by
  induction v using Quotient.inductionOn with
  | h f => rfl

@[simp] theorem halfedgeEmbedding_trans (a : RibbonPruningTransport F H)
    (b : RibbonPruningTransport H J) (h : J.map.Halfedge) :
    (a.trans b).halfedgeEmbedding h = a.halfedgeEmbedding (b.halfedgeEmbedding h) := by
  induction h using Quotient.inductionOn with
  | h f => rfl

/-- The graph realization uses the old vertices and incidences represented
by the included flags.  This condition rules out an unrelated graph
isomorphism having the same vertex and edge counts. -/
structure IncidenceNaturality (a : RibbonPruningTransport F H)
    (G : FiniteMultigraph) {S T : Finset G.Vertex}
    (eF : FiniteMultigraph.IncidenceEquiv F.graph (G.inducedGraph S))
    (eH : FiniteMultigraph.IncidenceEquiv H.graph (G.inducedGraph T)) : Prop where
  vertices : ∀ v, (eH.vertices v).val = (eF.vertices (a.vertexEmbedding v)).val
  darts : ∀ h, (eH.darts h).val = (eF.darts (a.halfedgeEmbedding h)).val

theorem incidenceNaturality_refl (F : FiniteOrientedRibbon) (G : FiniteMultigraph)
    {S : Finset G.Vertex}
    (e : FiniteMultigraph.IncidenceEquiv F.graph (G.inducedGraph S)) :
    (refl F).IncidenceNaturality G e e where
  vertices v := by
    induction v using Quotient.inductionOn with
    | h f => rfl
  darts h := by
    induction h using Quotient.inductionOn with
    | h f => rfl

theorem IncidenceNaturality.trans {a : RibbonPruningTransport F H}
    {b : RibbonPruningTransport H J} {G : FiniteMultigraph}
    {S T U : Finset G.Vertex}
    {eF : FiniteMultigraph.IncidenceEquiv F.graph (G.inducedGraph S)}
    {eH : FiniteMultigraph.IncidenceEquiv H.graph (G.inducedGraph T)}
    {eJ : FiniteMultigraph.IncidenceEquiv J.graph (G.inducedGraph U)}
    (ha : a.IncidenceNaturality G eF eH) (hb : b.IncidenceNaturality G eH eJ) :
    (a.trans b).IncidenceNaturality G eF eJ where
  vertices v := by
    rw [vertexEmbedding_trans]
    exact (hb.vertices v).trans (ha.vertices (b.vertexEmbedding v))
  darts h := by
    rw [halfedgeEmbedding_trans]
    exact (hb.darts h).trans (ha.darts (b.halfedgeEmbedding h))

end RibbonPruningTransport

namespace FiniteMultigraph

variable (G : FiniteMultigraph)

/-- A retained vertex set, viewed inside an already induced graph. -/
noncomputable def retainedInside (S T : Finset G.Vertex) : Finset (G.inducedGraph S).Vertex :=
  Finset.univ.filter fun v => v.val ∈ T

@[simp] theorem mem_retainedInside (S T : Finset G.Vertex)
    (v : (G.inducedGraph S).Vertex) :
    v ∈ G.retainedInside S T ↔ v.val ∈ T := by
  simp [retainedInside]

/-- No incidences are relabelled when nested induced graphs are flattened. -/
noncomputable def inducedFlatten (S T : Finset G.Vertex) (hTS : T ⊆ S) :
    IncidenceEquiv ((G.inducedGraph S).inducedGraph (G.retainedInside S T))
      (G.inducedGraph T) where
  vertices :=
    { toFun := fun v => ⟨v.val.val, (G.mem_retainedInside S T v.val).mp v.property⟩
      invFun := fun v =>
        ⟨⟨v.val, hTS v.property⟩, (G.mem_retainedInside S T _).mpr v.property⟩
      left_inv := fun _v => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _v => Subtype.ext rfl }
  darts :=
    { toFun := fun d =>
        ⟨d.val.val,
          (G.mem_retainedInside S T _).mp d.property.1,
          (G.mem_retainedInside S T _).mp d.property.2⟩
      invFun := fun d =>
        ⟨⟨d.val, hTS d.property.1, hTS d.property.2⟩,
          (G.mem_retainedInside S T _).mpr d.property.1,
          (G.mem_retainedInside S T _).mpr d.property.2⟩
      left_inv := fun _d => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _d => Subtype.ext rfl }
  vertex_commutes _ := Subtype.ext rfl
  flip_commutes _ := Subtype.ext rfl

end FiniteMultigraph

end GinibreProducts.Ribbon
