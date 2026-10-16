import GinibreProducts.Ribbon.Flags
import Mathlib.Data.Fintype.Card

/-!
# The one-loop ribbon tests

The annulus has two polygon boundary circuits of length one. The Möbius strip
has one polygon boundary circuit of length two. Both have one vertex and one
edge, with two distinct half-edges and two distinct strip sides. These
finite tests check the incidence and boundary-circuit conventions; they do
not invoke a classification theorem for topological surfaces.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FlagExamples

def boolFlip : Equiv.Perm Bool where
  toFun b := !b
  invFun b := !b
  left_inv b := by cases b <;> rfl
  right_inv b := by cases b <;> rfl

def loopPairing : SignedPairing Bool where
  partner := boolFlip
  involutive b := by cases b <;> rfl
  free := Bool.not_ne_self
  transpose _ := false

/-- A loop with two boundary circuits. -/
def annulus : FlagMap (Bool × Bool) := loopPairing.flagMap (Equiv.refl Bool)

/-- A loop with one boundary circuit. -/
def mobius : FlagMap (Bool × Bool) := loopPairing.flagMap boolFlip

theorem annulus_edge_base (f : Bool × Bool) :
    annulus.edgeSetoid (false, false) f := by
  rcases f with ⟨e, b⟩
  cases e <;> cases b
  · exact annulus.edgeSetoid.refl _
  · exact annulus.edge_r0 _
  · exact annulus.edge_r2 _
  · exact annulus.edgeSetoid.trans
      (annulus.edge_r2 (false, false)) (annulus.edge_r0 (true, false))

theorem annulus_one_edge (f g : Bool × Bool) : annulus.edgeSetoid f g :=
  annulus.edgeSetoid.trans (annulus.edgeSetoid.symm (annulus_edge_base f))
    (annulus_edge_base g)

theorem mobius_one_edge (f g : Bool × Bool) : mobius.edgeSetoid f g :=
  annulus_one_edge f g

theorem annulus_vertex_base (f : Bool × Bool) :
    annulus.vertexSetoid (false, false) f := by
  rcases f with ⟨e, b⟩
  cases e <;> cases b
  · exact annulus.vertexSetoid.refl _
  · exact annulus.vertex_r1 _
  · exact annulus.vertex_r2 _
  · exact annulus.vertexSetoid.trans
      (annulus.vertex_r2 (false, false)) (annulus.vertex_r1 (true, false))

theorem mobius_vertex_base (f : Bool × Bool) :
    mobius.vertexSetoid (false, false) f := by
  rcases f with ⟨e, b⟩
  cases e <;> cases b
  · exact mobius.vertexSetoid.refl _
  · exact mobius.vertexSetoid.trans
      (mobius.vertex_r2 (false, false)) (mobius.vertex_r1 (true, false))
  · exact mobius.vertex_r2 _
  · exact mobius.vertex_r1 _

theorem annulus_face_iff (f g : Bool × Bool) :
    annulus.faceSetoid f g ↔ f.1 = g.1 := by
  constructor
  · intro h
    change Relation.EqvGen
      (fun f g => annulus.r0 f = g ∨ annulus.r1 f = g) f g at h
    induction h with
    | rel f g h =>
        rcases h with h | h
        · have hh := congrArg Prod.fst h
          change f.1 = g.1 at hh
          exact hh
        · rcases f with ⟨e, b⟩
          cases b <;> have hh := congrArg Prod.fst h
          all_goals change e = g.1 at hh
          all_goals exact hh
    | refl f => rfl
    | symm f g _ ih => exact ih.symm
    | trans f g h _ _ hfg hgh => exact hfg.trans hgh
  · rcases f with ⟨e, b⟩
    rcases g with ⟨e', b'⟩
    intro h
    change e = e' at h
    subst e'
    cases b <;> cases b'
    · exact annulus.faceSetoid.refl _
    · exact annulus.face_r0 _
    · exact annulus.face_r0 _
    · exact annulus.faceSetoid.refl _

theorem mobius_face_base (f : Bool × Bool) :
    mobius.faceSetoid (false, false) f := by
  rcases f with ⟨e, b⟩
  cases e <;> cases b
  · exact mobius.faceSetoid.refl _
  · exact mobius.face_r0 _
  · exact mobius.faceSetoid.trans
      (mobius.face_r1 (false, false)) (mobius.face_r0 (true, true))
  · exact mobius.face_r1 _

/-- The annulus's two long strip sides are on distinct circuits. -/
theorem annulus_two_face_circuits :
    ¬ annulus.faceSetoid (false, false) (true, false) := by
  rw [annulus_face_iff]
  decide

/-- Both strip sides of the Möbius loop lie on its one circuit. -/
theorem mobius_one_face_circuit (f g : Bool × Bool) :
    mobius.faceSetoid f g :=
  mobius.faceSetoid.trans (mobius.faceSetoid.symm (mobius_face_base f))
    (mobius_face_base g)

theorem annulus_loop (f g : Bool × Bool) : annulus.vertexSetoid f g :=
  annulus.vertexSetoid.trans (annulus.vertexSetoid.symm (annulus_vertex_base f))
    (annulus_vertex_base g)

theorem mobius_loop (f g : Bool × Bool) : mobius.vertexSetoid f g :=
  mobius.vertexSetoid.trans (mobius.vertexSetoid.symm (mobius_vertex_base f))
    (mobius_vertex_base g)

/-- The loop still has two separate incidences at its single vertex. -/
theorem mobius_two_halfedges :
    (Quotient.mk mobius.halfedgeSetoid (false, true) : mobius.Halfedge) ≠
      Quotient.mk mobius.halfedgeSetoid (false, false) :=
  mobius.halfedge_r0_ne (false, false)

/-- The same-face case still has two separate strip sides. -/
theorem mobius_two_sides :
    (Quotient.mk mobius.sideSetoid (true, false) : mobius.Side) ≠
      Quotient.mk mobius.sideSetoid (false, false) :=
  mobius.side_r2_ne (false, false)

/-- Corner visits can be distinct while their supporting vertex is equal. -/
theorem mobius_distinct_corners :
    (Quotient.mk mobius.cornerSetoid (false, false) : mobius.Corner) ≠
      Quotient.mk mobius.cornerSetoid (true, false) := by
  intro h
  have hh := Quotient.exact h
  change (false, false) = (true, false) ∨
    mobius.r1 (false, false) = (true, false) at hh
  rcases hh with h | h
  · have := congrArg Prod.fst h
    contradiction
  · have := congrArg Prod.snd h
    contradiction

theorem mobius_corners_same_vertex :
    mobius.cornerVertex (Quotient.mk mobius.cornerSetoid (false, false)) =
      mobius.cornerVertex (Quotient.mk mobius.cornerSetoid (true, false)) :=
  Quotient.sound (mobius_loop _ _)

end GinibreProducts.Ribbon.FlagExamples
