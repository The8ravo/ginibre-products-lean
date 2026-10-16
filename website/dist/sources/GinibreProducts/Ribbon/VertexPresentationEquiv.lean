import GinibreProducts.Ribbon.VertexPresentation
import GinibreProducts.Ribbon.FlagMultigraph
import GinibreProducts.Ribbon.VertexParity
import GinibreProducts.Ribbon.FlagIso
import Mathlib.Logic.Equiv.Defs

/-! Choosing local vertex orientations converts the three-involution model
to a vertex rotation, an edge pairing, and symmetric strip twists. The
choice is local at vertices and does not orient the carrying surface. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

/-- An orientation of every vertex link, expressed on its endpoint flags. -/
structure VertexOrientation {α : Type*} (M : FlagMap α) where
  side : α → Bool
  flip1 : ∀ f, side (M.r1 f) = !(side f)
  flip2 : ∀ f, side (M.r2 f) = !(side f)

namespace VertexOrientation

variable {α : Type*} {M : FlagMap α} (O : VertexOrientation M)

def dart (_O : VertexOrientation M) (f : α) : M.Halfedge :=
  Quotient.mk M.halfedgeSetoid f

@[simp] theorem dart_r2 (f : α) : O.dart (M.r2 f) = O.dart f :=
  Quotient.sound (Or.inr (M.involutive2 f))

@[simp] theorem dart_r0 (f : α) :
    O.dart (M.r0 f) = M.halfedgeFlip (O.dart f) := rfl

def coordinate (f : α) : M.Halfedge × Bool := (O.dart f, O.side f)

theorem coordinate_injective : Function.Injective O.coordinate := by
  intro f g h
  have hd := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  change O.dart f = O.dart g at hd
  change O.side f = O.side g at hs
  rcases Quotient.exact hd with hfg | hfg
  · exact hfg
  · have hn : O.side f = !(O.side f) := by
      calc
        O.side f = O.side g := hs
        _ = O.side (M.r2 f) := congrArg O.side hfg.symm
        _ = !(O.side f) := O.flip2 f
    exact False.elim (Bool.self_ne_not _ hn)

theorem exists_false_rep (d : M.Halfedge) :
    ∃ f, O.dart f = d ∧ O.side f = false := by
  refine Quotient.inductionOn d ?_
  intro f
  cases hs : O.side f
  · exact ⟨f, rfl, hs⟩
  · exact ⟨M.r2 f, O.dart_r2 f, by rw [O.flip2, hs]; rfl⟩

noncomputable def falseRep (d : M.Halfedge) : α :=
  Classical.choose (O.exists_false_rep d)

@[simp] theorem dart_falseRep (d : M.Halfedge) : O.dart (O.falseRep d) = d :=
  (Classical.choose_spec (O.exists_false_rep d)).1

@[simp] theorem side_falseRep (d : M.Halfedge) : O.side (O.falseRep d) = false :=
  (Classical.choose_spec (O.exists_false_rep d)).2

noncomputable def trueRep (d : M.Halfedge) : α := M.r2 (O.falseRep d)

@[simp] theorem dart_trueRep (d : M.Halfedge) : O.dart (O.trueRep d) = d := by
  rw [trueRep, O.dart_r2, O.dart_falseRep]

@[simp] theorem side_trueRep (d : M.Halfedge) : O.side (O.trueRep d) = true := by
  rw [trueRep, O.flip2, O.side_falseRep]
  rfl

noncomputable def represent (d : M.Halfedge) (b : Bool) : α :=
  if b then O.trueRep d else O.falseRep d

@[simp] theorem dart_represent (d : M.Halfedge) (b : Bool) :
    O.dart (O.represent d b) = d := by
  cases b <;> simp [represent]

@[simp] theorem side_represent (d : M.Halfedge) (b : Bool) :
    O.side (O.represent d b) = b := by
  cases b <;> simp [represent]

/-- Every half-edge has exactly its false and true endpoint flags. -/
noncomputable def coordinateEquiv : α ≃ M.Halfedge × Bool where
  toFun := O.coordinate
  invFun f := O.represent f.1 f.2
  left_inv f := by
    apply O.coordinate_injective
    exact Prod.ext (O.dart_represent _ _) (O.side_represent _ _)
  right_inv f := by
    rcases f with ⟨d, b⟩
    exact Prod.ext (O.dart_represent d b) (O.side_represent d b)

@[simp] theorem represent_coordinate (f : α) :
    O.represent (O.dart f) (O.side f) = f := O.coordinateEquiv.left_inv f

theorem falseRep_of_false (f : α) (h : O.side f = false) :
    O.falseRep (O.dart f) = f := by
  have hh := O.represent_coordinate f
  simpa [represent, h] using hh

theorem trueRep_of_true (f : α) (h : O.side f = true) :
    O.trueRep (O.dart f) = f := by
  have hh := O.represent_coordinate f
  simpa [represent, h] using hh

/-- The cyclic successor at a vertex crosses a corner from the true flag. -/
noncomputable def rotation : Equiv.Perm M.Halfedge where
  toFun d := O.dart (M.r1 (O.trueRep d))
  invFun d := O.dart (M.r1 (O.falseRep d))
  left_inv d := by
    change O.dart (M.r1 (O.falseRep (O.dart (M.r1 (O.trueRep d))))) = d
    rw [O.falseRep_of_false (M.r1 (O.trueRep d)) (by
      rw [O.flip1, O.side_trueRep]; rfl)]
    rw [M.involutive1 (O.trueRep d), O.dart_trueRep]
  right_inv d := by
    change O.dart (M.r1 (O.trueRep (O.dart (M.r1 (O.falseRep d))))) = d
    rw [O.trueRep_of_true (M.r1 (O.falseRep d)) (by
      rw [O.flip1, O.side_falseRep]; rfl)]
    rw [M.involutive1 (O.falseRep d), O.dart_falseRep]

noncomputable def twist (d : M.Halfedge) : Bool := O.side (M.r0 (O.falseRep d))

theorem side_r0_represent (d : M.Halfedge) (b : Bool) :
    O.side (M.r0 (O.represent d b)) = Bool.xor b (O.twist d) := by
  cases b
  · simp [represent, twist]
  · change O.side (M.r0 (M.r2 (O.falseRep d))) = Bool.xor true (O.twist d)
    calc
      O.side (M.r0 (M.r2 (O.falseRep d))) =
          O.side (M.r2 (M.r0 (O.falseRep d))) :=
        congrArg O.side (M.commute02 (O.falseRep d))
      _ = !(O.side (M.r0 (O.falseRep d))) := O.flip2 _
      _ = !(O.twist d) := rfl
      _ = Bool.xor true (O.twist d) := by cases O.twist d <;> rfl

theorem side_r0 (f : α) :
    O.side (M.r0 f) = Bool.xor (O.side f) (O.twist (O.dart f)) := by
  have h := O.side_r0_represent (O.dart f) (O.side f)
  simpa only [O.represent_coordinate f] using h

theorem twist_partner (d : M.Halfedge) :
    O.twist (M.halfedgeFlip d) = O.twist d := by
  have h := O.side_r0 (M.r0 (O.falseRep d))
  rw [M.involutive0 (O.falseRep d), O.side_falseRep, O.dart_r0,
    O.dart_falseRep] at h
  change false = Bool.xor (O.twist d) (O.twist (M.halfedgeFlip d)) at h
  cases ht : O.twist d <;> cases hp : O.twist (M.halfedgeFlip d) <;> simp_all

/-- The presentation extracted from actual flag incidence classes. -/
noncomputable def presentation : VertexPresentation.Data M.Halfedge where
  rotation := O.rotation
  partner := M.halfedgeFlip
  partner_involutive := M.halfedgeFlip_involutive
  partner_free := M.halfedgeFlip_free
  twist := O.twist
  twist_partner := O.twist_partner

noncomputable def flagEquiv : α ≃ O.presentation.Flag := O.coordinateEquiv

theorem flagEquiv_r0 (f : α) :
    O.flagEquiv (M.r0 f) = O.presentation.edgeMove (O.flagEquiv f) := by
  exact Prod.ext (O.dart_r0 f) (O.side_r0 f)

theorem flagEquiv_r2 (f : α) :
    O.flagEquiv (M.r2 f) = O.presentation.halfedgeMove (O.flagEquiv f) := by
  exact Prod.ext (O.dart_r2 f) (O.flip2 f)

theorem flagEquiv_r1 (f : α) :
    O.flagEquiv (M.r1 f) = O.presentation.cornerMove (O.flagEquiv f) := by
  change (O.dart (M.r1 f), O.side (M.r1 f)) =
    if O.side f then (O.rotation (O.dart f), false)
      else (O.rotation.symm (O.dart f), true)
  cases hs : O.side f
  · change (O.dart (M.r1 f), O.side (M.r1 f)) =
      (O.rotation.symm (O.dart f), true)
    apply Prod.ext
    · change O.dart (M.r1 f) = O.dart (M.r1 (O.falseRep (O.dart f)))
      rw [O.falseRep_of_false f hs]
    · rw [O.flip1, hs]; rfl
  · change (O.dart (M.r1 f), O.side (M.r1 f)) =
      (O.rotation (O.dart f), false)
    apply Prod.ext
    · change O.dart (M.r1 f) = O.dart (M.r1 (O.trueRep (O.dart f)))
      rw [O.trueRep_of_true f hs]
    · rw [O.flip1, hs]; rfl

/-- The directed boundary step is carried to the same directed step in
the presentation. Thus marked oriented face circuits are retained. -/
theorem flagEquiv_faceNext (f : α) :
    O.flagEquiv (M.r1 (M.r0 f)) =
      O.presentation.cornerMove (O.presentation.edgeMove (O.flagEquiv f)) := by
  rw [O.flagEquiv_r1, O.flagEquiv_r0]

/-- The incidence-preserving equivalence to the extracted presentation. -/
noncomputable def presentationIso : FlagIso M O.presentation.flagMap where
  equiv := O.flagEquiv
  map0 := O.flagEquiv_r0
  map1 := O.flagEquiv_r1
  map2 := O.flagEquiv_r2

noncomputable def faceEquiv : M.Face ≃ O.presentation.flagMap.Face :=
  O.presentationIso.faceEquiv

theorem face_iff (f g : α) :
    M.faceSetoid f g ↔
      O.presentation.flagMap.faceSetoid (O.flagEquiv f) (O.flagEquiv g) := by
  constructor
  · intro h
    exact Quotient.exact (congrArg O.faceEquiv (Quotient.sound h))
  · intro h
    exact Quotient.exact (O.faceEquiv.injective (Quotient.sound h))

/-- Original vertices correspond to actual cycles of the extracted rotation. -/
noncomputable def vertexOrbitEquiv : M.Vertex ≃ O.presentation.RotationOrbit :=
  O.presentationIso.vertexEquiv.trans O.presentation.vertexEquiv

theorem vertexOrbitEquiv_halfedge (d : M.Halfedge) :
    O.vertexOrbitEquiv (M.halfedgeVertex d) =
      Quotient.mk O.presentation.rotationSetoid d := by
  induction d using Quotient.inductionOn with
  | h f => rfl

theorem card_vertex_orbit :
    Nat.card M.Vertex = Nat.card O.presentation.RotationOrbit :=
  Nat.card_congr O.vertexOrbitEquiv

theorem presentation_connected (hM : M.system.IsConnected) :
    O.presentation.IsConnected :=
  O.presentation.isConnected_iff_flagMap.mpr (O.presentationIso.isConnected_map hM)

/-- Indexed marks are transported as full oriented flag occurrences. -/
noncomputable def transportMarks {I : Type*} (marks : I → α) :
    I → O.presentation.Flag := fun i => O.flagEquiv (marks i)

theorem marks_face_iff {I : Type*} (marks : I → α) (i j : I) :
    M.faceSetoid (marks i) (marks j) ↔ O.presentation.flagMap.faceSetoid
      (O.transportMarks marks i) (O.transportMarks marks j) :=
  O.face_iff _ _

end VertexOrientation

namespace FlagMap

variable {α : Type*} (M : FlagMap α)

theorem nonempty_vertexOrientation [Finite α] : Nonempty (VertexOrientation M) := by
  obtain ⟨side, h1, h2⟩ := M.exists_vertexParity
  exact ⟨⟨side, h1, h2⟩⟩

/-- Choose local directions at vertices. This choice is not a choice of
orientation of the whole surface. -/
noncomputable def chooseVertexOrientation [Finite α] : VertexOrientation M :=
  Classical.choice M.nonempty_vertexOrientation

noncomputable def vertexPresentation [Finite α] : VertexPresentation.Data M.Halfedge :=
  M.chooseVertexOrientation.presentation

noncomputable def vertexPresentationEquiv [Finite α] : α ≃ M.vertexPresentation.Flag :=
  M.chooseVertexOrientation.flagEquiv

noncomputable def vertexPresentationIso [Finite α] :
    FlagIso M M.vertexPresentation.flagMap := M.chooseVertexOrientation.presentationIso

theorem vertexPresentation_connected [Finite α] (hM : M.system.IsConnected) :
    M.vertexPresentation.IsConnected :=
  M.chooseVertexOrientation.presentation_connected hM

theorem vertexPresentation_card_vertices [Finite α] :
    Nat.card M.vertexPresentation.RotationOrbit = Nat.card M.Vertex :=
  M.chooseVertexOrientation.card_vertex_orbit.symm

theorem vertexPresentation_face_iff [Finite α] (f g : α) :
    M.faceSetoid f g ↔ M.vertexPresentation.flagMap.faceSetoid
      (M.vertexPresentationEquiv f) (M.vertexPresentationEquiv g) :=
  M.chooseVertexOrientation.face_iff f g

/-- Every finite flag map has an actual vertex-rotation presentation. No
uniqueness modulo relabeling is asserted: local directions can be reversed. -/
theorem exists_vertexPresentation [Finite α] :
    ∃ (P : VertexPresentation.Data M.Halfedge) (e : α ≃ P.Flag),
      (∀ f, e (M.r0 f) = P.edgeMove (e f)) ∧
      (∀ f, e (M.r1 f) = P.cornerMove (e f)) ∧
      (∀ f, e (M.r2 f) = P.halfedgeMove (e f)) :=
  ⟨M.vertexPresentation, M.vertexPresentationEquiv,
    M.chooseVertexOrientation.flagEquiv_r0,
    M.chooseVertexOrientation.flagEquiv_r1,
    M.chooseVertexOrientation.flagEquiv_r2⟩

end FlagMap

end GinibreProducts.Ribbon
