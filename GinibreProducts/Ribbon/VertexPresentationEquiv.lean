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

/-- The incidence-preserving equivalence to the extracted presentation. -/
noncomputable def presentationIso : FlagIso M O.presentation.flagMap where
  equiv := O.flagEquiv
  map0 := O.flagEquiv_r0
  map1 := O.flagEquiv_r1
  map2 := O.flagEquiv_r2

/-- Original vertices correspond to actual cycles of the extracted rotation. -/
noncomputable def vertexOrbitEquiv : M.Vertex ≃ O.presentation.RotationOrbit :=
  O.presentationIso.vertexEquiv.trans O.presentation.vertexEquiv

theorem card_vertex_orbit :
    Nat.card M.Vertex = Nat.card O.presentation.RotationOrbit :=
  Nat.card_congr O.vertexOrbitEquiv

theorem presentation_connected (hM : M.system.IsConnected) :
    O.presentation.IsConnected :=
  O.presentation.isConnected_iff_flagMap.mpr (O.presentationIso.isConnected_map hM)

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

noncomputable def vertexPresentationIso [Finite α] :
    FlagIso M M.vertexPresentation.flagMap := M.chooseVertexOrientation.presentationIso

theorem vertexPresentation_connected [Finite α] (hM : M.system.IsConnected) :
    M.vertexPresentation.IsConnected :=
  M.chooseVertexOrientation.presentation_connected hM

theorem vertexPresentation_card_vertices [Finite α] :
    Nat.card M.vertexPresentation.RotationOrbit = Nat.card M.Vertex :=
  M.chooseVertexOrientation.card_vertex_orbit.symm

end FlagMap

namespace VertexPresentation

variable {D D' : Type*}

/-- Conjugate a dart permutation along a change of label type. -/
def transportPerm (e : D ≃ D') (q : Equiv.Perm D) : Equiv.Perm D' :=
  (e.symm.trans q).trans e

@[simp] theorem transportPerm_apply (e : D ≃ D') (q : Equiv.Perm D)
    (d : D') : transportPerm e q d = e (q (e.symm d)) := rfl

@[simp] theorem transportPerm_symm_apply (e : D ≃ D') (q : Equiv.Perm D)
    (d : D') : (transportPerm e q).symm d = e (q.symm (e.symm d)) := rfl

/-- Transport vertex rotation, edge pairing, and twists to new dart labels. -/
def transportPresentation (e : D ≃ D') (P : Data D) : Data D' where
  rotation := transportPerm e P.rotation
  partner := transportPerm e P.partner
  partner_involutive := by
    intro d
    simp only [transportPerm_apply, Equiv.symm_apply_apply]
    rw [P.partner_involutive (e.symm d), Equiv.apply_symm_apply]
  partner_free := by
    intro d h
    have h' : P.partner (e.symm d) = e.symm d := by
      apply e.injective
      simpa only [transportPerm_apply, Equiv.apply_symm_apply] using h
    exact P.partner_free (e.symm d) h'
  twist d := P.twist (e.symm d)
  twist_partner := by
    intro d
    simp only [transportPerm_apply, Equiv.symm_apply_apply,
      P.twist_partner]

/-- The induced equivalence on both flags over a dart. -/
def flagChart (e : D ≃ D') : D × Bool ≃ D' × Bool :=
  e.prodCongr (Equiv.refl Bool)

@[simp] theorem flagChart_apply (e : D ≃ D') (d : D) (b : Bool) :
    flagChart e (d, b) = (e d, b) := rfl

/-- Relabeling darts gives an isomorphism of the full three-involution flag
maps, including twist data. -/
def transportIso (e : D ≃ D') (P : Data D) :
    FlagIso P.flagMap (transportPresentation e P).flagMap where
  equiv := flagChart e
  map0 := by
    rintro ⟨d, b⟩
    change (e (P.partner d), Bool.xor b (P.twist d)) =
      (e (P.partner (e.symm (e d))),
        Bool.xor b (P.twist (e.symm (e d))))
    simp only [Equiv.symm_apply_apply]
  map1 := by
    rintro ⟨d, b⟩
    cases b
    · change (e (P.rotation.symm d), true) =
        ((transportPerm e P.rotation).symm (e d), true)
      simp only [transportPerm_symm_apply, Equiv.symm_apply_apply]
    · change (e (P.rotation d), false) =
        (transportPerm e P.rotation (e d), false)
      simp only [transportPerm_apply, Equiv.symm_apply_apply]
  map2 := by
    rintro ⟨d, b⟩
    rfl

end VertexPresentation

end GinibreProducts.Ribbon
