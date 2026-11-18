import GinibreProducts.Ribbon.Flags
import GinibreProducts.Ribbon.FlagMultigraph

/-! Isomorphisms of flag maps preserve the three flag moves and their orbits. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

private theorem twoMove_map {α β : Type*}
    (p q : Equiv.Perm α) (u v : Equiv.Perm β) (f : α → β)
    (hp : ∀ x, f (p x) = u (f x)) (hq : ∀ x, f (q x) = v (f x))
    {x y : α} (h : twoMoveSetoid p q x y) :
    twoMoveSetoid u v (f x) (f y) := by
  letI : IsEquiv β (twoMoveSetoid u v).r := (twoMoveSetoid u v).iseqv.isEquiv
  refine Relation.EqvGen.eqvGen_le (r := fun a b => p a = b ∨ q a = b)
    (r' := Function.onFun (twoMoveSetoid u v).r f) ?_ h
  rintro a _ (rfl | rfl)
  · exact Relation.EqvGen.rel _ _ (Or.inl (hp a).symm)
  · exact Relation.EqvGen.rel _ _ (Or.inr (hq a).symm)

private def twoMoveEquiv {α β : Type*}
    (p q : Equiv.Perm α) (u v : Equiv.Perm β) (e : α ≃ β)
    (hp : ∀ x, e (p x) = u (e x)) (hq : ∀ x, e (q x) = v (e x)) :
    Quotient (twoMoveSetoid p q) ≃ Quotient (twoMoveSetoid u v) :=
  Quotient.congr e (by
    intro x y
    constructor
    · exact twoMove_map p q u v e hp hq
    · intro h
      have hh := twoMove_map u v p q e.symm
        (Function.Semiconj.inverse_left hp e.left_inv e.right_inv)
        (Function.Semiconj.inverse_left hq e.left_inv e.right_inv) h
      simpa only [e.symm_apply_apply] using hh)

private def involutionEquiv {α β : Type*}
    (p : Equiv.Perm α) (q : Equiv.Perm β)
    (hp : Function.Involutive p) (hq : Function.Involutive q) (e : α ≃ β)
    (he : ∀ f, e (p f) = q (e f)) :
    Quotient (involutionSetoid p hp) ≃ Quotient (involutionSetoid q hq) :=
  Quotient.congr e (by
    intro f g
    change (f = g ∨ p f = g) ↔ (e f = e g ∨ q (e f) = e g)
    simp only [← he, e.injective.eq_iff])

/-- An equivalence preserving endpoint, corner, and strip moves. -/
structure FlagIso {α β : Type*} (M : FlagMap α) (N : FlagMap β) where
  equiv : α ≃ β
  map0 : ∀ f, equiv (M.r0 f) = N.r0 (equiv f)
  map1 : ∀ f, equiv (M.r1 f) = N.r1 (equiv f)
  map2 : ∀ f, equiv (M.r2 f) = N.r2 (equiv f)

namespace FlagIso

variable {α β γ : Type*} {M : FlagMap α} {N : FlagMap β} {P : FlagMap γ}

def refl (M : FlagMap α) : FlagIso M M where
  equiv := Equiv.refl α
  map0 _ := rfl
  map1 _ := rfl
  map2 _ := rfl

def symm (e : FlagIso M N) : FlagIso N M where
  equiv := e.equiv.symm
  map0 := Function.Semiconj.inverse_left e.map0 e.equiv.left_inv e.equiv.right_inv
  map1 := Function.Semiconj.inverse_left e.map1 e.equiv.left_inv e.equiv.right_inv
  map2 := Function.Semiconj.inverse_left e.map2 e.equiv.left_inv e.equiv.right_inv

def trans (e : FlagIso M N) (f : FlagIso N P) : FlagIso M P where
  equiv := e.equiv.trans f.equiv
  map0 := Function.Semiconj.trans e.map0 f.map0
  map1 := Function.Semiconj.trans e.map1 f.map1
  map2 := Function.Semiconj.trans e.map2 f.map2

variable (e : FlagIso M N)

include e

def vertexEquiv : M.Vertex ≃ N.Vertex :=
  twoMoveEquiv M.r1 M.r2 N.r1 N.r2 e.equiv e.map1 e.map2

def edgeEquiv : M.Edge ≃ N.Edge :=
  twoMoveEquiv M.r0 M.r2 N.r0 N.r2 e.equiv e.map0 e.map2

def faceEquiv : M.Face ≃ N.Face :=
  twoMoveEquiv M.r0 M.r1 N.r0 N.r1 e.equiv e.map0 e.map1

def halfedgeEquiv : M.Halfedge ≃ N.Halfedge :=
  involutionEquiv M.r2 N.r2 M.involutive2 N.involutive2 e.equiv e.map2

def sideEquiv : M.Side ≃ N.Side :=
  involutionEquiv M.r0 N.r0 M.involutive0 N.involutive0 e.equiv e.map0

def cornerEquiv : M.Corner ≃ N.Corner :=
  involutionEquiv M.r1 N.r1 M.involutive1 N.involutive1 e.equiv e.map1

@[simp] theorem vertexEquiv_mk (f : α) :
    e.vertexEquiv (Quotient.mk M.vertexSetoid f) =
      Quotient.mk N.vertexSetoid (e.equiv f) := rfl

@[simp] theorem edgeEquiv_mk (f : α) :
    e.edgeEquiv (Quotient.mk M.edgeSetoid f) =
      Quotient.mk N.edgeSetoid (e.equiv f) := rfl

@[simp] theorem faceEquiv_mk (f : α) :
    e.faceEquiv (Quotient.mk M.faceSetoid f) =
      Quotient.mk N.faceSetoid (e.equiv f) := rfl

@[simp] theorem halfedgeEquiv_mk (f : α) :
    e.halfedgeEquiv (Quotient.mk M.halfedgeSetoid f) =
      Quotient.mk N.halfedgeSetoid (e.equiv f) := rfl

@[simp] theorem sideEquiv_mk (f : α) :
    e.sideEquiv (Quotient.mk M.sideSetoid f) =
      Quotient.mk N.sideSetoid (e.equiv f) := rfl

@[simp] theorem cornerEquiv_mk (f : α) :
    e.cornerEquiv (Quotient.mk M.cornerSetoid f) =
      Quotient.mk N.cornerSetoid (e.equiv f) := rfl

theorem sideFace_compat (s : M.Side) :
    e.faceEquiv (M.sideFace s) = N.sideFace (e.sideEquiv s) :=
  Quotient.inductionOn s (fun _ => rfl)

theorem sideEdge_compat (s : M.Side) :
    e.edgeEquiv (M.sideEdge s) = N.sideEdge (e.sideEquiv s) :=
  Quotient.inductionOn s (fun _ => rfl)

theorem cornerFace_compat (c : M.Corner) :
    e.faceEquiv (M.cornerFace c) = N.cornerFace (e.cornerEquiv c) :=
  Quotient.inductionOn c (fun _ => rfl)

theorem halfedgeVertex_compat (d : M.Halfedge) :
    e.vertexEquiv (M.halfedgeVertex d) =
      N.halfedgeVertex (e.halfedgeEquiv d) :=
  Quotient.inductionOn d (fun _ => rfl)

theorem halfedgeFlip_compat (d : M.Halfedge) :
    e.halfedgeEquiv (M.halfedgeFlip d) =
      N.halfedgeFlip (e.halfedgeEquiv d) :=
  Quotient.inductionOn d (fun f => congrArg (Quotient.mk N.halfedgeSetoid) (e.map0 f))

/-- The directed face step is preserved as an actual flag occurrence. -/
theorem map_faceStep (f : α) :
    e.equiv (M.r1 (M.r0 f)) = N.r1 (N.r0 (e.equiv f)) := by
  rw [e.map1, e.map0]

theorem map_generator (i : Fin 3) (f : α) :
    e.equiv (M.system.generator i f) = N.system.generator i (e.equiv f) := by
  exact Fin.cases (e.map0 f) (Fin.cases (e.map1 f) (fun _ => e.map2 f)) i

theorem connected_map {f g : α} (h : M.system.Connected f g) :
    N.system.Connected (e.equiv f) (e.equiv g) :=
  M.system.connected_map N.system e.equiv e.map_generator h

theorem isConnected_map (hM : M.system.IsConnected) : N.system.IsConnected := by
  intro f g
  have h := e.connected_map (hM (e.equiv.symm f) (e.equiv.symm g))
  simpa only [Equiv.apply_symm_apply] using h

end FlagIso

end GinibreProducts.Ribbon
