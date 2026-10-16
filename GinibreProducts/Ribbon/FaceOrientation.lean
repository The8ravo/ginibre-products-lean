import GinibreProducts.Ribbon.Flags

/-!
# Prescribed orientations of ribbon face circuits

A choice of direction on each face is a two-colouring of its endpoint
flags: both the side move and the corner move reverse the colour.  The
oriented boundary step `r1 ∘ r0` preserves it.  No condition is imposed on
the strip move `r2`, so this structure allows real twisted gluings.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

/-- The two endpoint roles determined by the prescribed face directions. -/
structure FaceOrientation {α : Type*} (M : FlagMap α) where
  endpoint : α → Bool
  along : ∀ f, endpoint (M.r0 f) = !(endpoint f)
  corner : ∀ f, endpoint (M.r1 f) = !(endpoint f)

namespace FaceOrientation

variable {α : Type*} {M : FlagMap α} (O : FaceOrientation M)

/-- One chosen endpoint occurrence of each oriented side. -/
abbrev StartFlag := {f : α // O.endpoint f = false}

/-- Traverse one side, then the corner immediately following it. -/
def boundaryStep : Equiv.Perm O.StartFlag where
  toFun f := ⟨M.r1 (M.r0 f.val), by
    rw [O.corner, O.along]
    simp [f.property]⟩
  invFun f := ⟨M.r0 (M.r1 f.val), by
    rw [O.along, O.corner]
    simp [f.property]⟩
  left_inv f := Subtype.ext (by
    change M.r0 (M.r1 (M.r1 (M.r0 f.val))) = f.val
    rw [M.involutive1, M.involutive0])
  right_inv f := Subtype.ext (by
    change M.r1 (M.r0 (M.r0 (M.r1 f.val))) = f.val
    rw [M.involutive0, M.involutive1])

@[simp] theorem boundaryStep_val (f : O.StartFlag) :
    (O.boundaryStep f).val = M.r1 (M.r0 f.val) := rfl

@[simp] theorem boundaryStep_symm_val (f : O.StartFlag) :
    (O.boundaryStep.symm f).val = M.r0 (M.r1 f.val) := rfl

/-- The oriented step remains on the same actual face. -/
theorem boundaryStep_same_face (f : O.StartFlag) :
    M.faceSetoid f.val (O.boundaryStep f).val :=
  M.faceSetoid.trans (M.face_r0 f.val) (M.face_r1 (M.r0 f.val))

end FaceOrientation

namespace SignedPairing

variable {α : Type*} (P : SignedPairing α) (next : Equiv.Perm α)

/-- The literal prescribed orientation of the polygon circuits. -/
def faceOrientation : FaceOrientation (P.flagMap next) where
  endpoint f := f.2
  along f := rfl
  corner f := by
    rcases f with ⟨a, b⟩
    cases b <;> rfl

def startFlagEquiv : α ≃ (P.faceOrientation next).StartFlag where
  toFun a := ⟨(a, false), rfl⟩
  invFun f := f.val.1
  left_inv _ := rfl
  right_inv f := by
    apply Subtype.ext
    rcases f with ⟨⟨a, b⟩, hb⟩
    change b = false at hb
    subst b
    rfl

/-- The abstract oriented step is exactly the supplied labelled successor. -/
theorem boundaryStep_startFlag (a : α) :
    (P.faceOrientation next).boundaryStep (P.startFlagEquiv next a) =
      P.startFlagEquiv next (next a) := rfl

end SignedPairing

end GinibreProducts.Ribbon
