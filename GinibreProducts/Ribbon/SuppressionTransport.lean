import GinibreProducts.Ribbon.FlagSuppressionReduction
import GinibreProducts.Ribbon.PruningCorners

/-!
# Actual side ownership under degree-two suppression

A side of the old ribbon retracts to a side of the spliced ribbon.  At the
removed vertex its old endpoint crosses its own old side to the retained
endpoint.  Composing these literal quotient maps assigns every chain corner
to its side.  Together with leaf pruning this gives the full corner ownership
convention, including retained corners and every visit to a loop vertex.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

noncomputable section

namespace FlagMap.LocalSuppressionData

variable {α : Type*} {M : FlagMap α} (D : M.LocalSuppressionData)

theorem retract_side_r0 (f : α) :
    D.map.sideSetoid (D.retract f) (D.retract (M.r0 f)) := by
  classical
  change D.retract f = D.retract (M.r0 f) ∨
    D.map.r0 (D.retract f) = D.retract (M.r0 f)
  by_cases hf : D.center f
  · apply Or.inl
    apply Subtype.ext
    rw [D.retract_val_of_center f hf,
      D.retract_val_of_not_center _ (D.external f hf)]
  · by_cases hg : D.center (M.r0 f)
    · apply Or.inl
      apply Subtype.ext
      rw [D.retract_val_of_not_center f hf, D.retract_val_of_center _ hg,
        M.involutive0]
    · apply Or.inr
      apply Subtype.ext
      change D.raw0 (D.retract f).val = (D.retract (M.r0 f)).val
      rw [D.retract_val_of_not_center f hf, D.raw0_of_not_center f hg,
        D.retract_val_of_not_center _ hg]

def sideFromOld : M.Side → D.map.Side :=
  Quotient.lift (fun f => Quotient.mk D.map.sideSetoid (D.retract f)) (by
    intro f g h
    apply Quotient.sound
    change f = g ∨ M.r0 f = g at h
    rcases h with rfl | rfl
    · exact D.map.sideSetoid.refl _
    · exact D.retract_side_r0 f)

@[simp] theorem sideFromOld_mk_alive (f : D.Alive) :
    D.sideFromOld (Quotient.mk M.sideSetoid f.val) =
      Quotient.mk D.map.sideSetoid f := by
  change Quotient.mk D.map.sideSetoid (D.retract f.val) = _
  rw [D.retract_alive]

theorem sideFromOld_face (s : M.Side) :
    D.map.sideFace (D.sideFromOld s) = D.faceEquiv (M.sideFace s) := by
  induction s using Quotient.inductionOn with
  | h f => rfl

end FlagMap.LocalSuppressionData

/-- The concrete side quotient maps carried through actual degree-two splices. -/
structure RibbonSuppressionTransport (F H : FiniteOrientedRibbon) where
  inclusion : H.Flag ↪ F.Flag
  corner : ∀ f, inclusion (H.map.r1 f) = F.map.r1 (inclusion f)
  strip : ∀ f, inclusion (H.map.r2 f) = F.map.r2 (inclusion f)
  orientation : ∀ f, H.orientation.endpoint f = F.orientation.endpoint (inclusion f)
  faces : F.map.Face ≃ H.map.Face
  sides : F.map.Side → H.map.Side
  side_face : ∀ s, H.map.sideFace (sides s) = faces (F.map.sideFace s)
  side_inclusion : ∀ f,
    sides (Quotient.mk F.map.sideSetoid (inclusion f)) =
      Quotient.mk H.map.sideSetoid f

namespace RibbonSuppressionTransport

variable {F H J : FiniteOrientedRibbon}

/-- The face equivalence and the literal surviving-flag inclusion belong to
the same transport witness. -/
theorem face_inclusion (a : RibbonSuppressionTransport F H) (f : H.Flag) :
    a.faces (Quotient.mk F.map.faceSetoid (a.inclusion f)) =
      Quotient.mk H.map.faceSetoid f := by
  have h := a.side_face (Quotient.mk F.map.sideSetoid (a.inclusion f))
  rw [a.side_inclusion] at h
  exact h.symm

def refl (F : FiniteOrientedRibbon) : RibbonSuppressionTransport F F where
  inclusion := Function.Embedding.refl _
  corner _ := rfl
  strip _ := rfl
  orientation _ := rfl
  faces := Equiv.refl _
  sides := id
  side_face _ := rfl
  side_inclusion _ := rfl

def trans (a : RibbonSuppressionTransport F H) (b : RibbonSuppressionTransport H J) :
    RibbonSuppressionTransport F J where
  inclusion :=
    ⟨fun f => a.inclusion (b.inclusion f),
      fun _ _ h => b.inclusion.injective (a.inclusion.injective h)⟩
  corner f := by
    change a.inclusion (b.inclusion (J.map.r1 f)) = F.map.r1 (a.inclusion (b.inclusion f))
    rw [b.corner, a.corner]
  strip f := by
    change a.inclusion (b.inclusion (J.map.r2 f)) = F.map.r2 (a.inclusion (b.inclusion f))
    rw [b.strip, a.strip]
  orientation f := by
    change J.orientation.endpoint f = F.orientation.endpoint (a.inclusion (b.inclusion f))
    rw [b.orientation, a.orientation]
  faces := a.faces.trans b.faces
  sides := b.sides ∘ a.sides
  side_face s := by
    change J.map.sideFace (b.sides (a.sides s)) = b.faces (a.faces (F.map.sideFace s))
    rw [b.side_face, a.side_face]
  side_inclusion f := by
    change b.sides (a.sides (Quotient.mk F.map.sideSetoid
      (a.inclusion (b.inclusion f)))) = Quotient.mk J.map.sideSetoid f
    rw [a.side_inclusion, b.side_inclusion]

theorem sides_surjective (a : RibbonSuppressionTransport F H) :
    Function.Surjective a.sides := by
  intro s
  obtain ⟨f, rfl⟩ := Quotient.exists_rep s
  exact ⟨Quotient.mk F.map.sideSetoid (a.inclusion f), a.side_inclusion f⟩

end RibbonSuppressionTransport

namespace FiniteOrientedRibbon

def suppressionTransport (F : FiniteOrientedRibbon) (D : F.map.LocalSuppressionData) :
    RibbonSuppressionTransport F (F.suppress D) where
  inclusion := ⟨Subtype.val, Subtype.val_injective⟩
  corner _ := rfl
  strip _ := rfl
  orientation _ := rfl
  faces := D.faceEquiv
  sides := D.sideFromOld
  side_face := D.sideFromOld_face
  side_inclusion := D.sideFromOld_mk_alive

end FiniteOrientedRibbon

theorem FlagSuppressionReduction.sideTransport {F H : FiniteOrientedRibbon}
    (red : FlagSuppressionReduction F H) : Nonempty (RibbonSuppressionTransport F H) := by
  induction red with
  | refl F => exact ⟨RibbonSuppressionTransport.refl F⟩
  | @step F H D E hcenter tail ih =>
      obtain ⟨t⟩ := ih
      exact ⟨(F.suppressionTransport D).trans t⟩

namespace RibbonPruningTransport

variable {F H J : FiniteOrientedRibbon} (t : RibbonPruningTransport F H)
    (u : RibbonSuppressionTransport H J)

/-- Original corners first contract their deleted trees, then follow their
actual side through every suppressed degree-two vertex. -/
def assignedReducedSide (c : F.map.Corner) : J.map.Side :=
  u.sides (t.assignedSide c)

theorem assignedReducedSide_face (c : F.map.Corner) :
    J.map.sideFace (t.assignedReducedSide u c) =
      u.faces (t.faces (F.map.cornerFace c)) := by
  rw [assignedReducedSide, u.side_face, t.assignedSide_face]

/-- One actual original retained corner for each final reduced side. -/
def reducedRetainedCorner (s : J.map.Side) : F.map.Corner :=
  Quotient.mk F.map.cornerSetoid
    (t.inclusion (u.inclusion (J.orientation.sideStartEquiv s).val))

theorem assignedReducedSide_retainedCorner (s : J.map.Side) :
    t.assignedReducedSide u (t.reducedRetainedCorner u s) = s := by
  let f := J.orientation.sideStartEquiv s
  have hfalse : H.orientation.endpoint (u.inclusion f.val) = false := by
    rw [← u.orientation]
    exact f.property
  change u.sides (H.orientation.cornerFollowingSideEquiv
    (t.corners (Quotient.mk F.map.cornerSetoid (t.inclusion (u.inclusion f.val))))) = s
  rw [t.corner_inclusion,
    H.orientation.cornerFollowingSideEquiv_start ⟨u.inclusion f.val, hfalse⟩,
    u.side_inclusion]
  exact J.orientation.sideStartEquiv.symm_apply_apply s

theorem reducedRetainedCorner_injective : Function.Injective (t.reducedRetainedCorner u) :=
  Function.LeftInverse.injective (t.assignedReducedSide_retainedCorner u)

end RibbonPruningTransport
end
end GinibreProducts.Ribbon
