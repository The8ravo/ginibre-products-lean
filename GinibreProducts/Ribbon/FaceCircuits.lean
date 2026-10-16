import GinibreProducts.Ribbon.OrientedCorners
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Actual faces are oriented boundary circuits

The prescribed endpoint roles select one start flag per side.  Two start
flags lie on the same actual face exactly when the literal boundary step
places them in the same permutation cycle.  The finite version gives a
forward iterate between any two occurrences of that face.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FaceOrientation

variable {α : Type*} {M : FlagMap α} (O : FaceOrientation M)

def normalizedStart (f : α) : O.StartFlag :=
  ⟨InvolutionPairColoring.start M.r0 O.endpoint f,
    InvolutionPairColoring.endpoint_start M.r0 O.endpoint O.along f⟩

theorem normalizedStart_r0 (f : α) :
    O.normalizedStart (M.r0 f) = O.normalizedStart f := by
  apply Subtype.ext
  exact InvolutionPairColoring.start_flip M.r0 M.involutive0 O.endpoint O.along f

@[simp] theorem normalizedStart_start (f : O.StartFlag) :
    O.normalizedStart f.val = f := by
  apply Subtype.ext
  exact InvolutionPairColoring.start_of_false M.r0 O.endpoint f.property

theorem normalizedStart_same_face (f : α) :
    M.faceSetoid f (O.normalizedStart f).val := by
  change M.faceSetoid f (InvolutionPairColoring.start M.r0 O.endpoint f)
  cases hf : O.endpoint f with
  | false =>
      rw [InvolutionPairColoring.start_of_false M.r0 O.endpoint hf]
  | true =>
      rw [InvolutionPairColoring.start_of_true M.r0 O.endpoint hf]
      exact M.face_r0 f

theorem normalizedStart_sameCycle_r1 (f : α) :
    O.boundaryStep.SameCycle (O.normalizedStart f) (O.normalizedStart (M.r1 f)) := by
  cases hf : O.endpoint f with
  | false =>
      have h1 : O.endpoint (M.r1 f) = true := by rw [O.corner, hf]; rfl
      have hn : O.normalizedStart (M.r1 f) =
          O.boundaryStep.symm (O.normalizedStart f) := by
        apply Subtype.ext
        change InvolutionPairColoring.start M.r0 O.endpoint (M.r1 f) =
          M.r0 (M.r1 (InvolutionPairColoring.start M.r0 O.endpoint f))
        rw [InvolutionPairColoring.start_of_true M.r0 O.endpoint h1,
          InvolutionPairColoring.start_of_false M.r0 O.endpoint hf]
      rw [hn]
      exact (Equiv.Perm.SameCycle.refl O.boundaryStep (O.normalizedStart f)).symm_apply_right
  | true =>
      have h1 : O.endpoint (M.r1 f) = false := by rw [O.corner, hf]; rfl
      have hn : O.normalizedStart (M.r1 f) =
          O.boundaryStep (O.normalizedStart f) := by
        apply Subtype.ext
        change InvolutionPairColoring.start M.r0 O.endpoint (M.r1 f) =
          M.r1 (M.r0 (InvolutionPairColoring.start M.r0 O.endpoint f))
        rw [InvolutionPairColoring.start_of_false M.r0 O.endpoint h1,
          InvolutionPairColoring.start_of_true M.r0 O.endpoint hf, M.involutive0 f]
      rw [hn]
      exact (Equiv.Perm.SameCycle.refl O.boundaryStep (O.normalizedStart f)).apply_right

theorem sameCycle_normalizedStart_of_face {f g : α} (h : M.faceSetoid f g) :
    O.boundaryStep.SameCycle (O.normalizedStart f) (O.normalizedStart g) := by
  change Relation.EqvGen (fun f g => M.r0 f = g ∨ M.r1 f = g) f g at h
  induction h with
  | rel f g h =>
      rcases h with rfl | rfl
      · rw [O.normalizedStart_r0]
      · exact O.normalizedStart_sameCycle_r1 f
  | refl f => exact Equiv.Perm.SameCycle.refl _ _
  | symm f g _ ih => exact ih.symm
  | trans f g h _ _ hfg hgh => exact hfg.trans hgh

theorem boundaryStep_pow_same_face (f : O.StartFlag) (n : ℕ) :
    M.faceSetoid f.val ((O.boundaryStep ^ n) f).val := by
  induction n with
  | zero => exact M.faceSetoid.refl _
  | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact M.faceSetoid.trans ih (O.boundaryStep_same_face ((O.boundaryStep ^ n) f))

theorem face_of_sameCycle [Finite α] {f g : O.StartFlag}
    (h : O.boundaryStep.SameCycle f g) : M.faceSetoid f.val g.val := by
  obtain ⟨n, _, hn⟩ := h.exists_pow_eq'
  have hf := O.boundaryStep_pow_same_face f n
  rw [hn] at hf
  exact hf

theorem face_iff_boundaryStep_sameCycle [Finite α] (f g : O.StartFlag) :
    M.faceSetoid f.val g.val ↔ O.boundaryStep.SameCycle f g := by
  constructor
  · intro h
    simpa only [O.normalizedStart_start] using O.sameCycle_normalizedStart_of_face h
  · exact O.face_of_sameCycle

/-- The actual face quotient is the cycle quotient of the prescribed
boundary step, with the same individual side occurrences. -/
def faceCircuitEquiv [Finite α] :
    M.Face ≃ Quotient (Equiv.Perm.SameCycle.setoid O.boundaryStep) where
  toFun := Quotient.lift
    (fun f => Quotient.mk (Equiv.Perm.SameCycle.setoid O.boundaryStep) (O.normalizedStart f))
    (fun _ _ h => Quotient.sound (O.sameCycle_normalizedStart_of_face h))
  invFun := Quotient.lift (fun f : O.StartFlag => Quotient.mk M.faceSetoid f.val)
    (fun _ _ h => Quotient.sound (O.face_of_sameCycle h))
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h f => exact Quotient.sound (M.faceSetoid.symm (O.normalizedStart_same_face f))
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h f =>
        change Quotient.mk (Equiv.Perm.SameCycle.setoid O.boundaryStep)
          (O.normalizedStart f.val) = Quotient.mk _ f
        rw [O.normalizedStart_start]

theorem boundaryStep_reaches_of_face [Finite α] (f g : O.StartFlag)
    (h : M.faceSetoid f.val g.val) :
    ∃ n : ℕ, O.boundaryStep^[n] f = g := by
  obtain ⟨n, _, hn⟩ := ((O.face_iff_boundaryStep_sameCycle f g).mp h).exists_pow_eq'
  exact ⟨n, by simpa only [Equiv.Perm.coe_pow] using hn⟩

/-- A one-face ribbon has one literal oriented circuit. -/
theorem boundaryStep_reaches_of_oneFace [Finite α] (e : M.Face ≃ PUnit)
    (f g : O.StartFlag) : ∃ n : ℕ, O.boundaryStep^[n] f = g := by
  apply O.boundaryStep_reaches_of_face f g
  apply Quotient.exact
  exact e.injective (Subsingleton.elim _ _)

end GinibreProducts.Ribbon.FaceOrientation
