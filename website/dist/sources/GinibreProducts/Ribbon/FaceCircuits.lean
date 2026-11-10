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

theorem normalizedStart_sameCycle_r1 (f : α) :
    O.boundaryStep.SameCycle (O.normalizedStart f) (O.normalizedStart (M.r1 f)) := by
  have hrefl := Equiv.Perm.SameCycle.refl O.boundaryStep (O.normalizedStart f)
  cases hf : O.endpoint f
  · have h : O.normalizedStart (M.r1 f) = O.boundaryStep.symm (O.normalizedStart f) :=
      Subtype.ext (by simp [normalizedStart, InvolutionPairColoring.start, O.corner, hf])
    rw [h]
    exact hrefl.symm_apply_right
  · have h : O.normalizedStart (M.r1 f) = O.boundaryStep (O.normalizedStart f) :=
      Subtype.ext (by simpa [normalizedStart, InvolutionPairColoring.start, O.corner, hf]
        using (M.involutive0 f).symm)
    rw [h]
    exact hrefl.apply_right

theorem sameCycle_normalizedStart_of_face {f g : α} (h : M.faceSetoid f g) :
    O.boundaryStep.SameCycle (O.normalizedStart f) (O.normalizedStart g) := by
  letI : IsEquiv O.StartFlag O.boundaryStep.SameCycle :=
    (Equiv.Perm.SameCycle.setoid O.boundaryStep).iseqv.isEquiv
  refine Relation.EqvGen.eqvGen_le (r' := Function.onFun O.boundaryStep.SameCycle
    O.normalizedStart) ?_ h
  rintro a _ (rfl | rfl)
  · change O.boundaryStep.SameCycle (O.normalizedStart a) (O.normalizedStart (M.r0 a))
    rw [O.normalizedStart_r0]
  · exact O.normalizedStart_sameCycle_r1 a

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
  simpa only [hn] using O.boundaryStep_pow_same_face f n

theorem face_iff_boundaryStep_sameCycle [Finite α] (f g : O.StartFlag) :
    M.faceSetoid f.val g.val ↔ O.boundaryStep.SameCycle f g := by
  constructor
  · intro h
    simpa only [O.normalizedStart_start] using O.sameCycle_normalizedStart_of_face h
  · exact O.face_of_sameCycle

theorem boundaryStep_reaches_of_face [Finite α] (f g : O.StartFlag)
    (h : M.faceSetoid f.val g.val) :
    ∃ n : ℕ, O.boundaryStep^[n] f = g := by
  obtain ⟨n, _, hn⟩ := ((O.face_iff_boundaryStep_sameCycle f g).mp h).exists_pow_eq'
  exact ⟨n, by simpa only [Equiv.Perm.coe_pow] using hn⟩

end GinibreProducts.Ribbon.FaceOrientation
