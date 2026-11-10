import GinibreProducts.Ribbon.OrientedPresentation
import GinibreProducts.Ribbon.StartPresentation

set_option autoImplicit false

/-!
# The literal raw endpoint coloring of a signed pairing

The row and column roles come from the supplied transpose signs.  They
are reversed along a side and preserved across its actual paired strip.
-/


namespace GinibreProducts.Ribbon.SignedPairing

variable {α : Type*} (P : SignedPairing α) (next : Equiv.Perm α)

def rawColoring : RawEndpointColoring (P.flagMap next) where
  raw := P.rawEndpoint
  along f := by
    rcases f with ⟨a, b⟩
    change Bool.xor (!b) (P.transpose a) = !(Bool.xor b (P.transpose a))
    cases b <;> cases P.transpose a <;> rfl
  strip := P.rawEndpoint_across

@[simp] theorem rawColoring_start (a : α) :
    (P.rawColoring next).raw (a, false) = P.transpose a := by
  change Bool.xor false (P.transpose a) = P.transpose a
  exact Bool.false_xor _

@[simp] theorem rawColoring_end (a : α) :
    (P.rawColoring next).raw (a, true) = !(P.transpose a) := by
  change Bool.xor true (P.transpose a) = !(P.transpose a)
  cases P.transpose a <;> rfl

theorem rawColoring_startFlag (f : (P.faceOrientation next).StartFlag) :
    (P.rawColoring next).raw f.val = P.transpose f.val.1 := by
  change Bool.xor f.val.2 (P.transpose f.val.1) = P.transpose f.val.1
  have hf : f.val.2 = false := f.property
  rw [hf, Bool.false_xor]

end GinibreProducts.Ribbon.SignedPairing

/-! Recovering a literal signed pairing from its own prescribed starts
keeps the actual partner and the two individual transpose signs. -/


namespace GinibreProducts.Ribbon.SignedPairing

variable {α : Type*} (P : SignedPairing α) (next : Equiv.Perm α)

theorem startFlagEquiv_symm_boundaryStep (f : (P.faceOrientation next).StartFlag) :
    (P.startFlagEquiv next).symm ((P.faceOrientation next).boundaryStep f) =
      next ((P.startFlagEquiv next).symm f) := by
  obtain ⟨a, rfl⟩ := (P.startFlagEquiv next).surjective f
  rfl

theorem startPairing_partner_startFlag (R : RawEndpointColoring (P.flagMap next))
    (a : α) :
    ((P.faceOrientation next).startPairing R).partner (P.startFlagEquiv next a) =
      P.startFlagEquiv next (P.partner a) := by
  apply Subtype.ext
  rw [FaceOrientation.startPairing_partner_val]
  change (if Bool.xor (Bool.xor false (P.transpose a)) (P.transpose (P.partner a)) then
    (P.partner a, !(Bool.xor (Bool.xor false (P.transpose a))
      (P.transpose (P.partner a)))) else
    (P.partner a, Bool.xor (Bool.xor false (P.transpose a))
      (P.transpose (P.partner a)))) = (P.partner a, false)
  cases h : Bool.xor (Bool.xor false (P.transpose a)) (P.transpose (P.partner a)) <;>
    rfl

end GinibreProducts.Ribbon.SignedPairing
