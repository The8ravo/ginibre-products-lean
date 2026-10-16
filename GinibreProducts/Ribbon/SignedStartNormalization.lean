import GinibreProducts.Ribbon.SignedRawColoring
import GinibreProducts.Ribbon.StartPresentation

/-! Recovering a literal signed pairing from its own prescribed starts
keeps the actual partner and the two individual transpose signs. -/

set_option autoImplicit false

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

private theorem start_pairing_ext {β : Type*} {A B : SignedPairing β}
    (hp : A.partner = B.partner) (ht : A.transpose = B.transpose) : A = B := by
  cases A
  cases B
  cases hp
  cases ht
  rfl

theorem startPairing_rawColoring_relabel :
    (P.faceOrientation next).startPairing (P.rawColoring next) =
      P.relabel (P.startFlagEquiv next) := by
  apply start_pairing_ext
  · apply Equiv.ext
    intro f
    obtain ⟨a, rfl⟩ := (P.startFlagEquiv next).surjective f
    rw [P.startPairing_partner_startFlag, P.relabel_partner]
  · funext f
    obtain ⟨a, rfl⟩ := (P.startFlagEquiv next).surjective f
    simp only [FaceOrientation.startPairing_transpose, P.rawColoring_startFlag,
      P.relabel_transpose]
    rfl

end GinibreProducts.Ribbon.SignedPairing
