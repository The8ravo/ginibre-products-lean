import GinibreProducts.Ribbon.CyclicLeafCoordinates
import GinibreProducts.Series.ContourLeaf

/-!
# Noncrossing under an actual cyclic leaf deletion

The first deleted side can be any occurrence on the boundary.  Translation
at that occurrence and the literal shift by two identify its survivors
with the smaller contour.  Both directions concern the actual partner map.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SignedPairing

open GinibreProducts.Series.TreeContour

noncomputable section

def cyclicTranslate (N : ℕ) (a : ZMod N) : ZMod N ≃ ZMod N where
  toFun x := x - a
  invFun x := x + a
  left_inv x := by simp
  right_inv x := by simp

def cyclicRotatedPairing {N : ℕ} (P : SignedPairing (ZMod N)) (a : ZMod N) :
    SignedPairing (ZMod N) := P.relabel (cyclicTranslate N a)

@[simp] theorem cyclicRotatedPairing_partner {N : ℕ}
    (P : SignedPairing (ZMod N)) (a x : ZMod N) :
    (P.cyclicRotatedPairing a).partner x = P.partner (x + a) - a := rfl

variable {M : ℕ} [NeZero M]

local instance : NeZero (2 + M) := ⟨by omega⟩

variable (P : SignedPairing (ZMod (2 + M))) (a : ZMod (2 + M))
    (hpair : P.partner a = a + 1)

/-- The actual surviving positions after the prefix pair, in increasing
order in the translated boundary. -/
def cyclicSurvivorPosition : ZMod M ↪ ZMod (2 + M) where
  toFun x := ((x.val + 2 : ℕ) : ZMod (2 + M))
  inj' x y h := by
    apply ZMod.val_injective M
    have hx : x.val + 2 < 2 + M := by have := x.val_lt; omega
    have hy : y.val + 2 < 2 + M := by have := y.val_lt; omega
    have hh := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at hh
    omega

@[simp] theorem cyclicSurvivorPosition_val (x : ZMod M) :
    (cyclicSurvivorPosition x).val = x.val + 2 :=
  ZMod.val_natCast_of_lt (by have := x.val_lt; omega)

theorem cyclicSurvivorPosition_strict (x y : ZMod M) :
    (cyclicSurvivorPosition x).val < (cyclicSurvivorPosition y).val ↔
      x.val < y.val := by
  simp only [cyclicSurvivorPosition_val, Nat.add_lt_add_iff_right]

theorem cyclicRotatedPairing_survivor (x : ZMod M) :
    (P.cyclicRotatedPairing a).partner (cyclicSurvivorPosition x) =
      cyclicSurvivorPosition ((P.cyclicSurvivingPairing a hpair).partner x) := by
  change P.partner ((((x.val + 2 : ℕ) : ZMod (2 + M))) + a) - a = _
  rw [add_comm _ a, P.cyclicSurvivor_partner a hpair x, add_sub_cancel_left]
  rfl

/-- Deleting the adjacent pair preserves noncrossing on every surviving
occurrence, with the order transported from the original boundary. -/
theorem noncrossing_cyclicSurvivor
    (hn : ∀ b c, ¬ Crossing b (P.partner b) c (P.partner c)) :
    ∀ b c, ¬ Crossing b ((P.cyclicSurvivingPairing a hpair).partner b)
      c ((P.cyclicSurvivingPairing a hpair).partner c) := by
  let T : Contour (2 + M) := ⟨P.partner, P.involutive, P.free, hn⟩
  have hrot : ∀ b c, ¬ Crossing b ((P.cyclicRotatedPairing a).partner b)
      c ((P.cyclicRotatedPairing a).partner c) := (rotate a T).noncrossing
  intro b c h
  apply hrot (cyclicSurvivorPosition b) (cyclicSurvivorPosition c)
  rw [P.cyclicRotatedPairing_survivor a hpair b,
    P.cyclicRotatedPairing_survivor a hpair c]
  exact (crossing_embedding_iff cyclicSurvivorPosition cyclicSurvivorPosition_strict
    b _ c _).mpr h

/-- Inserting the actual adjacent pair preserves noncrossing.  The old
matching is not assumed noncrossing in this direction. -/
theorem noncrossing_of_cyclicSurvivor
    (hn : ∀ b c, ¬ Crossing b ((P.cyclicSurvivingPairing a hpair).partner b)
      c ((P.cyclicSurvivingPairing a hpair).partner c)) :
    ∀ b c, ¬ Crossing b (P.partner b) c (P.partner c) := by
  let Q := P.cyclicSurvivingPairing a hpair
  let R := P.cyclicRotatedPairing a
  let T : Contour M := ⟨Q.partner, Q.involutive, Q.free, hn⟩
  let e := contourFinEquiv (2 + M)
  let p : Fin (2 + M) → Fin (2 + M) := fun x => e.symm (R.partner (e x))
  have hp : Function.Involutive p := by
    intro x
    change e.symm (R.partner (e (e.symm (R.partner (e x))))) = x
    rw [e.apply_symm_apply, R.involutive (e x), e.symm_apply_apply]
  have hzero : p 0 = 1 := by
    apply e.injective
    change e (e.symm (R.partner (e 0))) = e 1
    rw [e.apply_symm_apply]
    have he0 : e (0 : Fin (2 + M)) = 0 := by simp [e, contourFinEquiv]
    have he1 : e (1 : Fin (2 + M)) = 1 := by simp [e, contourFinEquiv]
    rw [he0, he1]
    change (P.cyclicRotatedPairing a).partner 0 = 1
    rw [cyclicRotatedPairing_partner, zero_add, hpair, add_sub_cancel_left]
  have hshift : ∀ x : Fin M,
      p (Fin.natAdd 2 x) = Fin.natAdd 2 (T.toLinear.partner x) := by
    intro x
    apply e.injective
    change e (e.symm (R.partner (e (Fin.natAdd 2 x)))) =
      e (Fin.natAdd 2 (T.toLinear.partner x))
    rw [e.apply_symm_apply]
    have hpos (y : Fin M) :
        e (Fin.natAdd 2 y) = cyclicSurvivorPosition (contourFinEquiv M y) := by
      apply ZMod.val_injective (2 + M)
      simp only [e, contourFinEquiv_val, cyclicSurvivorPosition_val, Fin.val_natAdd]
      omega
    have hpT : contourFinEquiv M (T.toLinear.partner x) =
        Q.partner (contourFinEquiv M x) :=
      (contourFinEquiv M).apply_symm_apply _
    calc
      R.partner (e (Fin.natAdd 2 x)) =
          R.partner (cyclicSurvivorPosition (contourFinEquiv M x)) :=
        congrArg R.partner (hpos x)
      _ = cyclicSurvivorPosition (Q.partner (contourFinEquiv M x)) :=
        P.cyclicRotatedPairing_survivor a hpair _
      _ = cyclicSurvivorPosition (contourFinEquiv M (T.toLinear.partner x)) := by rw [hpT]
      _ = e (Fin.natAdd 2 (T.toLinear.partner x)) := (hpos _).symm
  have hlinear := noncrossing_of_prefix_leaf p hp hzero T.toLinear hshift
  have hrot : ∀ b c, ¬ Crossing b (R.partner b) c (R.partner c) := by
    apply noncrossing_of_linear R.partner R.involutive
    intro b c h
    apply hlinear (e.symm b) (e.symm c)
    change (e.symm b).val < (e.symm c).val ∧
      (e.symm c).val < (e.symm (R.partner (e (e.symm b)))).val ∧
      (e.symm (R.partner (e (e.symm b)))).val <
        (e.symm (R.partner (e (e.symm c)))).val
    simpa only [e, Equiv.apply_symm_apply, contourFinEquiv_symm_val] using h
  intro b c h
  apply hrot (b - a) (c - a)
  simp only [R, cyclicRotatedPairing_partner, sub_add_cancel]
  simpa only [sub_eq_add_neg] using
    (crossing_add_right_iff b (P.partner b) c (P.partner c) (-a)).mpr h

theorem noncrossing_cyclicSurvivor_iff :
    (∀ b c, ¬ Crossing b ((P.cyclicSurvivingPairing a hpair).partner b)
      c ((P.cyclicSurvivingPairing a hpair).partner c)) ↔
      (∀ b c, ¬ Crossing b (P.partner b) c (P.partner c)) :=
  ⟨P.noncrossing_of_cyclicSurvivor a hpair, P.noncrossing_cyclicSurvivor a hpair⟩

end
end GinibreProducts.Ribbon.SignedPairing
