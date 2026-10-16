import GinibreProducts.Ribbon.SignedLeaf
import GinibreProducts.Ribbon.SignedRelabel
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# The actual cyclic order after deleting an adjacent pair

Re-root the old cyclic boundary at the first deleted side and remove
positions zero and one.  Every survivor retains its order.  In particular
the literal successor supplied by the ribbon leaf splice becomes addition
by one on the smaller cyclic boundary.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SignedPairing

noncomputable section

variable {M : ℕ}

local instance : NeZero (2 + M) := ⟨by omega⟩

def cyclicNext (N : ℕ) : Equiv.Perm (ZMod N) where
  toFun x := x + 1
  invFun x := x - 1
  left_inv x := by simp
  right_inv x := by simp

@[simp] theorem cyclicNext_apply (N : ℕ) (x : ZMod N) : cyclicNext N x = x + 1 := rfl

variable (P : SignedPairing (ZMod (2 + M))) (a : ZMod (2 + M))
    (hpair : P.partner a = a + 1)

include hpair

theorem cyclicSurvivor_offset_ge_two (s : P.SurvivingSide a) :
    2 ≤ (s.val - a).val := by
  have hzero : (s.val - a).val ≠ 0 := by
    intro h
    have hh := (ZMod.val_eq_zero (s.val - a)).mp h
    exact s.property.1 (sub_eq_zero.mp hh)
  have hone : (s.val - a).val ≠ 1 := by
    intro h
    have hh : s.val - a = 1 := by
      apply ZMod.val_injective (2 + M)
      rw [h, ZMod.val_one'' (show 2 + M ≠ 1 by omega)]
    apply s.property.2
    calc
      s.val = (s.val - a) + a := by abel
      _ = 1 + a := by rw [hh]
      _ = a + 1 := add_comm _ _
      _ = P.partner a := hpair.symm
  omega

/-- Delete positions zero and one after translating the actual first side
to zero.  No occurrence or supporting vertex is identified. -/
def cyclicSurvivorEquiv [NeZero M] : P.SurvivingSide a ≃ ZMod M where
  toFun s := ((s.val - a).val - 2 : ℕ)
  invFun b := ⟨a + ((b.val + 2 : ℕ) : ZMod (2 + M)), by
    have hb : b.val + 2 < 2 + M := by have := b.val_lt; omega
    constructor
    · intro h
      have hh := congrArg (fun z : ZMod (2 + M) => z - a) h
      have hc : (((b.val + 2 : ℕ) : ZMod (2 + M))).val = 0 := by
        simpa only [add_sub_cancel_left, sub_self, ZMod.val_zero] using
          congrArg ZMod.val hh
      rw [ZMod.val_natCast_of_lt hb] at hc
      omega
    · intro h
      rw [hpair] at h
      have hh := congrArg (fun z : ZMod (2 + M) => z - a) h
      have hc : (((b.val + 2 : ℕ) : ZMod (2 + M))).val = 1 := by
        simpa only [add_sub_cancel_left,
          ZMod.val_one'' (show 2 + M ≠ 1 by omega)] using
          congrArg ZMod.val hh
      rw [ZMod.val_natCast_of_lt hb] at hc
      omega⟩
  left_inv s := by
    apply Subtype.ext
    have hlow := P.cyclicSurvivor_offset_ge_two a hpair s
    have hhigh := (s.val - a).val_lt
    have hb : (s.val - a).val - 2 < M := by omega
    change a + (((((s.val - a).val - 2 : ℕ) : ZMod M).val + 2 : ℕ) :
      ZMod (2 + M)) = s.val
    rw [ZMod.val_natCast_of_lt hb]
    have he : (s.val - a).val - 2 + 2 = (s.val - a).val := by omega
    rw [he, ZMod.natCast_zmod_val]
    abel
  right_inv b := by
    have hb : b.val + 2 < 2 + M := by have := b.val_lt; omega
    change ((((a + (((b.val + 2 : ℕ) : ZMod (2 + M))) - a).val - 2 : ℕ) :
      ZMod M)) = b
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hb]
    simp only [Nat.add_sub_cancel, ZMod.natCast_zmod_val]

@[simp] theorem cyclicSurvivorEquiv_symm_val [NeZero M] (b : ZMod M) :
    ((P.cyclicSurvivorEquiv a hpair).symm b).val =
      a + (((b.val + 2 : ℕ) : ZMod (2 + M))) := rfl

/-- The restricted original pairing in the literal coordinates of the
smaller cyclic boundary. -/
def cyclicSurvivingPairing [NeZero M] : SignedPairing (ZMod M) :=
  (P.survivingPairing a).relabel (P.cyclicSurvivorEquiv a hpair)

/-- Each paired survivor shifts by exactly the two deleted occurrences.
This equality supplies the pairing transport for both directions of the
noncrossing induction. -/
theorem cyclicSurvivor_partner [NeZero M] (b : ZMod M) :
    P.partner (a + (((b.val + 2 : ℕ) : ZMod (2 + M)))) =
      a + (((((P.cyclicSurvivingPairing a hpair).partner b).val + 2 : ℕ) :
        ZMod (2 + M))) := by
  let e := P.cyclicSurvivorEquiv a hpair
  have h := (P.survivingPairing a).relabel_partner e (e.symm b)
  rw [e.apply_symm_apply] at h
  have hh := congrArg (fun z => (e.symm z).val) h
  rw [e.symm_apply_apply] at hh
  exact hh.symm

/-- The prescribed successor is transported literally, including the wrap
from the old last surviving side to the first surviving side. -/
theorem cyclicSurvivor_next [NeZero M]
    (D : (P.flagMap (cyclicNext (2 + M))).LocalLeafData)
    (hc : D.c = (a, true)) (b : ZMod M) :
    D.survivingNext a hc ((P.cyclicSurvivorEquiv a hpair).symm b) =
      (P.cyclicSurvivorEquiv a hpair).symm (b + 1) := by
  classical
  apply Subtype.ext
  rw [D.survivingNext_val]
  simp only [cyclicSurvivorEquiv_symm_val, cyclicNext_apply, hpair]
  have hb := b.val_lt
  by_cases hlast : b.val + 1 = M
  · have hbnext : b + 1 = (0 : ZMod M) := by
      rw [← ZMod.natCast_zmod_val b, ← Nat.cast_one, ← Nat.cast_add, hlast,
        ZMod.natCast_self]
    have hwrap : a + (((b.val + 2 : ℕ) : ZMod (2 + M))) + 1 = a := by
      have he : b.val + 2 + 1 = 2 + M := by omega
      calc
        a + (((b.val + 2 : ℕ) : ZMod (2 + M))) + 1 =
            a + (((b.val + 2 + 1 : ℕ) : ZMod (2 + M))) := by
          simp only [Nat.cast_add, Nat.cast_one, add_assoc]
        _ = a := by rw [he, ZMod.natCast_self, add_zero]
    rw [if_pos hwrap, hbnext]
    simp only [ZMod.val_zero, Nat.zero_add, Nat.cast_ofNat]
    simp only [add_assoc, one_add_one_eq_two]
  · have hlt : b.val + 1 < M := by omega
    have hbnext : (b + 1).val = b.val + 1 := by
      calc
        (b + 1).val = (((b.val + 1 : ℕ) : ZMod M)).val := by
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        _ = b.val + 1 := ZMod.val_natCast_of_lt hlt
    have hsmall : b.val + 2 + 1 < 2 + M := by omega
    have hnowrap : a + (((b.val + 2 : ℕ) : ZMod (2 + M))) + 1 ≠ a := by
      intro h
      have hh := congrArg (fun z : ZMod (2 + M) => z - a) h
      have he : (((b.val + 2 + 1 : ℕ) : ZMod (2 + M))) = 0 := by
        simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
          sub_self, add_assoc] using hh
      have hv := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt hsmall, ZMod.val_zero] at hv
      omega
    rw [if_neg hnowrap, hbnext]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc]
    abel

/-- Conjugating the actual inherited boundary successor gives the standard
cyclic successor on the smaller boundary. -/
theorem cyclicSurvivor_permCongr [NeZero M]
    (D : (P.flagMap (cyclicNext (2 + M))).LocalLeafData)
    (hc : D.c = (a, true)) :
    (P.cyclicSurvivorEquiv a hpair).permCongr (D.survivingNext a hc) = cyclicNext M := by
  ext b
  change (P.cyclicSurvivorEquiv a hpair)
      (D.survivingNext a hc ((P.cyclicSurvivorEquiv a hpair).symm b)) = b + 1
  rw [P.cyclicSurvivor_next a hpair D hc, Equiv.apply_symm_apply]

/-- An opposite-signed adjacent pair is an actual nonisolated ribbon leaf
when at least one pair of side occurrences survives. -/
def endLeafData_of_cyclic_adjacent [NeZero M]
    (hsign : P.transpose a ≠ P.transpose (P.partner a)) :
    (P.flagMap (cyclicNext (2 + M))).LocalLeafData where
  c := (a, true)
  leaf := (P.leaf_corner_end_iff (cyclicNext (2 + M)) a).mpr ⟨hpair, hsign⟩
  nonisolated h := by
    have hh := congrArg Prod.fst h
    change a - 1 = P.partner a at hh
    rw [hpair] at hh
    have hshort : (2 : ZMod (2 + M)) = 0 := by
      apply add_left_cancel (a := a)
      calc
        a + 2 = (a + 1) + 1 := by simp only [one_add_one_eq_two, add_assoc]
        _ = (a - 1) + 1 := congrArg (fun z : ZMod (2 + M) => z + 1) hh.symm
        _ = a + 0 := by rw [sub_add_cancel, add_zero]
    have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
    have hv : (2 : ℕ) = 0 := by
      simpa only [ZMod.val_ofNat_of_lt (show 2 < 2 + M by omega),
        ZMod.val_zero] using congrArg ZMod.val hshort
    exact Nat.succ_ne_zero 1 hv

@[simp] theorem endLeafData_of_cyclic_adjacent_c [NeZero M]
    (hsign : P.transpose a ≠ P.transpose (P.partner a)) :
    (P.endLeafData_of_cyclic_adjacent a hpair hsign).c = (a, true) := rfl

end
end GinibreProducts.Ribbon.SignedPairing
