import GinibreProducts.Ribbon.SignedLeaf
import GinibreProducts.Ribbon.SignedRelabel
import GinibreProducts.Series.ContourGluing
import GinibreProducts.Ribbon.SignedPairingQuotients
import GinibreProducts.Ribbon.TreeRibbon
import Mathlib.Tactic.LinearCombination

/-!
# Signed trees and noncrossing cyclic boundaries

The literal cyclic boundary connects the flag map independently of its
pairing. Cutting a leaf gives the smaller cyclic contour used to identify
trees with the noncrossing opposite-sign pairings.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.SignedPairing

noncomputable section

variable {M : ℕ}

local instance : NeZero (2 + M) := ⟨by omega⟩

def cyclicNext (N : ℕ) : Equiv.Perm (ZMod N) := (Equiv.subRight 1).symm

@[simp] theorem cyclicNext_apply (N : ℕ) (x : ZMod N) : cyclicNext N x = x + 1 := rfl

variable (P : SignedPairing (ZMod (2 + M))) (a : ZMod (2 + M))
    (hpair : P.partner a = a + 1)

include hpair

theorem cyclicSurvivor_offset_ge_two (s : P.SurvivingSide a) :
    2 ≤ (s.val - a).val := by
  by_contra! h
  rcases (show (s.val - a).val = 0 ∨ (s.val - a).val = 1 by omega) with h₀ | h₁
  · exact s.property.1 (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h₀))
  · have hoff : s.val - a = 1 :=
      ZMod.val_injective _ (h₁.trans (ZMod.val_one'' (by omega)).symm)
    exact s.property.2 (calc
      s.val = 1 + a := sub_eq_iff_eq_add.mp hoff
      _ = P.partner a := (add_comm (1 : ZMod (2 + M)) a).trans hpair.symm)

/-- Delete positions zero and one after translating the actual first side
to zero.  No occurrence or supporting vertex is identified. -/
def cyclicSurvivorEquiv [NeZero M] : P.SurvivingSide a ≃ ZMod M where
  toFun s := ((s.val - a).val - 2 : ℕ)
  invFun b := ⟨a + ((b.val + 2 : ℕ) : ZMod (2 + M)), by
    have hval := ZMod.val_natCast_of_lt (n := 2 + M)
      (show b.val + 2 < 2 + M by have := b.val_lt; omega)
    constructor
    · intro h
      have hz : a + (((b.val + 2 : ℕ) : ZMod (2 + M))) = a + 0 := by
        simpa only [add_zero] using h
      have hv := congrArg ZMod.val (add_left_cancel hz)
      rw [hval, ZMod.val_zero] at hv
      omega
    · intro h
      have hv := congrArg ZMod.val (add_left_cancel (h.trans hpair))
      rw [hval, ZMod.val_one'' (by omega)] at hv
      omega⟩
  left_inv s := by
    apply Subtype.ext
    have hlow := P.cyclicSurvivor_offset_ge_two a hpair s
    have hhigh := (s.val - a).val_lt
    have hb : (s.val - a).val - 2 < M := by omega
    change a + (((((s.val - a).val - 2 : ℕ) : ZMod M).val + 2 : ℕ) :
      ZMod (2 + M)) = s.val
    rw [ZMod.val_natCast_of_lt hb, Nat.sub_add_cancel hlow, ZMod.natCast_zmod_val]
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
  have hnext : a + (((b.val + 2 : ℕ) : ZMod (2 + M))) + 1 =
      a + (((b.val + 1 + 2 : ℕ) : ZMod (2 + M))) := by
    simp only [Nat.cast_add, Nat.cast_one]
    abel
  have hval : (b + 1).val = (b.val + 1) % M := by
    rw [← ZMod.val_natCast M (b.val + 1), Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [hnext, hval]
  by_cases hlast : b.val + 1 = M
  · rw [hlast, Nat.mod_self, Nat.add_comm M, ZMod.natCast_self, add_zero, if_pos rfl]
    simp only [Nat.zero_add, Nat.cast_ofNat, add_assoc, one_add_one_eq_two]
  · rw [Nat.mod_eq_of_lt (show b.val + 1 < M by omega)]
    have hne : a + (((b.val + 1 + 2 : ℕ) : ZMod (2 + M))) ≠ a := by
      intro h
      have hzero : (((b.val + 1 + 2 : ℕ) : ZMod (2 + M))) = 0 :=
        add_left_cancel (show a + _ = a + 0 by simpa only [add_zero] using h)
      have hv := congrArg ZMod.val hzero
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
      omega
    rw [if_neg hne]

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
    have hh : a - 1 = P.partner a := congrArg Prod.fst h
    rw [hpair] at hh
    have hshort : (2 : ZMod (2 + M)) = 0 := by linear_combination -hh
    have hv : (2 : ℕ) = 0 := by
      simpa only [ZMod.val_ofNat_of_lt (show 2 < 2 + M by have := NeZero.pos M; omega),
        ZMod.val_zero] using congrArg ZMod.val hshort
    exact Nat.succ_ne_zero 1 hv

@[simp] theorem endLeafData_of_cyclic_adjacent_c [NeZero M]
    (hsign : P.transpose a ≠ P.transpose (P.partner a)) :
    (P.endLeafData_of_cyclic_adjacent a hpair hsign).c = (a, true) := rfl

end
end GinibreProducts.Ribbon.SignedPairing

namespace GinibreProducts.Ribbon.SignedPairing

theorem graph_connected_of_cyclic_boundary {N : ℕ} [NeZero N]
    (Q : SignedPairing (ZMod N)) :
    (Q.flagMap (cyclicNext N)).toMultigraph.Connected := by
  let S := (Q.flagMap (cyclicNext N)).system
  have next (a : ZMod N) : S.Connected (a, false) (a + 1, false) :=
    S.connected_trans (S.connected_generator 0 (a, false))
      (S.connected_generator 1 (a, true))
  have reachable (a : ZMod N) (n : ℕ) : S.Connected (a, false) (a + n, false) := by
    induction n with
    | zero => simpa using S.connected_refl (a, false)
    | succ n ih => simpa [Nat.cast_succ, add_assoc] using
        S.connected_trans ih (next (a + n))
  have flip (a : ZMod N) (u : Bool) : S.Connected (a, false) (a, u) := by
    cases u
    · exact S.connected_refl _
    · exact S.connected_generator 0 (a, false)
  apply (Q.flagMap (cyclicNext N)).toMultigraph_connected
  rintro ⟨a, u⟩ ⟨b, v⟩
  have h : a + ((b - a).val : ZMod N) = b := by
    rw [ZMod.natCast_zmod_val]
    abel
  have middle : S.Connected (a, false) (b, false) := by
    simpa only [h] using reachable a (b - a).val
  exact S.connected_trans (S.connected_symm (flip a u))
    (S.connected_trans middle (flip b v))

end GinibreProducts.Ribbon.SignedPairing

namespace GinibreProducts.Ribbon.SignedPairing

open GinibreProducts.Series.TreeContour

noncomputable section

def cyclicTranslate (N : ℕ) (a : ZMod N) : ZMod N ≃ ZMod N := Equiv.subRight a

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
  let R := P.cyclicRotatedPairing a
  have hzero : R.partner 0 = 1 := by
    simp only [R, cyclicRotatedPairing_partner, zero_add, hpair, add_sub_cancel_left]
  have hone : R.partner 1 = 0 := by simpa only [hzero] using R.involutive 0
  have hv1 : (1 : ZMod (2 + M)).val = 1 := ZMod.val_one'' (by omega)
  have survivor (z : ZMod (2 + M)) (hz : 2 ≤ z.val) :
      ∃ x : ZMod M, cyclicSurvivorPosition x = z := by
    have hzlt := z.val_lt
    have hlt : z.val - 2 < M := by omega
    refine ⟨((z.val - 2 : ℕ) : ZMod M), ZMod.val_injective _ ?_⟩
    rw [cyclicSurvivorPosition_val, ZMod.val_natCast_of_lt hlt]
    omega
  have hrot : ∀ b c, ¬ Crossing b (R.partner b) c (R.partner c) := by
    apply noncrossing_of_linear R.partner R.involutive
    intro b c ⟨hbc, hcp, hpp⟩
    have hb : 2 ≤ b.val := by
      by_contra! hsmall
      rcases (show b.val = 0 ∨ b.val = 1 by omega) with hz | ho
      · have he : b = 0 := ZMod.val_injective _ (by simpa only [ZMod.val_zero] using hz)
        subst b
        simp only [ZMod.val_zero, hzero, hv1] at hbc hcp
        omega
      · have he : b = 1 := ZMod.val_injective _ (by simpa only [hv1] using ho)
        subst b
        simp only [hone, ZMod.val_zero, Nat.not_lt_zero] at hcp
    obtain ⟨x, rfl⟩ := survivor b hb
    obtain ⟨y, rfl⟩ := survivor c (by omega)
    simp only [R, P.cyclicRotatedPairing_survivor a hpair, cyclicSurvivorPosition_val]
      at hbc hcp hpp
    exact hn x y (crossing_of_val_order (by omega) (by omega) (by omega))
  intro b c h
  apply hrot (b - a) (c - a)
  simp only [R, cyclicRotatedPairing_partner, sub_add_cancel]
  simpa only [sub_eq_add_neg] using
    (crossing_add_right_iff b (P.partner b) c (P.partner c) (-a)).mpr h

end
end GinibreProducts.Ribbon.SignedPairing

namespace GinibreProducts.Ribbon.SignedPairing

open GinibreProducts.Series.TreeContour

noncomputable section
attribute [local instance] Classical.propDecidable

section Leaf

variable {M : ℕ} [NeZero M]
local instance : NeZero (2 + M) := ⟨by omega⟩

variable {P : SignedPairing (ZMod (2 + M))} {a : ZMod (2 + M)}
    (hpair : P.partner a = a + 1)

private def cyclicSurvivorIncidence
    (D : (P.flagMap (cyclicNext (2 + M))).LocalLeafData) (hc : D.c = (a, true)) :
    FiniteMultigraph.IncidenceEquiv D.map.toMultigraph
      ((P.cyclicSurvivingPairing a hpair).flagMap (cyclicNext M)).toMultigraph := by
  let e := P.cyclicSurvivorEquiv a hpair
  change FiniteMultigraph.IncidenceEquiv D.map.toMultigraph
    (((P.survivingPairing a).relabel e).flagMap (cyclicNext M)).toMultigraph
  rw [← P.cyclicSurvivor_permCongr a hpair D hc]
  exact ((D.signedFlagIso a hc).trans
    ((P.survivingPairing a).relabelFlagIso e (D.survivingNext a hc))).incidenceEquiv

private theorem cyclicSurvivingPairing_opposite_iff :
    (∀ b, P.transpose b ≠ P.transpose (P.partner b)) ↔
      (∀ b, (P.cyclicSurvivingPairing a hpair).transpose b ≠
        (P.cyclicSurvivingPairing a hpair).transpose
          ((P.cyclicSurvivingPairing a hpair).partner b)) ∧
      P.transpose a ≠ P.transpose (P.partner a) := by
  let e := P.cyclicSurvivorEquiv a hpair
  let Q := (P.survivingPairing a).relabel e
  have h (b : P.SurvivingSide a) :
      (Q.transpose (e b) ≠ Q.transpose (Q.partner (e b))) ↔
        P.transpose b.val ≠ P.transpose (P.partner b.val) := by
    simp only [Q, relabel_partner, relabel_transpose]
    rfl
  constructor
  · intro hall
    refine ⟨?_, hall a⟩
    intro b
    obtain ⟨c, rfl⟩ := e.surjective b
    exact (h c).mpr (hall c.val)
  · rintro ⟨hs, ha⟩ b
    by_cases hb : b = a
    · subst b
      exact ha
    by_cases hp : b = P.partner a
    · rw [hp, P.involutive a]
      exact Ne.symm ha
    exact (h ⟨b, hb, hp⟩).mp (hs (e ⟨b, hb, hp⟩))

end Leaf

variable {N : ℕ} [NeZero N] (P : SignedPairing (ZMod N))

theorem cyclic_edgeCount_mul_two :
    (P.flagMap (cyclicNext N)).toMultigraph.edgeCount * 2 = N := by
  have h := P.card_edge_mul_two (cyclicNext N)
  rw [(P.flagMap (cyclicNext N)).natCard_edge_eq_edgeCount,
    Nat.card_eq_fintype_card, ZMod.card] at h
  exact h

/-- Both contour properties follow by removing the same actual leaf. -/
theorem contour_conditions_of_tree {N : ℕ} [NeZero N] (P : SignedPairing (ZMod N))
    (hconn : (P.flagMap (cyclicNext N)).toMultigraph.Connected)
    (hdefect : (P.flagMap (cyclicNext N)).toMultigraph.defect = -1) :
    (∀ a, P.transpose a ≠ P.transpose (P.partner a)) ∧
      (∀ a c, ¬ Crossing a (P.partner a) c (P.partner c)) := by
  have hcard := P.cyclic_edgeCount_mul_two
  have hpos : 0 < N := NeZero.pos N
  by_cases hsmall : N ≤ 3
  · have hedge : (P.flagMap (cyclicNext N)).toMultigraph.edgeCount = 1 := by omega
    refine ⟨fun a => ((P.leaf_corner_end_iff (cyclicNext N) a).mp
      ((P.flagMap (cyclicNext N)).tree_oneEdge_r1_eq_r2 hconn hdefect hedge (a, true))).2, ?_⟩
    intro a c h
    have hd := (P.partner c - a).val_lt
    unfold Crossing at h
    omega
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = 2 + m := Nat.exists_eq_add_of_le (by omega : 2 ≤ N)
    letI : NeZero m := ⟨by omega⟩
    let G := (P.flagMap (cyclicNext (2 + m))).toMultigraph
    have hcard' : G.edgeCount * 2 = 2 + m := P.cyclic_edgeCount_mul_two
    obtain ⟨v, hv⟩ := G.exists_degree_one_of_connected_of_defect_eq_neg_one
      hconn hdefect (by omega)
    have hhigh := G.exists_degree_ge_two_of_defect_eq_neg_one hdefect (by omega)
    obtain ⟨D, _⟩ := (P.flagMap (cyclicNext (2 + m))).exists_leafData_of_degree_one
      v hv hconn hhigh
    obtain ⟨D, a, hc⟩ := D.exists_end_presentation
    obtain ⟨hpair, hsign⟩ := D.signed_end_pair a hc
    let e := cyclicSurvivorIncidence hpair D hc
    obtain ⟨hs, hn⟩ := contour_conditions_of_tree (P.cyclicSurvivingPairing a hpair)
      (e.connected_map (D.map_graph_connected hconn))
      (e.defect_eq.symm.trans ((D.map_defect hconn).trans hdefect))
    exact ⟨(cyclicSurvivingPairing_opposite_iff hpair).mpr ⟨hs, hsign⟩,
      P.noncrossing_of_cyclicSurvivor a hpair hn⟩
termination_by N
decreasing_by omega

private theorem defect_two_sides
    (Q : SignedPairing (ZMod 2))
    (hsign : ∀ a, Q.transpose a ≠ Q.transpose (Q.partner a)) :
    (Q.flagMap (cyclicNext 2)).toMultigraph.defect = -1 := by
  classical
  let G := (Q.flagMap (cyclicNext 2)).toMultigraph
  have hpair : ∀ a : ZMod 2, Q.partner a = a + 1 := by
    intro a
    have ha := a.val_lt
    have hp := (Q.partner a).val_lt
    have hne : (Q.partner a).val ≠ a.val := by
      intro h
      exact Q.free a (ZMod.val_injective 2 h)
    apply ZMod.val_injective 2
    rw [ZMod.val_add, show (1 : ZMod 2).val = 1 from rfl]
    omega
  have hmove : ∀ f, (Q.flagMap (cyclicNext 2)).r1 f =
      (Q.flagMap (cyclicNext 2)).r2 f := by
    rintro ⟨a, b⟩
    change Q.around (cyclicNext 2) (a, b) = Q.across (a, b)
    cases b with
    | false =>
        rw [Q.around_start, Q.across_of_opposite_sign a false (hsign a), hpair a]
        change (a - 1, true) = (a + 1, true)
        have hneg : -(1 : ZMod 2) = 1 := by decide
        simp only [sub_eq_add_neg, hneg]
    | true =>
        rw [Q.around_end, Q.across_of_opposite_sign a true (hsign a), hpair a]
        rfl
  have hdegree : ∀ v : G.Vertex, G.degree v = 1 := by
    intro v
    obtain ⟨f, rfl⟩ := Quotient.exists_rep v
    exact (Q.flagMap (cyclicNext 2)).degree_eq_one_of_r1_eq_r2 f (hmove f)
  have hsum : (∑ v : G.Vertex, G.degree v) = Fintype.card G.Vertex := by
    simp [hdegree]
  have hh := G.handshaking
  rw [hsum] at hh
  have he : G.edgeCount = 1 := by
    have h := Q.cyclic_edgeCount_mul_two
    change G.edgeCount * 2 = 2 at h
    omega
  change (G.edgeCount : ℤ) - Fintype.card G.Vertex = -1
  omega

/-- Removing an adjacent pair from a contour preserves its graph defect. -/
theorem defect_eq_neg_one_of_contour_conditions {N : ℕ} [NeZero N]
    (P : SignedPairing (ZMod N))
    (hsign : ∀ a, P.transpose a ≠ P.transpose (P.partner a))
    (hn : ∀ a c, ¬ Crossing a (P.partner a) c (P.partner c)) :
    (P.flagMap (cyclicNext N)).toMultigraph.defect = -1 := by
  have hcard := P.cyclic_edgeCount_mul_two
  have hpos : 0 < N := NeZero.pos N
  by_cases hsmall : N ≤ 3
  · have heq : N = 2 := by omega
    subst N
    exact defect_two_sides P hsign
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = 2 + m := Nat.exists_eq_add_of_le (by omega : 2 ≤ N)
    letI : NeZero m := ⟨by omega⟩
    let T : Contour (2 + m) := ⟨P.partner, P.involutive, P.free, hn⟩
    obtain ⟨a, ha⟩ := T.exists_adjacent_pair
    have hpair : P.partner a = a + 1 := by
      rw [← ZMod.natCast_zmod_val (P.partner a)]
      change (P.partner a).val = a.val + 1 at ha
      rw [ha, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    let D := P.endLeafData_of_cyclic_adjacent a hpair (hsign a)
    let e := cyclicSurvivorIncidence hpair D (show D.c = (a, true) from rfl)
    have hdef := defect_eq_neg_one_of_contour_conditions (P.cyclicSurvivingPairing a hpair)
      ((cyclicSurvivingPairing_opposite_iff hpair).mp hsign).1
      (P.noncrossing_cyclicSurvivor a hpair hn)
    exact (D.map_defect P.graph_connected_of_cyclic_boundary).symm.trans
      (e.defect_eq.trans hdef)
termination_by N
decreasing_by omega

/-- The exact generic tree/contour acceptance criterion on a nonempty
literal cyclic boundary.  Connectivity holds for every such pairing. -/
theorem tree_iff_contour_conditions :
    (P.flagMap (cyclicNext N)).toMultigraph.defect = -1 ↔
      (∀ a, P.transpose a ≠ P.transpose (P.partner a)) ∧
        (∀ a c, ¬ Crossing a (P.partner a) c (P.partner c)) := by
  constructor
  · intro h
    exact P.contour_conditions_of_tree P.graph_connected_of_cyclic_boundary h
  · rintro ⟨hsign, hn⟩
    exact P.defect_eq_neg_one_of_contour_conditions hsign hn

end
end GinibreProducts.Ribbon.SignedPairing
