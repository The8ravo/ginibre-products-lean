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

section SurvivorPositions
variable [NeZero M]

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

private theorem cyclicSurvivorPosition_range :
    Set.range (cyclicSurvivorPosition (M := M)) = {z | 2 ≤ z.val} := by
  ext z
  change (∃ x : ZMod M, cyclicSurvivorPosition x = z) ↔ 2 ≤ z.val
  constructor
  · rintro ⟨x, rfl⟩
    rw [cyclicSurvivorPosition_val]
    omega
  · intro hz
    have hlt : z.val - 2 < M := by have := z.val_lt; omega
    refine ⟨((z.val - 2 : ℕ) : ZMod M), ZMod.val_injective _ ?_⟩
    rw [cyclicSurvivorPosition_val, ZMod.val_natCast_of_lt hlt, Nat.sub_add_cancel hz]

end SurvivorPositions

variable (P : SignedPairing (ZMod (2 + M))) (a : ZMod (2 + M))
    (hpair : P.partner a = a + 1)

include hpair

/-- Translate the first deleted side to zero and read the remaining positions
through the shifted embedding. -/
def cyclicSurvivorEquiv [NeZero M] : P.SurvivingSide a ≃ ZMod M := by
  let e := Equiv.ofInjective (cyclicSurvivorPosition (M := M))
    (cyclicSurvivorPosition (M := M)).injective
  refine ((Equiv.subRight a).subtypeEquiv (fun z => ?_)).trans e.symm
  change (z ≠ a ∧ z ≠ P.partner a) ↔ z - a ∈ Set.range cyclicSurvivorPosition
  have hzero : (z - a).val = 0 ↔ z = a := (ZMod.val_eq_zero _).trans sub_eq_zero
  have hone : (z - a).val = 1 ↔ z = a + 1 :=
    (ZMod.val_eq_one (by omega) _).trans (by rw [sub_eq_iff_eq_add, add_comm 1 a])
  simp only [hpair, ne_eq, ← hzero, ← hone, cyclicSurvivorPosition_range, Set.mem_setOf_eq]
  omega

@[simp] theorem cyclicSurvivorEquiv_symm_val [NeZero M] (b : ZMod M) :
    ((P.cyclicSurvivorEquiv a hpair).symm b).val =
      a + (((b.val + 2 : ℕ) : ZMod (2 + M))) := by
  change ((b.val + 2 : ℕ) : ZMod (2 + M)) + a = _
  exact add_comm _ _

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
  change (e.symm ((P.cyclicSurvivingPairing a hpair).partner b)).val =
    P.partner (e.symm b).val at hh
  simpa only [e, cyclicSurvivorEquiv_symm_val] using hh.symm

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
      simp only [ne_eq, add_eq_left, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero,
        Nat.mod_eq_of_lt (show b.val + 1 + 2 < 2 + M by omega)]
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
  have middle := reachable a (b - a).val
  rw [ZMod.natCast_zmod_val, add_comm a (b - a), sub_add_cancel] at middle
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
  have hrot : ∀ b c, ¬ Crossing b (R.partner b) c (R.partner c) := by
    apply noncrossing_of_linear R.partner R.involutive
    intro b c ⟨hbc, hcp, hpp⟩
    have hb : 2 ≤ b.val := by
      by_contra! hsmall
      rcases (show b.val = 0 ∨ b.val = 1 by omega) with hz | ho
      · obtain rfl := (ZMod.val_eq_zero b).mp hz
        simp only [ZMod.val_zero, hzero, hv1] at hbc hcp
        omega
      · obtain rfl := (ZMod.val_eq_one (by omega) b).mp ho
        simp only [hone, ZMod.val_zero, Nat.not_lt_zero] at hcp
    obtain ⟨x, rfl⟩ : b ∈ Set.range (cyclicSurvivorPosition (M := M)) := by
      rwa [cyclicSurvivorPosition_range]
    obtain ⟨y, rfl⟩ : c ∈ Set.range (cyclicSurvivorPosition (M := M)) := by
      rw [cyclicSurvivorPosition_range]
      change 2 ≤ c.val
      omega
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

private theorem defect_two_sides
    (Q : SignedPairing (ZMod 2))
    (hsign : ∀ a, Q.transpose a ≠ Q.transpose (Q.partner a)) :
    (Q.flagMap (cyclicNext 2)).toMultigraph.defect = -1 := by
  classical
  let G := (Q.flagMap (cyclicNext 2)).toMultigraph
  have hbits : ∀ a b : ZMod 2, b ≠ a → b = a + 1 := by decide
  have hpair (a : ZMod 2) : Q.partner a = a + 1 := hbits a _ (Q.free a)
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
  have hdegree (v : G.Vertex) : G.degree v = 1 :=
    Quotient.inductionOn v fun f =>
      (Q.flagMap (cyclicNext 2)).degree_eq_one_of_r1_eq_r2 f (hmove f)
  have hh := G.handshaking
  simp [hdegree] at hh
  have he := Q.cyclic_edgeCount_mul_two
  change G.edgeCount * 2 = 2 at he
  change (G.edgeCount : ℤ) - Fintype.card G.Vertex = -1
  omega

private theorem exists_signed_adjacent_of_tree_or_contour
    {m : ℕ} [NeZero m] (P : SignedPairing (ZMod (2 + m)))
    (h : (P.flagMap (cyclicNext (2 + m))).toMultigraph.defect = -1 ∨
      ((∀ a, P.transpose a ≠ P.transpose (P.partner a)) ∧
        (∀ a c, ¬ Crossing a (P.partner a) c (P.partner c)))) :
    ∃ a, P.partner a = a + 1 ∧ P.transpose a ≠ P.transpose (P.partner a) := by
  rcases h with ht | ⟨hs, hn⟩
  · let M := P.flagMap (cyclicNext (2 + m))
    have he := P.cyclic_edgeCount_mul_two
    change M.toMultigraph.edgeCount * 2 = 2 + m at he
    have hm := NeZero.pos m
    have hc := P.graph_connected_of_cyclic_boundary
    obtain ⟨v, hv⟩ := M.toMultigraph.exists_degree_one_of_connected_of_defect_eq_neg_one
      hc ht (by omega)
    have hhigh := M.toMultigraph.exists_degree_ge_two_of_defect_eq_neg_one ht (by omega)
    obtain ⟨D, _⟩ := M.exists_leafData_of_degree_one v hv hc hhigh
    obtain ⟨D, a, ha⟩ := D.exists_end_presentation
    exact ⟨a, D.signed_end_pair a ha⟩
  · let T : Contour (2 + m) := ⟨P.partner, P.involutive, P.free, hn⟩
    obtain ⟨a, ha⟩ := T.exists_adjacent_pair
    refine ⟨a, ?_, hs a⟩
    rw [← ZMod.natCast_zmod_val (P.partner a)]
    change (P.partner a).val = a.val + 1 at ha
    rw [ha, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]

/-- Deleting the same oppositely signed adjacent pair preserves both sides. -/
theorem tree_iff_contour_conditions {N : ℕ} [NeZero N] (P : SignedPairing (ZMod N)) :
    (P.flagMap (cyclicNext N)).toMultigraph.defect = -1 ↔
      (∀ a, P.transpose a ≠ P.transpose (P.partner a)) ∧
        (∀ a c, ¬ Crossing a (P.partner a) c (P.partner c)) := by
  have he := P.cyclic_edgeCount_mul_two
  have hpos := NeZero.pos N
  by_cases hsmall : N ≤ 3
  · have hn : N = 2 := by omega
    subst N
    refine ⟨fun ht => ⟨?_, ?_⟩, fun h => defect_two_sides P h.1⟩
    · intro a
      exact ((P.leaf_corner_end_iff (cyclicNext 2) a).mp
        ((P.flagMap (cyclicNext 2)).tree_oneEdge_r1_eq_r2
          P.graph_connected_of_cyclic_boundary ht (by omega) (a, true))).2
    · intro a c h
      have hd := (P.partner c - a).val_lt
      unfold Crossing at h
      omega
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = 2 + m := Nat.exists_eq_add_of_le (by omega : 2 ≤ N)
    letI : NeZero m := ⟨by omega⟩
    by_cases h : (P.flagMap (cyclicNext (2 + m))).toMultigraph.defect = -1 ∨
        ((∀ a, P.transpose a ≠ P.transpose (P.partner a)) ∧
          (∀ a c, ¬ Crossing a (P.partner a) c (P.partner c)))
    · obtain ⟨a, hpair, hs⟩ := exists_signed_adjacent_of_tree_or_contour P h
      let D := P.endLeafData_of_cyclic_adjacent a hpair hs
      let e := cyclicSurvivorIncidence hpair D (show D.c = (a, true) from rfl)
      have hdef := (D.map_defect P.graph_connected_of_cyclic_boundary).symm.trans e.defect_eq
      rw [hdef, cyclicSurvivingPairing_opposite_iff hpair, and_iff_left hs]
      exact (tree_iff_contour_conditions (P.cyclicSurvivingPairing a hpair)).trans
        (and_congr_right fun _ => ⟨P.noncrossing_of_cyclicSurvivor a hpair,
          P.noncrossing_cyclicSurvivor a hpair⟩)
    · tauto
termination_by N
decreasing_by omega

theorem contour_conditions_of_tree {N : ℕ} [NeZero N] (P : SignedPairing (ZMod N))
    (_hconn : (P.flagMap (cyclicNext N)).toMultigraph.Connected)
    (hdefect : (P.flagMap (cyclicNext N)).toMultigraph.defect = -1) :
    (∀ a, P.transpose a ≠ P.transpose (P.partner a)) ∧
      (∀ a c, ¬ Crossing a (P.partner a) c (P.partner c)) :=
  P.tree_iff_contour_conditions.mp hdefect

theorem defect_eq_neg_one_of_contour_conditions {N : ℕ} [NeZero N]
    (P : SignedPairing (ZMod N))
    (hsign : ∀ a, P.transpose a ≠ P.transpose (P.partner a))
    (hn : ∀ a c, ¬ Crossing a (P.partner a) c (P.partner c)) :
    (P.flagMap (cyclicNext N)).toMultigraph.defect = -1 :=
  P.tree_iff_contour_conditions.mpr ⟨hsign, hn⟩

end
end GinibreProducts.Ribbon.SignedPairing
