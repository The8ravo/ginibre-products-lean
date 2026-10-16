import GinibreProducts.Ribbon.SignedTree
import GinibreProducts.Ribbon.CyclicBoundary
import GinibreProducts.Ribbon.CyclicLeafContours
import GinibreProducts.Ribbon.SignedPairingQuotients

/-!
# The literal boundary matching of a ribbon tree is noncrossing

The induction removes an actual ribbon leaf at its actual boundary
position.  The cyclic survivor equivalence transports its partner and
successor, and the inverse adjacent-pair insertion restores noncrossing.
No noncrossing witness is supplied to the tree reduction.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.SignedPairing

open GinibreProducts.Series.TreeContour

noncomputable section
attribute [local instance] Classical.propDecidable

namespace FlagMapLocalLeaf

variable {M : ℕ} [NeZero M]
local instance : NeZero (2 + M) := ⟨by omega⟩

variable {P : SignedPairing (ZMod (2 + M))} {a : ZMod (2 + M)}
    (hpair : P.partner a = a + 1)
    (D : (P.flagMap (cyclicNext (2 + M))).LocalLeafData) (hc : D.c = (a, true))

include D hc

theorem cyclic_survivor_connected
    (hconn : (P.flagMap (cyclicNext (2 + M))).toMultigraph.Connected) :
    ((P.cyclicSurvivingPairing a hpair).flagMap (cyclicNext M)).toMultigraph.Connected := by
  let e := P.cyclicSurvivorEquiv a hpair
  let E := ((P.survivingPairing a).relabelFlagIso e (D.survivingNext a hc)).incidenceEquiv
  have h := E.connected_map (D.signed_survivor_connected a hc hconn)
  have heq := P.cyclicSurvivor_permCongr a hpair D hc
  change e.permCongr (D.survivingNext a hc) = cyclicNext M at heq
  change ((P.cyclicSurvivingPairing a hpair).flagMap
    (e.permCongr (D.survivingNext a hc))).toMultigraph.Connected at h
  rw [heq] at h
  exact h

theorem cyclic_survivor_defect
    (hconn : (P.flagMap (cyclicNext (2 + M))).toMultigraph.Connected) :
    ((P.cyclicSurvivingPairing a hpair).flagMap (cyclicNext M)).toMultigraph.defect =
      (P.flagMap (cyclicNext (2 + M))).toMultigraph.defect := by
  let e := P.cyclicSurvivorEquiv a hpair
  let I := (D.signedFlagIso a hc).trans
    ((P.survivingPairing a).relabelFlagIso e (D.survivingNext a hc))
  let E := I.incidenceEquiv
  have h :
      (((P.survivingPairing a).relabel e).flagMap
        (e.permCongr (D.survivingNext a hc))).toMultigraph.defect =
          (P.flagMap (cyclicNext (2 + M))).toMultigraph.defect := by
    calc
      _ = D.map.toMultigraph.defect := E.defect_eq.symm
      _ = _ := D.map_defect hconn
  have heq := P.cyclicSurvivor_permCongr a hpair D hc
  change e.permCongr (D.survivingNext a hc) = cyclicNext M at heq
  change ((P.cyclicSurvivingPairing a hpair).flagMap
      (e.permCongr (D.survivingNext a hc))).toMultigraph.defect = _ at h
  rw [heq] at h
  exact h

end FlagMapLocalLeaf

variable {N : ℕ} [NeZero N] (P : SignedPairing (ZMod N))

theorem cyclic_edgeCount_mul_two :
    (P.flagMap (cyclicNext N)).toMultigraph.edgeCount * 2 = N := by
  have h := P.card_edge_mul_two (cyclicNext N)
  rw [(P.flagMap (cyclicNext N)).natCard_edge_eq_edgeCount,
    Nat.card_eq_fintype_card, ZMod.card] at h
  exact h

/-- A connected incidence tree has an actual noncrossing matching in its
prescribed single cyclic boundary order. -/
theorem noncrossing_of_tree
    (hconn : (P.flagMap (cyclicNext N)).toMultigraph.Connected)
    (hdefect : (P.flagMap (cyclicNext N)).toMultigraph.defect = -1) :
    ∀ a c, ¬ Crossing a (P.partner a) c (P.partner c) := by
  classical
  have main : ∀ n : ℕ, ∀ [NeZero n] (Q : SignedPairing (ZMod n)),
      (Q.flagMap (cyclicNext n)).toMultigraph.Connected →
      (Q.flagMap (cyclicNext n)).toMultigraph.defect = -1 →
      ∀ a c, ¬ Crossing a (Q.partner a) c (Q.partner c) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro _ Q hconn hdefect
        by_cases hsmall : n ≤ 3
        · intro a c h
          have hd := (Q.partner c - a).val_lt
          unfold Crossing at h
          omega
        · have hfour : 4 ≤ n := by omega
          obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = 2 + m :=
            Nat.exists_eq_add_of_le (by omega : 2 ≤ n)
          have hm : 0 < m := by omega
          letI : NeZero m := ⟨by omega⟩
          have htwo : 2 ≤ (Q.flagMap (cyclicNext (2 + m))).toMultigraph.edgeCount := by
            have h := Q.cyclic_edgeCount_mul_two
            omega
          obtain ⟨D, a, hc⟩ := Q.exists_tree_end_leaf_data (cyclicNext (2 + m))
            hconn hdefect htwo
          have hpair : Q.partner a = a + 1 := (D.signed_end_pair a hc).1
          have hnext := FlagMapLocalLeaf.cyclic_survivor_connected hpair D hc hconn
          have hdefNext :
              ((Q.cyclicSurvivingPairing a hpair).flagMap (cyclicNext m)).toMultigraph.defect = -1 :=
            (FlagMapLocalLeaf.cyclic_survivor_defect hpair D hc hconn).trans hdefect
          have hn := ih m (by omega) (Q.cyclicSurvivingPairing a hpair) hnext hdefNext
          exact Q.noncrossing_of_cyclicSurvivor a hpair hn
  exact main N P hconn hdefect

/-- Both contour properties are derived from the actual graph condition. -/
theorem contour_conditions_of_tree
    (hconn : (P.flagMap (cyclicNext N)).toMultigraph.Connected)
    (hdefect : (P.flagMap (cyclicNext N)).toMultigraph.defect = -1) :
    (∀ a, P.transpose a ≠ P.transpose (P.partner a)) ∧
      (∀ a c, ¬ Crossing a (P.partner a) c (P.partner c)) :=
  ⟨P.opposite_transpose_of_tree (cyclicNext N) hconn hdefect,
    P.noncrossing_of_tree hconn hdefect⟩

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

/-- An actual noncrossing signed matching with opposite directions is an
incidence tree.  The proof deletes the actual adjacent contour pair and
transports its graph defect through the literal ribbon deletion. -/
theorem defect_eq_neg_one_of_contour_conditions
    (hsign : ∀ a, P.transpose a ≠ P.transpose (P.partner a))
    (hn : ∀ a c, ¬ Crossing a (P.partner a) c (P.partner c)) :
    (P.flagMap (cyclicNext N)).toMultigraph.defect = -1 := by
  classical
  have main : ∀ n : ℕ, ∀ [NeZero n] (Q : SignedPairing (ZMod n)),
      (∀ a, Q.transpose a ≠ Q.transpose (Q.partner a)) →
      (∀ a c, ¬ Crossing a (Q.partner a) c (Q.partner c)) →
      (Q.flagMap (cyclicNext n)).toMultigraph.defect = -1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro _ Q hsign hn
        have hconn := Q.graph_connected_of_cyclic_boundary
        have hpos : 0 < (Q.flagMap (cyclicNext n)).toMultigraph.edgeCount :=
          (FiniteOrientedRibbon.ofMap (Q.flagMap (cyclicNext n))
            (Q.faceOrientation (cyclicNext n))).edgeCount_pos_of_connected hconn
        have hcard := Q.cyclic_edgeCount_mul_two
        by_cases hsmall : n ≤ 3
        · have heq : n = 2 := by omega
          subst n
          exact defect_two_sides Q hsign
        · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = 2 + m :=
            Nat.exists_eq_add_of_le (by omega : 2 ≤ n)
          have hm : 0 < m := by omega
          letI : NeZero m := ⟨by omega⟩
          let T : Contour (2 + m) := ⟨Q.partner, Q.involutive, Q.free, hn⟩
          obtain ⟨a, ha⟩ := T.exists_adjacent_pair
          have hpair : Q.partner a = a + 1 := by
            rw [← ZMod.natCast_zmod_val (Q.partner a)]
            change (Q.partner a).val = a.val + 1 at ha
            rw [ha, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
          let D := Q.endLeafData_of_cyclic_adjacent a hpair (hsign a)
          have hc : D.c = (a, true) := rfl
          have hnext := Q.noncrossing_cyclicSurvivor a hpair hn
          let e := Q.cyclicSurvivorEquiv a hpair
          have hsignNext : ∀ b : ZMod m,
              (Q.cyclicSurvivingPairing a hpair).transpose b ≠
                (Q.cyclicSurvivingPairing a hpair).transpose
                  ((Q.cyclicSurvivingPairing a hpair).partner b) := by
            intro b
            have h := hsign (e.symm b).val
            change (Q.survivingPairing a).transpose (e.symm b) ≠
              (Q.survivingPairing a).transpose
                (e.symm (e ((Q.survivingPairing a).partner (e.symm b))))
            rw [e.symm_apply_apply]
            exact h
          have hdefNext := ih m (by omega) (Q.cyclicSurvivingPairing a hpair)
            hsignNext hnext
          exact (FlagMapLocalLeaf.cyclic_survivor_defect hpair D hc hconn).symm.trans hdefNext
  exact main N P hsign hn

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
