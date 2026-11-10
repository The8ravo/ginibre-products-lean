import GinibreProducts.Ribbon.CyclicBoundary
import GinibreProducts.Ribbon.CyclicLeafContours
import GinibreProducts.Ribbon.SignedPairingQuotients
import GinibreProducts.Ribbon.TreeRibbon

/-! A connected tree on one signed cyclic boundary is exactly an
opposite-signed noncrossing pairing. A leaf is an adjacent opposite-signed
pair, and removing it preserves the graph defect. -/

set_option autoImplicit false
open scoped BigOperators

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

theorem noncrossing_of_tree
    (hconn : (P.flagMap (cyclicNext N)).toMultigraph.Connected)
    (hdefect : (P.flagMap (cyclicNext N)).toMultigraph.defect = -1) :
    ∀ a c, ¬ Crossing a (P.partner a) c (P.partner c) :=
  (P.contour_conditions_of_tree hconn hdefect).2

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
