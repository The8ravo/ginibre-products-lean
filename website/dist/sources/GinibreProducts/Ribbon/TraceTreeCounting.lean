import GinibreProducts.Ribbon.SignedTreeNoncrossing
import GinibreProducts.Probability.LayerCorners
import GinibreProducts.Probability.TraceLetterLookup
import GinibreProducts.Ribbon.TraceConnected
import GinibreProducts.Ribbon.TraceWeight
import GinibreProducts.Series.ContourCounting

/-! The tree coefficient of the actual connected Wick sum. -/

set_option autoImplicit false
open scoped BigOperators

noncomputable section

namespace GinibreProducts.Ribbon

open TraceExpansion Probability Series Series.TreeContour

private abbrev OneTraceSlots (K n : ℕ) := MixedTraceSlots K (fun _ : Fin 1 => n)

variable (K n : ℕ) [NeZero K] [NeZero n]

private def oneTraceSlotEquivZMod : OneTraceSlots K n ≃ ZMod (2 * K * n) :=
  let toFin : OneTraceSlots K n ≃ Fin (traceLetters K n).length :=
    { toFun := fun t => t.2
      invFun := fun u => toLex ⟨0, u⟩
      left_inv := fun ⟨j, u⟩ => by
        have : j = 0 := Subsingleton.elim _ _
        subst j
        rfl
      right_inv := fun _ => rfl }
  toFin.trans ((finCongr (length_traceLetters K n)).trans (contourFinEquiv _))

private theorem oneTraceSlotEquivZMod_traceNext (t : OneTraceSlots K n) :
    oneTraceSlotEquivZMod K n (traceNext K (fun _ : Fin 1 => n) t) =
      oneTraceSlotEquivZMod K n t + 1 := by
  rcases t with ⟨j, u⟩
  change ((finRotate (traceLetters K n).length u).val : ZMod (2 * K * n)) =
    (u.val : ZMod (2 * K * n)) + 1
  rw [LayerMatchings.finRotate_val_general]
  split
  · rename_i h
    have hc := congrArg (fun m : ℕ => (m : ZMod (2 * K * n)))
      ((length_traceLetters K n).symm.trans h.symm)
    simpa only [ZMod.natCast_self, Nat.cast_add, Nat.cast_one, Nat.cast_zero] using hc
  · rw [Nat.cast_add, Nat.cast_one]

private theorem slotLetter_oneTrace_eq_ginibreLetter (t : OneTraceSlots K n) :
    slotLetter K (fun _ : Fin 1 => n) t =
      ginibreLetter K (periodMap K n (oneTraceSlotEquivZMod K n t)) := by
  change slotLetter K (fun _ : Fin 1 => n) t = ginibreLetter K
    ((ZMod.castHom (dvd_mul_right (2 * K) n) (ZMod (2 * K))) (t.2.val : ZMod (2 * K * n)))
  rw [map_natCast]
  exact traceLetters_get_eq_ginibreLetter K n t.2

private def oneTraceCyclicPairing (M : PerfectMatching (OneTraceSlots K n)) :
    SignedPairing (ZMod (2 * K * n)) :=
  (traceSignedPairing K (fun _ : Fin 1 => n) M).relabel (oneTraceSlotEquivZMod K n)

private theorem cyclicPairing_partner (M : PerfectMatching (OneTraceSlots K n))
    (a : ZMod (2 * K * n)) :
    (oneTraceCyclicPairing K n M).partner a =
      oneTraceSlotEquivZMod K n (M.partner ((oneTraceSlotEquivZMod K n).symm a)) := rfl

private theorem cyclicPairing_defect (M : PerfectMatching (OneTraceSlots K n)) :
    ((oneTraceCyclicPairing K n M).flagMap
      (SignedPairing.cyclicNext (2 * K * n))).toMultigraph.defect =
      (traceGraph K (fun _ : Fin 1 => n) M).defect := by
  let e := oneTraceSlotEquivZMod K n
  have hnext : e.permCongr (traceNext K (fun _ : Fin 1 => n)) =
      SignedPairing.cyclicNext (2 * K * n) := by
    ext a
    change e (traceNext K (fun _ : Fin 1 => n) (e.symm a)) = a + 1
    rw [oneTraceSlotEquivZMod_traceNext, Equiv.apply_symm_apply]
  rw [← hnext]
  exact ((traceSignedPairing K (fun _ : Fin 1 => n) M).relabelFlagIso
    e (traceNext K (fun _ : Fin 1 => n))).incidenceEquiv.defect_eq.symm

omit [NeZero K] in
private theorem letter_eq_reverse_iff (a b : Fin K × Bool) :
    a = reverseLetter b ↔ a.1 = b.1 ∧ a.2 ≠ b.2 := by
  rcases a with ⟨a, sa⟩
  rcases b with ⟨b, sb⟩
  cases sa <;> cases sb <;> simp [reverseLetter]

private theorem cyclicPairing_letter_iff (M : PerfectMatching (OneTraceSlots K n))
    (t : OneTraceSlots K n) :
    ginibreLetter K (periodMap K n (oneTraceSlotEquivZMod K n t)) =
        reverseLetter (ginibreLetter K (periodMap K n
          ((oneTraceCyclicPairing K n M).partner (oneTraceSlotEquivZMod K n t)))) ↔
      (slotLetter K (fun _ : Fin 1 => n) t).1 =
        (slotLetter K (fun _ : Fin 1 => n) (M.partner t)).1 ∧
      (oneTraceCyclicPairing K n M).transpose (oneTraceSlotEquivZMod K n t) ≠
        (oneTraceCyclicPairing K n M).transpose
          ((oneTraceCyclicPairing K n M).partner (oneTraceSlotEquivZMod K n t)) := by
  simp only [oneTraceCyclicPairing, SignedPairing.relabel_partner,
    SignedPairing.relabel_transpose, traceSignedPairing_partner,
    traceSignedPairing_transpose, ← slotLetter_oneTrace_eq_ginibreLetter]
  exact letter_eq_reverse_iff K _ _

/-- The coordinate change preserves each partner and the actual graph defect. -/
private def oneTraceTreeFibreEquivContour :
    {M : Cumulants.CompatibleTraceConnectedMatching K (fun _ : Fin 1 => n) //
      (traceGraph K (fun _ : Fin 1 => n) M.1.1).defect = -1} ≃
      NonemptyGinibreContour K n 0 where
  toFun M := by
    let P := oneTraceCyclicPairing K n M.1.1.1
    have htree : (P.flagMap
        (SignedPairing.cyclicNext (2 * K * n))).toMultigraph.defect = -1 :=
      (cyclicPairing_defect K n M.1.1.1).trans M.2
    have h := P.tree_iff_contour_conditions.mp htree
    refine ⟨⟨P.partner, P.involutive, P.free, h.2⟩, ?_⟩
    intro a
    obtain ⟨t, rfl⟩ := (oneTraceSlotEquivZMod K n).surjective a
    simpa only [zero_add] using (cyclicPairing_letter_iff K n M.1.1.1 t).2
      ⟨M.1.2 t, h.1 (oneTraceSlotEquivZMod K n t)⟩
  invFun T := by
    let e := oneTraceSlotEquivZMod K n
    let M := WickMatching.transportMatching e.symm
      (⟨T.1.partner, T.1.involutive, T.1.no_fixed⟩ : PerfectMatching (ZMod (2 * K * n)))
    let P := oneTraceCyclicPairing K n M
    have hpartner (a : ZMod (2 * K * n)) : P.partner a = T.1.partner a := by
      simp [P, M, e, cyclicPairing_partner]
    have hletter (t : OneTraceSlots K n) :
        ginibreLetter K (periodMap K n (e t)) =
          reverseLetter (ginibreLetter K (periodMap K n (P.partner (e t)))) := by
      simpa only [hpartner, zero_add] using T.2 (e t)
    have hpaired (t : OneTraceSlots K n) := (cyclicPairing_letter_iff K n M t).mp (hletter t)
    refine ⟨⟨⟨M, ?_⟩, fun t => (hpaired t).1⟩, ?_⟩
    · intro a _ b _
      rw [Subsingleton.elim b a]
      exact Cumulants.PairingComponents.faceRelated_refl _ a
    · rw [← cyclicPairing_defect K n M]
      refine P.tree_iff_contour_conditions.mpr ⟨?_, ?_⟩
      · intro a
        obtain ⟨t, rfl⟩ := e.surjective a
        exact (hpaired t).2
      · simpa only [hpartner] using T.1.noncrossing
  left_inv M := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    apply WickMatching.perfectMatching_ext
    intro t
    change (oneTraceSlotEquivZMod K n).symm
      ((oneTraceCyclicPairing K n M.1.1.1).partner (oneTraceSlotEquivZMod K n t)) = _
    simp only [cyclicPairing_partner, Equiv.symm_apply_apply]
  right_inv T := by
    apply Subtype.ext
    apply Contour.ext
    funext a
    change (oneTraceSlotEquivZMod K n)
      ((oneTraceSlotEquivZMod K n).symm (T.1.partner ((oneTraceSlotEquivZMod K n)
        ((oneTraceSlotEquivZMod K n).symm a)))) = _
    simp only [Equiv.apply_symm_apply]

/-- The tree coefficient of the original connected Wick sum is Fuss--Catalan. -/
theorem connectedGraphDefectCount_oneTrace_tree :
    connectedGraphDefectCount K (fun _ : Fin 1 => n) (-1) =
      fussCatalanCoefficient K n := by
  classical
  rw [connectedGraphDefectCount, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Nat.card_congr (oneTraceTreeFibreEquivContour K n)]
  rw [← contourCount_eq_fussCatalanCoefficient K 0 n]
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact Nat.card_eq_fintype_card (α := GinibreContour K 0 (n + 1))

theorem connectedGraphDefectCount_oneTrace_tree_closed :
    connectedGraphDefectCount K (fun _ : Fin 1 => n) (-1) =
      Nat.choose ((K + 1) * n) n / (K * n + 1) := by
  rw [connectedGraphDefectCount_oneTrace_tree, fussCatalanCoefficient_closed]

/-- A connected tree matching has one boundary circuit. -/
theorem connectedGraphDefectCount_neg_one_eq_zero_of_two_le {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (hs : 2 ≤ s) (hK : 0 < K) (hn : ∀ j : Fin s, 0 < n j) :
    connectedGraphDefectCount K n (-1) = 0 := by
  classical
  unfold connectedGraphDefectCount
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro M _ htree
  have hconn := traceGraph_connected_of_traceMatchingConnected K n M.1.1
    (by omega) (traceWordLength_pos_of_pos K n hK hn) M.1.2
  let F := FiniteOrientedRibbon.ofMap (traceFlagMap K n M.1.1)
    ((traceSignedPairing K n M.1.1).faceOrientation (traceNext K n))
  have hface := F.tree_faceCard hconn htree
  change Nat.card (traceFlagMap K n M.1.1).Face = 1 at hface
  rw [Nat.card_eq_fintype_card, traceGraph_faceCount K n M.1.1 hK hn] at hface
  omega

/-- Several positive trace faces have no tree term; the single face has the
original Fuss--Catalan coefficient. -/
theorem connectedGraphDefectCount_tree_formula {s : ℕ} (K : ℕ) [NeZero K]
    (n : Fin s → ℕ) (hs : 0 < s) (hn : ∀ j : Fin s, 0 < n j) :
    connectedGraphDefectCount K n (-1) =
      if s = 1 then fussCatalanCoefficient K (∑ j : Fin s, n j) else 0 := by
  by_cases hsone : s = 1
  · subst s
    letI : NeZero (n 0) := ⟨by have h := hn 0; omega⟩
    have hconst : n = (fun _ => n 0) :=
      funext fun _ => congrArg n (Subsingleton.elim _ _)
    rw [hconst]
    simp only [Fin.sum_univ_one]
    exact connectedGraphDefectCount_oneTrace_tree K (n 0)
  · rw [if_neg hsone]
    exact connectedGraphDefectCount_neg_one_eq_zero_of_two_le K n
      (by omega) (NeZero.pos K) hn

end GinibreProducts.Ribbon
