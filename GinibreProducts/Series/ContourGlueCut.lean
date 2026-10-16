import GinibreProducts.Series.ContourRootDecomposition

/-!
# Cutting the glued root spine

The first-spine mates of a glued forest are its prescribed closing sides.
Thus the actual interval cut recovers the prescribed child intervals and
their sizes.  The child matching is recovered occurrence by occurrence.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Series.TreeContour

theorem glueGinibreContour_reversedSpineMate (K : ℕ) [NeZero K]
    (d : Fin (K + 1) → ℕ)
    (T : ∀ j, GinibreContour K ((K + j.val : ℕ) : ZMod (2 * K)) (d j))
    (i : Fin K) :
    reversedSpineMate K ((∑ j, d j) + 1) (glueGinibreContour K d T) i =
      spineChildEnd (spineChildLengths d) i.castSucc := by
  unfold reversedSpineMate spineMate
  rw [glueGinibreContour_partner_opening, Fin.rev_rev]
  apply ZMod.val_natCast_of_lt
  rw [← spineChildLengths_total d]
  exact spineChildEnd_lt_length (spineChildLengths d) i

@[simp] theorem glueGinibreContour_spineGapStart (K : ℕ) [NeZero K]
    (d : Fin (K + 1) → ℕ)
    (T : ∀ j, GinibreContour K ((K + j.val : ℕ) : ZMod (2 * K)) (d j))
    (j : Fin (K + 1)) :
    spineGapStart K ((∑ i, d i) + 1) (glueGinibreContour K d T) j =
      spineChildStart (spineChildLengths d) j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [spineGapStart, Fin.cons_zero, spineChildStart_zero]
  · simp only [spineGapStart, Fin.cons_succ, glueGinibreContour_reversedSpineMate,
      spineChildStart_succ]

@[simp] theorem glueGinibreContour_spineGapEnd (K : ℕ) [NeZero K]
    (d : Fin (K + 1) → ℕ)
    (T : ∀ j, GinibreContour K ((K + j.val : ℕ) : ZMod (2 * K)) (d j))
    (j : Fin (K + 1)) :
    spineGapEnd K ((∑ i, d i) + 1) (glueGinibreContour K d T) j =
      spineChildEnd (spineChildLengths d) j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [spineGapEnd, Fin.snoc_last, spineChildEnd_last]
    exact (spineChildLengths_total d).symm
  · simp only [spineGapEnd, Fin.snoc_castSucc, glueGinibreContour_reversedSpineMate]

@[simp] theorem glueGinibreContour_spineGapLength (K : ℕ) [NeZero K]
    (d : Fin (K + 1) → ℕ)
    (T : ∀ j, GinibreContour K ((K + j.val : ℕ) : ZMod (2 * K)) (d j))
    (j : Fin (K + 1)) :
    spineGapLength K ((∑ i, d i) + 1) (glueGinibreContour K d T) j =
      spineChildLengths d j := by
  simp only [spineGapLength, glueGinibreContour_spineGapStart,
    glueGinibreContour_spineGapEnd, spineChildEnd, Nat.add_sub_cancel_left]

@[simp] theorem glueGinibreContour_spineGapPeriods (K : ℕ) [NeZero K]
    (d : Fin (K + 1) → ℕ)
    (T : ∀ j, GinibreContour K ((K + j.val : ℕ) : ZMod (2 * K)) (d j))
    (j : Fin (K + 1)) :
    spineGapPeriods K ((∑ i, d i) + 1) (glueGinibreContour K d T) j = d j := by
  rw [spineGapPeriods, glueGinibreContour_spineGapLength]
  dsimp [spineChildLengths]
  exact Nat.mul_div_cancel_left (d j) (NeZero.pos (2 * K))

theorem glueGinibreContour_cutSpineChildPositive (K : ℕ) [NeZero K]
    (d : Fin (K + 1) → ℕ)
    (T : ∀ j, GinibreContour K ((K + j.val : ℕ) : ZMod (2 * K)) (d j))
    (j : Fin (K + 1)) (q : ℕ) (hd : d j = q + 1) :
    cutSpineChildPositive K ((∑ i, d i) + 1) (glueGinibreContour K d T) j q
      ((glueGinibreContour_spineGapPeriods K d T j).trans hd) =
      ginibreContourPositive (T j) q hd := by
  apply Subtype.ext
  apply Contour.ext
  funext a
  apply ZMod.val_injective _
  let hperiod := (glueGinibreContour_spineGapPeriods K d T j).trans hd
  change ((cutSpineChildPositive K ((∑ i, d i) + 1) (glueGinibreContour K d T)
      j q hperiod).1.partner a).val =
    ((ginibreContourPositive (T j) q hd).1.partner a).val
  have himage := congrArg ZMod.val (cutSpineChildPositive_partner_image K
    ((∑ i, d i) + 1) (glueGinibreContour K d T) j q hperiod a)
  rw [intervalEmbedding_val] at himage
  change spineGapStart K ((∑ i, d i) + 1) (glueGinibreContour K d T) j +
      ((cutSpineChildPositive K ((∑ i, d i) + 1) (glueGinibreContour K d T)
        j q hperiod).1.partner a).val =
    ((glueGinibreContour K d T).1.partner
      ((spineGapStart K ((∑ i, d i) + 1) (glueGinibreContour K d T) j + a.val : ℕ) :
        ZMod (2 * K * ((∑ i, d i) + 1)))).val at himage
  rw [glueGinibreContour_spineGapStart] at himage
  let x : Fin (spineChildLengths d j) := ⟨a.val, by
    dsimp [spineChildLengths]
    rw [hd]
    exact a.val_lt⟩
  have hpartner := glueGinibreContour_partner_child K d T j x
  change (glueGinibreContour K d T).1.partner
      ((spineChildStart (spineChildLengths d) j + a.val : ℕ) :
        ZMod (2 * K * ((∑ i, d i) + 1))) =
    ((spineChildStart (spineChildLengths d) j +
      ((ginibreSpineChildren K d T j).partner x).val : ℕ) :
        ZMod (2 * K * ((∑ i, d i) + 1))) at hpartner
  rw [hpartner] at himage
  have hbound : spineChildStart (spineChildLengths d) j +
      ((ginibreSpineChildren K d T j).partner x).val <
        2 * K * ((∑ i, d i) + 1) := by
    have hp := ((ginibreSpineChildren K d T j).partner x).isLt
    have hb := spineChildEnd_le_length (spineChildLengths d) j
    rw [spineChildLengths_total d] at hb
    dsimp [spineChildEnd] at hb
    omega
  rw [ZMod.val_natCast_of_lt hbound] at himage
  have hlin : ((ginibreSpineChildren K d T j).partner x).val =
      ((ginibreContourPositive (T j) q hd).1.partner a).val := by
    simpa only [ginibreSpineChildren, x, ZMod.natCast_zmod_val] using
      ginibreChildLinear_partner_positive_val K
        ((K + j.val : ℕ) : ZMod (2 * K)) (d j) (T j) q hd x
  omega

theorem glueGinibreContour_cutSpineChild_heq (K : ℕ) [NeZero K]
    (d : Fin (K + 1) → ℕ)
    (T : ∀ j, GinibreContour K ((K + j.val : ℕ) : ZMod (2 * K)) (d j))
    (j : Fin (K + 1)) :
    HEq (cutSpineChild K ((∑ i, d i) + 1) (glueGinibreContour K d T) j) (T j) := by
  by_cases hd : d j = 0
  ·
    exact ginibreContour_heq_zero _ _
      ((glueGinibreContour_spineGapPeriods K d T j).trans hd) hd
  · obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hd
    have hd : d j = q + 1 := hq
    let hperiod := (glueGinibreContour_spineGapPeriods K d T j).trans hd
    exact (cutSpineChild_heq_positive K ((∑ i, d i) + 1)
      (glueGinibreContour K d T) j q hperiod).trans
        ((heq_of_eq (glueGinibreContour_cutSpineChildPositive K d T j q hd)).trans
          (ginibreContourPositive_heq (T j) q hd))

theorem rootContourCut_rootContourGlue (K n : ℕ) [NeZero K]
    (F : RawContourForest K n) : rootContourCut K n (rootContourGlue K n F) = F := by
  rcases F with ⟨⟨d, hd⟩, T⟩
  subst n
  change cutSpineForest K ((∑ j, d j) + 1) (glueGinibreContour K d T) =
    ⟨⟨d, rfl⟩, T⟩
  apply Sigma.ext
  · apply Subtype.ext
    funext j
    exact glueGinibreContour_spineGapPeriods K d T j
  · apply Function.hfunext rfl
    intro j j' hj
    have hj' : j = j' := eq_of_heq hj
    subst j'
    exact glueGinibreContour_cutSpineChild_heq K d T j

end GinibreProducts.Series.TreeContour
