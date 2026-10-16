import GinibreProducts.Series.ContourRootDecomposition

/-!
# Gluing the actual root cut recovers the original contour

The proof compares the partner at every literal opening, closing, and child
side occurrence.  The ordered slot equivalence accounts for every position,
including repeated equal-colored corners.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Series.TreeContour

/-- Every actual contour partner agrees with the matching on the three
disjoint kinds of occurrences extracted at its root cut. -/
theorem cutSpine_partner_slot (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0)
    (s : SpineSlot K (spineChildLengths (spineGapPeriods K m T))) :
    (T.1.partner ((spineSlotPosition
      (spineChildLengths (spineGapPeriods K m T)) s : ℕ) :
        ZMod (2 * K * m))).val =
      spineSlotPosition (spineChildLengths (spineGapPeriods K m T))
        (spineSlotPartner _
          (ginibreSpineChildren K (spineGapPeriods K m T) (cutSpineChild K m T)) s) := by
  have hend (i : Fin K) :
      spineChildEnd (spineChildLengths (spineGapPeriods K m T))
        (Fin.rev i).castSucc = spineMate K m T i := by
    rw [← spineGapLength_eq_spineChildLengths K m T,
      ← reversedSpineMate_eq_spineChildEnd]
    simp only [reversedSpineMate, Fin.rev_rev]
  rcases s with i | (i | ⟨j, x⟩)
  · change (T.1.partner (ascendingSlot K m i)).val = _
    exact (hend i).symm
  · have hc :
        ((spineChildEnd (spineChildLengths (spineGapPeriods K m T))
          (Fin.rev i).castSucc : ℕ) : ZMod (2 * K * m)) =
          T.1.partner (ascendingSlot K m i) := by
      rw [hend i]
      exact ZMod.natCast_zmod_val _
    change (T.1.partner ((spineChildEnd
      (spineChildLengths (spineGapPeriods K m T))
        (Fin.rev i).castSucc : ℕ) : ZMod (2 * K * m))).val = i.val
    rw [hc, T.1.involutive (ascendingSlot K m i), ascendingSlot_val]
  · have hs : spineChildStart (spineChildLengths (spineGapPeriods K m T)) j =
        spineGapStart K m T j := by
      rw [← spineGapLength_eq_spineChildLengths K m T]
      exact (spineGapStart_eq_spineChildStart K m T j).symm
    change (T.1.partner (((spineChildStart
      (spineChildLengths (spineGapPeriods K m T)) j + x.val : ℕ) :
        ZMod (2 * K * m)))).val =
      spineChildStart (spineChildLengths (spineGapPeriods K m T)) j +
        ((ginibreChildLinear K ((K + j.val : ℕ) : ZMod (2 * K))
          (spineGapPeriods K m T j) (cutSpineChild K m T j)).partner x).val
    rw [hs]
    exact cutSpineLinear_partner_parent K m T j x

/-- The original matching is recovered at every literal position after
cutting its root spine and restoring the ordered child contours. -/
theorem rootContourGlue_rootContourCut (K n : ℕ) [NeZero K]
    (T : GinibreContour K 0 (n + 1)) :
    rootContourGlue K n (rootContourCut K n T) = T := by
  apply Subtype.ext
  apply Contour.ext
  funext a
  apply ZMod.val_injective _
  rw [← ZMod.natCast_zmod_val a,
    rootContourGlue_partner_val K n (rootContourCut K n T)]
  let d := spineGapPeriods K (n + 1) T
  let U := cutSpineChild K (n + 1) T
  change ((glueGinibreContour K d U).1.partner
    (a.val : ZMod (2 * K * ((∑ j, d j) + 1)))).val =
      (T.1.partner (a.val : ZMod (2 * K * (n + 1)))).val
  have hd : (∑ j, d j) = n := by
    simpa only [d, Nat.add_sub_cancel] using sum_spineGapPeriods K (n + 1) T
  have ha : a.val < 2 * K * ((∑ j, d j) + 1) := by
    rw [hd]
    exact a.val_lt
  obtain ⟨s, hs⟩ := (ginibreSpineSlotEquiv K d).surjective
    (a.val : ZMod (2 * K * ((∑ j, d j) + 1)))
  have hpos : spineSlotPosition (spineChildLengths d) s = a.val := by
    have h := congrArg ZMod.val hs
    simpa only [ginibreSpineSlotEquiv_val, ZMod.val_natCast_of_lt ha] using h
  rw [← hs]
  change ((glueSpineContour K d U).partner (ginibreSpineSlotEquiv K d s)).val = _
  rw [glueSpineContour_partner_slot, ginibreSpineSlotEquiv_val, ← hpos]
  exact (cutSpine_partner_slot K (n + 1) T s).symm

end GinibreProducts.Series.TreeContour
