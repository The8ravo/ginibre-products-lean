import GinibreProducts.Series.SpineGapSizes
import GinibreProducts.Series.ContourGluing

/-!
# Shared root-cut and root-glue interfaces

The cut uses the actual pairing-invariant intervals.  The glue uses the
actual ordered side occurrences.  The shared helpers record the sole size
transport and recover the literal interval positions from their lengths.
The two inverse identities are proved in separate modules.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Series.TreeContour

/-- Transport only the number of whole periods. -/
noncomputable def castNonemptyContour {K m m' : ℕ} [NeZero K]
    {phase : ZMod (2 * K)} (h : m = m')
    (T : NonemptyGinibreContour K m phase) : NonemptyGinibreContour K m' phase :=
  h ▸ T

theorem castNonemptyContour_heq {K m m' : ℕ} [NeZero K]
    {phase : ZMod (2 * K)} (h : m = m')
    (T : NonemptyGinibreContour K m phase) : HEq (castNonemptyContour h T) T := by
  cases h
  rfl

/-- The size transport leaves every literal side-position partner unchanged. -/
theorem castNonemptyContour_partner_natCast_val {K m m' : ℕ} [NeZero K]
    {phase : ZMod (2 * K)} (h : m = m')
    (T : NonemptyGinibreContour K m phase) (a : ℕ) :
    ((castNonemptyContour h T).1.partner (a : ZMod (2 * K * m'))).val =
      (T.1.partner (a : ZMod (2 * K * m))).val := by
  cases h
  rfl

/-- Read a child of known positive size in the positive contour type. -/
def ginibreContourPositive {K d : ℕ} [NeZero K] {phase : ZMod (2 * K)}
    (T : GinibreContour K phase d) (q : ℕ) (h : d = q + 1) :
    NonemptyGinibreContour K (q + 1) phase := by
  subst d
  exact T

theorem ginibreContourPositive_heq {K d : ℕ} [NeZero K]
    {phase : ZMod (2 * K)} (T : GinibreContour K phase d)
    (q : ℕ) (h : d = q + 1) : HEq (ginibreContourPositive T q h) T := by
  cases h
  rfl

theorem ginibreContour_heq_zero {K d e : ℕ} [NeZero K]
    {phase : ZMod (2 * K)} (T : GinibreContour K phase d)
    (U : GinibreContour K phase e) (hd : d = 0) (he : e = 0) : HEq T U := by
  subst d
  subst e
  change PUnit at T U
  cases T
  cases U
  rfl

theorem ginibreChildLinear_partner_positive_val (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (d : ℕ) (T : GinibreContour K phase d)
    (q : ℕ) (h : d = q + 1) (a : Fin (2 * K * d)) :
    ((ginibreChildLinear K phase d T).partner a).val =
      ((ginibreContourPositive T q h).1.partner
        (a.val : ZMod (2 * K * (q + 1)))).val := by
  cases d with
  | zero => omega
  | succ d =>
    have hq : q = d := by omega
    subst q
    cases h
    rfl

theorem ginibreContourPositive_cutSpineChild (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) (j : Fin (K + 1)) (q : ℕ)
    (hperiod : spineGapPeriods K m T j = q + 1) :
    ginibreContourPositive (cutSpineChild K m T j) q hperiod =
      cutSpineChildPositive K m T j q hperiod := by
  exact eq_of_heq ((ginibreContourPositive_heq (cutSpineChild K m T j) q hperiod).trans
    (cutSpineChild_heq_positive K m T j q hperiod))

/-- The child-side partner in the glued slot carrier is the original
parent-contour partner, in the same literal interval coordinates. -/
theorem cutSpineLinear_partner_parent (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) (j : Fin (K + 1))
    (x : Fin (2 * K * spineGapPeriods K m T j)) :
    (T.1.partner (((spineGapStart K m T j + x.val : ℕ) :
      ZMod (2 * K * m)))).val =
      spineGapStart K m T j +
        ((ginibreChildLinear K ((K + j.val : ℕ) : ZMod (2 * K))
          (spineGapPeriods K m T j) (cutSpineChild K m T j)).partner x).val := by
  by_cases hz : spineGapPeriods K m T j = 0
  · have hx := x.isLt
    have hzero : 2 * K * spineGapPeriods K m T j = 0 := by rw [hz, Nat.mul_zero]
    omega
  · let q := spineGapPeriods K m T j - 1
    have hperiod : spineGapPeriods K m T j = q + 1 := by dsimp [q]; omega
    have hx : x.val < 2 * K * (q + 1) := by
      have hxl := x.isLt
      have hmul := congrArg (fun d : ℕ => 2 * K * d) hperiod
      omega
    let a : ZMod (2 * K * (q + 1)) := (x.val : ℕ)
    have ha : a.val = x.val := ZMod.val_natCast_of_lt hx
    have hea : intervalEmbedding (spineGapStart K m T j)
        (cutSpineChild_bound K m T j q hperiod) a =
        (((spineGapStart K m T j + x.val : ℕ) : ZMod (2 * K * m))) := by
      change (((spineGapStart K m T j + a.val : ℕ) : ZMod (2 * K * m))) = _
      rw [ha]
    have himage := congrArg ZMod.val
      (cutSpineChildPositive_partner_image K m T j q hperiod a)
    rw [intervalEmbedding_val, hea] at himage
    have hlinear := ginibreChildLinear_partner_positive_val K
      ((K + j.val : ℕ) : ZMod (2 * K)) (spineGapPeriods K m T j)
      (cutSpineChild K m T j) q hperiod x
    rw [ginibreContourPositive_cutSpineChild] at hlinear
    rw [hlinear]
    exact himage.symm

/-- The root cut at a positive size. -/
noncomputable def rootContourCut (K n : ℕ) [NeZero K]
    (T : GinibreContour K 0 (n + 1)) : RawContourForest K n :=
  cutSpineForest K (n + 1) T

/-- Restore a root spine above the ordered raw child contours.  The only
transport is the recorded child-size sum. -/
noncomputable def rootContourGlue (K n : ℕ) [NeZero K]
    (F : RawContourForest K n) : GinibreContour K 0 (n + 1) :=
  castNonemptyContour (congrArg (fun q : ℕ => q + 1) F.1.property)
    (glueGinibreContour K F.1.val F.2)

theorem rootContourGlue_heq (K n : ℕ) [NeZero K] (F : RawContourForest K n) :
    HEq (rootContourGlue K n F) (glueGinibreContour K F.1.val F.2) :=
  castNonemptyContour_heq (congrArg (fun q : ℕ => q + 1) F.1.property)
    (glueGinibreContour K F.1.val F.2)

theorem rootContourGlue_partner_val (K n : ℕ) [NeZero K]
    (F : RawContourForest K n) (a : ℕ) :
    ((rootContourGlue K n F).1.partner (a : ZMod (2 * K * (n + 1)))).val =
      ((glueGinibreContour K F.1.val F.2).1.partner
        (a : ZMod (2 * K * ((∑ j, F.1.val j) + 1)))).val :=
  castNonemptyContour_partner_natCast_val (congrArg (fun q : ℕ => q + 1) F.1.property)
    (glueGinibreContour K F.1.val F.2) a

theorem spineGapStart_succ (K m : ℕ) [NeZero K]
    (T : NonemptyGinibreContour K m 0) (i : Fin K) :
    spineGapStart K m T i.succ = spineGapEnd K m T i.castSucc + 1 := by
  simp only [spineGapStart, spineGapEnd, Fin.cons_succ, Fin.snoc_castSucc]

/-- The actual gap starts are recovered by summing the preceding lengths. -/
theorem spineGapStart_eq_spineChildStart (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) (j : Fin (K + 1)) :
    spineGapStart K m T j = spineChildStart (spineGapLength K m T) j := by
  refine Fin.induction ?_ (fun i ih => ?_) j
  · simp only [spineGapStart, Fin.cons_zero, spineChildStart_zero]
  · rw [spineGapStart_succ, spineChildStart_succ,
      ← spineGapStart_add_length K m T i.castSucc, ih]
    rfl

/-- The actual gap ends, including all spine closing occurrences, are
recovered by the same cumulative-length formula. -/
theorem spineGapEnd_eq_spineChildEnd (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) (j : Fin (K + 1)) :
    spineGapEnd K m T j = spineChildEnd (spineGapLength K m T) j := by
  rw [← spineGapStart_add_length K m T j, spineGapStart_eq_spineChildStart]
  rfl

theorem reversedSpineMate_eq_spineChildEnd (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) (i : Fin K) :
    reversedSpineMate K m T i =
      spineChildEnd (spineGapLength K m T) i.castSucc := by
  simpa only [spineGapEnd, Fin.snoc_castSucc] using
    spineGapEnd_eq_spineChildEnd K m T i.castSucc

/-- The lengths used to reconstruct the spine are exactly the original
lengths extracted at the cut. -/
theorem spineGapLength_eq_spineChildLengths (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) :
    spineGapLength K m T = spineChildLengths (spineGapPeriods K m T) := by
  funext j
  exact (period_mul_spineGapPeriods K m T j).symm

end GinibreProducts.Series.TreeContour
