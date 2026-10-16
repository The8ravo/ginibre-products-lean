import GinibreProducts.Series.ContourDecomposition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.ModEq

/-!
# The actual intervals left by the ascending spine

The interval endpoints are extracted from the mates in the given contour.
The bounds and the total side count below are consequences of those actual
mates.  This is part of constructing the first-spine cut; it does not yet
assert the inverse gluing bijection.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Series.TreeContour

/-- Ascending order of the actual descending-spine occurrences. -/
def reversedSpineMate (K m : ℕ) [NeZero K]
    (T : NonemptyGinibreContour K m 0) (i : Fin K) : ℕ :=
  spineMate K m T (Fin.rev i)

theorem reversedSpineMate_residue (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) (i : Fin K) :
    reversedSpineMate K m T i % (2 * K) = K + i.val := by
  have h := spineMate_residue K m T (Fin.rev i)
  have hi := i.isLt
  simp only [Fin.val_rev] at h
  dsimp [reversedSpineMate]
  omega

theorem reversedSpineMate_strictMono (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) : StrictMono (reversedSpineMate K m T) := by
  intro i j hij
  have hrev : (Fin.rev j).val < (Fin.rev i).val := by
    have hi := i.isLt
    have hj := j.isLt
    change i.val < j.val at hij
    simp only [Fin.val_rev]
    omega
  exact spineMate_strictAnti K m T hrev

theorem reversedSpineMate_lt (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) (i : Fin K) :
    reversedSpineMate K m T i < 2 * K * m :=
  (T.1.partner (ascendingSlot K m (Fin.rev i))).val_lt

/-- Start of the innermost gap, each subsequent gap, and the outer suffix. -/
def spineGapStart (K m : ℕ) [NeZero K]
    (T : NonemptyGinibreContour K m 0) : Fin (K + 1) → ℕ :=
  Fin.cons K (fun i => reversedSpineMate K m T i + 1)

/-- End of the innermost gap, each subsequent gap, and the outer suffix. -/
def spineGapEnd (K m : ℕ) [NeZero K]
    (T : NonemptyGinibreContour K m 0) : Fin (K + 1) → ℕ :=
  Fin.snoc (reversedSpineMate K m T) (2 * K * m)

/-- Number of actual side occurrences left in one gap. -/
def spineGapLength (K m : ℕ) [NeZero K]
    (T : NonemptyGinibreContour K m 0) (j : Fin (K + 1)) : ℕ :=
  spineGapEnd K m T j - spineGapStart K m T j

theorem spineGapStart_le_end (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) (j : Fin (K + 1)) :
    spineGapStart K m T j ≤ spineGapEnd K m T j := by
  by_cases hj0 : j.val = 0
  · have hj : j = 0 := Fin.ext hj0
    subst j
    simp only [spineGapStart, spineGapEnd, Fin.cons_zero, Fin.snoc_apply_zero]
    exact le_spineMate K m T (Fin.rev 0)
  · let prev : Fin K := ⟨j.val - 1, by have hj := j.isLt; omega⟩
    have hjprev : j = prev.succ := by apply Fin.ext; dsimp [prev]; omega
    have hstart : spineGapStart K m T j = reversedSpineMate K m T prev + 1 := by
      simp only [spineGapStart, hjprev, Fin.cons_succ]
    by_cases hjK : j.val < K
    · let curr : Fin K := ⟨j.val, hjK⟩
      have hjcurr : j = curr.castSucc := by apply Fin.ext; rfl
      have hend : spineGapEnd K m T j = reversedSpineMate K m T curr := by
        simp only [spineGapEnd, hjcurr, Fin.snoc_castSucc]
      rw [hstart, hend]
      have hlt : prev < curr := by change j.val - 1 < j.val; omega
      have h := reversedSpineMate_strictMono K m T hlt
      omega
    · have hjlast : j = Fin.last K := by apply Fin.ext; have hj := j.isLt; simp; omega
      have hend : spineGapEnd K m T j = 2 * K * m := by
        simp only [spineGapEnd, hjlast, Fin.snoc_last]
      rw [hstart, hend]
      have h := reversedSpineMate_lt K m T prev
      omega

/-- Endpoints of every cut interval lie in the original contour. -/
theorem spineGapEnd_le_length (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) (j : Fin (K + 1)) :
    spineGapEnd K m T j ≤ 2 * K * m := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [spineGapEnd]
  · simpa only [spineGapEnd, Fin.snoc_castSucc] using
      (reversedSpineMate_lt K m T i).le

/-- Adding a gap's length to its start recovers its actual endpoint. -/
theorem spineGapStart_add_length (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) (j : Fin (K + 1)) :
    spineGapStart K m T j + spineGapLength K m T j = spineGapEnd K m T j :=
  Nat.add_sub_of_le (spineGapStart_le_end K m T j)

/-- The removed ascending spine and its mates use exactly `2*K` sides.
Every other side occurs in precisely one of the `K+1` literal intervals. -/
theorem sum_spineGapLength (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) :
    (∑ j : Fin (K + 1), spineGapLength K m T j) = 2 * K * m - 2 * K := by
  have hs : (∑ j : Fin (K + 1), spineGapLength K m T j) +
      (∑ j : Fin (K + 1), spineGapStart K m T j) =
      ∑ j : Fin (K + 1), spineGapEnd K m T j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.add_comm]
    exact spineGapStart_add_length K m T j
  have hstart : (∑ j : Fin (K + 1), spineGapStart K m T j) =
      K + ((∑ i : Fin K, reversedSpineMate K m T i) + K) := by
    simp only [spineGapStart, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, Nat.mul_one]
  have hend : (∑ j : Fin (K + 1), spineGapEnd K m T j) =
      (∑ i : Fin K, reversedSpineMate K m T i) + 2 * K * m := by
    simp only [spineGapEnd, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rw [hstart, hend] at hs
  omega

/-- Every gap ends at the same periodic position at which it starts. -/
theorem spineGapEnd_mod (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) (j : Fin (K + 1)) :
    spineGapEnd K m T j % (2 * K) = (K + j.val) % (2 * K) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [spineGapEnd, Fin.snoc_last, Fin.val_last]
    rw [show K + K = 2 * K by omega]
    simp
  · simp only [spineGapEnd, Fin.snoc_castSucc, Fin.val_castSucc,
      reversedSpineMate_residue]
    symm
    apply Nat.mod_eq_of_lt
    have hi := i.isLt
    omega

theorem spineGapStart_mod (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) (j : Fin (K + 1)) :
    spineGapStart K m T j % (2 * K) = (K + j.val) % (2 * K) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [spineGapStart]
  · simp only [spineGapStart, Fin.cons_succ, Fin.val_succ]
    rw [Nat.add_mod, reversedSpineMate_residue]
    have hP : 1 < 2 * K := by have := NeZero.pos K; omega
    rw [Nat.mod_eq_of_lt hP, Nat.add_assoc]

/-- Whole periods are a proved property of the actual cut intervals. -/
theorem spineGapLength_dvd (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) (j : Fin (K + 1)) :
    2 * K ∣ spineGapLength K m T j := by
  apply (Nat.modEq_iff_dvd' (spineGapStart_le_end K m T j)).1
  change spineGapStart K m T j % (2 * K) = spineGapEnd K m T j % (2 * K)
  rw [spineGapStart_mod, spineGapEnd_mod]

/-- The number of color-`K` corner occurrences in one actual cut subtree. -/
def spineGapPeriods (K m : ℕ) [NeZero K]
    (T : NonemptyGinibreContour K m 0) (j : Fin (K + 1)) : ℕ :=
  spineGapLength K m T j / (2 * K)

theorem period_mul_spineGapPeriods (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) (j : Fin (K + 1)) :
    2 * K * spineGapPeriods K m T j = spineGapLength K m T j := by
  unfold spineGapPeriods
  rw [Nat.mul_comm, Nat.div_mul_cancel (spineGapLength_dvd K m T j)]

/-- The extracted child sizes sum to one less than the original size. -/
theorem sum_spineGapPeriods (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) :
    (∑ j : Fin (K + 1), spineGapPeriods K m T j) = m - 1 := by
  apply Nat.eq_of_mul_eq_mul_left (NeZero.pos (2 * K))
  rw [Finset.mul_sum]
  simp_rw [period_mul_spineGapPeriods]
  rw [sum_spineGapLength, Nat.mul_sub_left_distrib, Nat.mul_one]

/-- Pairing-invariance of every actual spine interval, proved from
noncrossing rather than added to the decomposition data. -/
theorem spineGap_closed (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) (j : Fin (K + 1))
    {x : ZMod (2 * K * m)}
    (hlo : spineGapStart K m T j ≤ x.val)
    (hhi : x.val < spineGapEnd K m T j) :
    spineGapStart K m T j ≤ (T.1.partner x).val ∧
      (T.1.partner x).val < spineGapEnd K m T j := by
  by_cases hj0 : j.val = 0
  · have hj : j = 0 := Fin.ext hj0
    subst j
    simp only [spineGapStart, spineGapEnd, Fin.cons_zero, Fin.snoc_apply_zero] at *
    have ha : (ascendingSlot K m (Fin.rev (0 : Fin K))).val = K - 1 := by
      rw [ascendingSlot_val, Fin.val_rev]
      simp
    have hax : (ascendingSlot K m (Fin.rev (0 : Fin K))).val < x.val := by
      rw [ha]
      have := NeZero.pos K
      omega
    have hc := T.1.partner_mem_openInterval hax hhi
    rw [ha] at hc
    constructor
    · have := NeZero.pos K; omega
    · exact hc.2
  · let prev : Fin K := ⟨j.val - 1, by have hj := j.isLt; omega⟩
    have hjprev : j = prev.succ := by apply Fin.ext; dsimp [prev]; omega
    have hstart : spineGapStart K m T j = reversedSpineMate K m T prev + 1 := by
      simp only [spineGapStart, hjprev, Fin.cons_succ]
    by_cases hjK : j.val < K
    · let curr : Fin K := ⟨j.val, hjK⟩
      have hjcurr : j = curr.castSucc := by apply Fin.ext; rfl
      have hend : spineGapEnd K m T j = reversedSpineMate K m T curr := by
        simp only [spineGapEnd, hjcurr, Fin.snoc_castSucc]
      have hab : (ascendingSlot K m (Fin.rev prev)).val =
          (ascendingSlot K m (Fin.rev curr)).val + 1 := by
        simp only [ascendingSlot_val, Fin.val_rev]
        dsimp [prev, curr]
        have hj := j.isLt
        omega
      have hbp : (ascendingSlot K m (Fin.rev prev)).val <
          (T.1.partner (ascendingSlot K m (Fin.rev prev))).val := by
        rw [ascendingSlot_val]
        have hi := (Fin.rev prev).isLt
        exact lt_of_lt_of_le hi (le_spineMate K m T (Fin.rev prev))
      rw [hstart] at hlo
      rw [hend] at hhi
      rw [hstart, hend]
      have hleft : (T.1.partner (ascendingSlot K m (Fin.rev prev))).val < x.val := by
        change reversedSpineMate K m T prev < x.val
        omega
      have hc := T.1.partner_mem_between_mates hab hbp hleft hhi
      change reversedSpineMate K m T prev < (T.1.partner x).val ∧
        (T.1.partner x).val < reversedSpineMate K m T curr at hc
      omega
    · have hjlast : j = Fin.last K := by apply Fin.ext; have hj := j.isLt; simp; omega
      have hend : spineGapEnd K m T j = 2 * K * m := by
        simp only [spineGapEnd, hjlast, Fin.snoc_last]
      have hprev : Fin.rev prev = 0 := by
        apply Fin.ext
        simp only [Fin.val_rev, Fin.val_zero]
        dsimp [prev]
        have hj := j.isLt
        omega
      have hs : reversedSpineMate K m T prev = (T.1.partner 0).val := by
        simp only [reversedSpineMate, hprev, spineMate, ascendingSlot, Fin.val_zero,
          Nat.cast_zero]
      rw [hstart, hs] at hlo
      rw [hend] at hhi
      rw [hstart, hs, hend]
      have hc := T.1.partner_mem_tail (by omega : (T.1.partner 0).val < x.val)
      have hp := (T.1.partner x).val_lt
      omega

theorem cutSpineChild_bound (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) (j : Fin (K + 1)) (q : ℕ)
    (hperiod : spineGapPeriods K m T j = q + 1) :
    spineGapStart K m T j + 2 * K * (q + 1) ≤ 2 * K * m := by
  have hlen : 2 * K * (q + 1) = spineGapLength K m T j := by
    simpa only [hperiod] using period_mul_spineGapPeriods K m T j
  rw [hlen, spineGapStart_add_length]
  exact spineGapEnd_le_length K m T j

theorem cutSpineChild_closed (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) (j : Fin (K + 1)) (q : ℕ)
    (hperiod : spineGapPeriods K m T j = q + 1)
    (a : ZMod (2 * K * (q + 1))) :
    spineGapStart K m T j ≤
      (T.1.partner (intervalEmbedding (spineGapStart K m T j)
        (cutSpineChild_bound K m T j q hperiod) a)).val ∧
    (T.1.partner (intervalEmbedding (spineGapStart K m T j)
      (cutSpineChild_bound K m T j q hperiod) a)).val <
      spineGapStart K m T j + 2 * K * (q + 1) := by
  have hlen : 2 * K * (q + 1) = spineGapLength K m T j := by
    simpa only [hperiod] using period_mul_spineGapPeriods K m T j
  have he : spineGapStart K m T j + 2 * K * (q + 1) = spineGapEnd K m T j := by
    rw [hlen]
    exact spineGapStart_add_length K m T j
  have ha := a.val_lt
  have hx : (intervalEmbedding (spineGapStart K m T j)
      (cutSpineChild_bound K m T j q hperiod) a).val =
      spineGapStart K m T j + a.val := intervalEmbedding_val _ _ _
  have h := spineGap_closed K m T j
    (x := intervalEmbedding (spineGapStart K m T j)
      (cutSpineChild_bound K m T j q hperiod) a)
    (by rw [hx]; omega) (by rw [hx]; omega)
  rw [he]
  exact h

/-- The positive branch keeps the restricted matching as its literal data;
phase changes occur only in its compatibility proof. -/
noncomputable def cutSpineChildPositive (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) (j : Fin (K + 1)) (q : ℕ)
    (hperiod : spineGapPeriods K m T j = q + 1) :
    NonemptyGinibreContour K (q + 1) ((K + j.val : ℕ) : ZMod (2 * K)) := by
  let hb := cutSpineChild_bound K m T j q hperiod
  let hc := cutSpineChild_closed K m T j q hperiod
  refine ⟨restrictInterval T.1 (spineGapStart K m T j) hb hc, ?_⟩
  have hp : (spineGapStart K m T j : ZMod (2 * K)) =
      ((K + j.val : ℕ) : ZMod (2 * K)) := by
    apply ZMod.val_injective (2 * K)
    simp only [ZMod.val_natCast]
    exact spineGapStart_mod K m T j
  let child := restrictGinibreContour K m (q + 1) 0 T
    (spineGapStart K m T j) hb hc
  have hcompat := child.2
  change Compatible (periodMap K (q + 1)) (ginibreLetter K) reverseLetter
    (0 + (spineGapStart K m T j : ZMod (2 * K)))
    (restrictInterval T.1 (spineGapStart K m T j) hb hc) at hcompat
  simpa only [zero_add, hp] using hcompat

theorem cutSpineChildPositive_partner_image (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) (j : Fin (K + 1)) (q : ℕ)
    (hperiod : spineGapPeriods K m T j = q + 1)
    (a : ZMod (2 * K * (q + 1))) :
    intervalEmbedding (spineGapStart K m T j) (cutSpineChild_bound K m T j q hperiod)
      ((cutSpineChildPositive K m T j q hperiod).1.partner a) =
      T.1.partner (intervalEmbedding (spineGapStart K m T j)
        (cutSpineChild_bound K m T j q hperiod) a) := by
  change intervalEmbedding (spineGapStart K m T j) (cutSpineChild_bound K m T j q hperiod)
      ((restrictInterval T.1 (spineGapStart K m T j)
        (cutSpineChild_bound K m T j q hperiod) (cutSpineChild_closed K m T j q hperiod)).partner a) = _
  exact restrict_partner_image T.1
    (intervalEmbedding (spineGapStart K m T j) (cutSpineChild_bound K m T j q hperiod))
    (intervalEmbedding_order (spineGapStart K m T j) (cutSpineChild_bound K m T j q hperiod))
    (interval_closed T.1 (spineGapStart K m T j) (cutSpineChild_bound K m T j q hperiod)
      (cutSpineChild_closed K m T j q hperiod)) a

/-- Assemble the zero contour or a positive contour from its actual size. -/
noncomputable def ginibreContourBySize {K : ℕ} [NeZero K]
    {phase : ZMod (2 * K)} (d : ℕ)
    (child : (q : ℕ) → d = q + 1 → NonemptyGinibreContour K (q + 1) phase) :
    GinibreContour K phase d :=
  match d with
  | 0 => PUnit.unit
  | q + 1 => child q rfl

theorem ginibreContourBySize_heq_positive {K : ℕ} [NeZero K]
    {phase : ZMod (2 * K)} (d : ℕ)
    (child : (q : ℕ) → d = q + 1 → NonemptyGinibreContour K (q + 1) phase)
    (q : ℕ) (hperiod : d = q + 1) :
    HEq (ginibreContourBySize d child) (child q hperiod) := by
  subst d
  rfl

/-- Extract one actual child contour, retaining its fixed raw starting phase
`K+j`.  The outer suffix has phase `2*K=0`. -/
noncomputable def cutSpineChild (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) (j : Fin (K + 1)) :
    GinibreContour K ((K + j.val : ℕ) : ZMod (2 * K)) (spineGapPeriods K m T j) :=
  ginibreContourBySize (spineGapPeriods K m T j) (cutSpineChildPositive K m T j)

theorem cutSpineChild_heq_positive (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) (j : Fin (K + 1)) (q : ℕ)
    (hperiod : spineGapPeriods K m T j = q + 1) :
    HEq (cutSpineChild K m T j) (cutSpineChildPositive K m T j q hperiod) := by
  exact ginibreContourBySize_heq_positive (spineGapPeriods K m T j)
    (cutSpineChildPositive K m T j) q hperiod

/-- The actual raw child data at a root cut.  The sum law is a subtype
condition on the computed size vector, and each child keeps its own phase. -/
abbrev RawContourForest (K n : ℕ) [NeZero K] :=
  Sigma fun d : {d : Fin (K + 1) → ℕ // (∑ j, d j) = n} =>
    (j : Fin (K + 1)) →
      GinibreContour K ((K + j.val : ℕ) : ZMod (2 * K)) (d.val j)

/-- The forward root cut, assembled from the proved actual size allocation
and the actual restricted contour matchings. -/
noncomputable def cutSpineForest (K m : ℕ) [NeZero K] [NeZero m]
    (T : NonemptyGinibreContour K m 0) : RawContourForest K (m - 1) :=
  ⟨⟨spineGapPeriods K m T, sum_spineGapPeriods K m T⟩, cutSpineChild K m T⟩

end GinibreProducts.Series.TreeContour
