import GinibreProducts.Series.PartialContourGluing
import GinibreProducts.Series.PartialContourMarks
import GinibreProducts.Series.ContourCounting

/-!
# Actual partial-contour corner factors

The lower and upper factors are obtained from the actual forced-spine
cut/glue equivalences.  An upper piece has one fixed peak, including the
depth-zero piece whose fixed peak is its retained terminal core corner.
-/

set_option autoImplicit false
open scoped BigOperators

noncomputable section

namespace GinibreProducts.Series.TreeContour

open PowerSeries

/-- Compatibility cuts out a finite subtype of the actual finite matchings. -/
noncomputable instance partialGinibreContourFintype (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (L : ℕ) :
    Fintype (PartialGinibreContour K phase L) :=
  Fintype.ofFinite _

/-- Every exposed child stores its actual colored full-period matching. -/
theorem card_rawPartialContourForest (K r m : ℕ) [NeZero K]
    (beta : ZMod (2 * K)) :
    Fintype.card (RawPartialContourForest K r beta m) =
      coeff m (fussCatalanSeries K ^ (r + 1)) := by
  change Fintype.card (VectorContourForest K (r + 1) m
    (fun j => beta + (j.val : ZMod (2 * K)))) = _
  rw [card_vectorContourForest, contourSeries_eq_fussCatalanSeries]

/-- Every child mark retains both its child occurrence and its literal slot. -/
theorem card_rawPartialContourForest_marks {K r m : ℕ} [NeZero K]
    {beta : ZMod (2 * K)} (F : RawPartialContourForest K r beta m) :
    Fintype.card (Sigma fun j : Fin (r + 1) =>
      FullColorKMark K (beta + (j.val : ZMod (2 * K))) (F.1.val j)) = m := by
  simp only [Fintype.card_sigma, card_fullColorKMark]
  exact F.1.property

/-- The fixed upper occurrence is disjoint from every attached-child mark. -/
theorem card_rawPartialContourForest_upper_marks {K r m : ℕ} [NeZero K]
    {beta : ZMod (2 * K)} (F : RawPartialContourForest K r beta m) :
    Fintype.card (PUnit ⊕ Sigma fun j : Fin (r + 1) =>
      FullColorKMark K (beta + (j.val : ZMod (2 * K))) (F.1.val j)) = m + 1 := by
  rw [Fintype.card_sum, Fintype.card_punit, card_rawPartialContourForest_marks]
  omega

theorem card_pointedRawPartialContourForest (K r m : ℕ) [NeZero K]
    (beta : ZMod (2 * K)) :
    Fintype.card (Sigma fun F : RawPartialContourForest K r beta m =>
      Sigma fun j : Fin (r + 1) =>
        FullColorKMark K (beta + (j.val : ZMod (2 * K))) (F.1.val j)) =
      m * coeff m (fussCatalanSeries K ^ (r + 1)) := by
  rw [Fintype.card_sigma]
  calc
    (∑ F : RawPartialContourForest K r beta m,
      Fintype.card (Sigma fun j : Fin (r + 1) =>
        FullColorKMark K (beta + (j.val : ZMod (2 * K))) (F.1.val j))) =
        ∑ _F : RawPartialContourForest K r beta m, m := by
      apply Finset.sum_congr rfl
      intro F hF
      exact card_rawPartialContourForest_marks F
    _ = m * Fintype.card (RawPartialContourForest K r beta m) := by
      simp [Nat.mul_comm]
    _ = _ := by rw [card_rawPartialContourForest]

theorem card_pointedUpperRawPartialContourForest (K r m : ℕ) [NeZero K]
    (beta : ZMod (2 * K)) :
    Fintype.card (Sigma fun F : RawPartialContourForest K r beta m =>
      PUnit ⊕ Sigma fun j : Fin (r + 1) =>
        FullColorKMark K (beta + (j.val : ZMod (2 * K))) (F.1.val j)) =
      (m + 1) * coeff m (fussCatalanSeries K ^ (r + 1)) := by
  rw [Fintype.card_sigma]
  calc
    (∑ F : RawPartialContourForest K r beta m,
      Fintype.card (PUnit ⊕ Sigma fun j : Fin (r + 1) =>
        FullColorKMark K (beta + (j.val : ZMod (2 * K))) (F.1.val j))) =
        ∑ _F : RawPartialContourForest K r beta m, (m + 1) := by
      apply Finset.sum_congr rfl
      intro F hF
      exact card_rawPartialContourForest_upper_marks F
    _ = (m + 1) * Fintype.card (RawPartialContourForest K r beta m) := by
      simp [Nat.mul_comm]
    _ = _ := by rw [card_rawPartialContourForest]

@[simp] theorem partialFullContourEquiv_partner_image (K q : ℕ) [NeZero K]
    (phase : ZMod (2 * K))
    (T : PartialGinibreContour K phase (2 * K * (q + 1)))
    (a : Fin (2 * K * (q + 1))) :
    (partialFullContourEquiv K phase (q + 1) T).1.partner
        (contourFinEquiv (2 * K * (q + 1)) a) =
      contourFinEquiv (2 * K * (q + 1)) (T.1.partner a) :=
  LinearMatching.toContour_partner T.1 a

/-- Both the matching and its chosen literal occurrence retain the actual phase. -/
def markedMonotonePartialContourEquiv (K m : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) :
    (PartialGinibreContour K phase (2 * K * m) × FullColorKMark K phase m) ≃
      MarkedGinibreContour K phase m :=
  Equiv.prodCongr (partialFullContourEquiv K phase m)
    (fullColorKMarkEquivPeakCorner K phase m)

@[simp] theorem markedMonotonePartialContourEquiv_position (K q : ℕ) [NeZero K]
    (phase : ZMod (2 * K))
    (T : PartialGinibreContour K phase (2 * K * (q + 1)))
    (a : FullColorKMark K phase (q + 1)) :
    ((markedMonotonePartialContourEquiv K (q + 1) phase (T, a)).2.val).val =
      a.val.val :=
  fullColorKMarkEquivPeakCorner_position K q phase a

/-- A monotone corner carries a full-period contour at its actual phase. -/
theorem card_monotonePartialContour (K m : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) :
    Fintype.card (PartialGinibreContour K phase (2 * K * m)) =
      coeff m (fussCatalanSeries K) := by
  rw [Fintype.card_congr (partialFullContourEquiv K phase m)]
  change contourCount K phase m = _
  rw [contourCount_eq_fussCatalanCoefficient, coeff_fussCatalanSeries]

theorem card_markedMonotonePartialContour (K m : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) :
    Fintype.card (PartialGinibreContour K phase (2 * K * m) ×
      FullColorKMark K phase m) = m * coeff m (fussCatalanSeries K) := by
  rw [Fintype.card_prod, card_fullColorKMark, card_monotonePartialContour]
  exact Nat.mul_comm _ _

/-- The lower partial word has no fixed peak on its skeleton. -/
theorem card_lowerPartialContour (K i m : ℕ) [NeZero K] (hi : i < K) :
    Fintype.card (LowerPartialContour K i m) =
      coeff m (fussCatalanSeries K ^ (i + 1)) := by
  rw [Fintype.card_congr (lowerPartialContourEquiv K i m hi)]
  exact card_rawPartialContourForest K i m 0

/-- Cutting the upper forced spine leaves `K-i+1` ordered full contours. -/
theorem card_upperPartialContour (K i m : ℕ) [NeZero K]
    (hi0 : 0 < i) (hiK : i ≤ K) :
    Fintype.card (UpperPartialContour K i m) =
      coeff m (fussCatalanSeries K ^ (K - i + 1)) := by
  rw [Fintype.card_congr (upperPartialContourEquiv K i m hi0 hiK)]
  exact card_rawPartialContourForest K (K - i) m (K : ZMod (2 * K))

theorem card_lowerPartialContour_marks (K i m : ℕ) [NeZero K] (hi : i < K)
    (T : LowerPartialContour K i m) :
    Fintype.card (PartialColorKMark K ((2 * K - i : ℕ) : ZMod (2 * K))
      (2 * i + 2 * K * m)) = m := by
  rw [Fintype.card_congr (lowerPartialMarkCutEquiv K i m hi T)]
  exact card_rawPartialContourForest_marks (lowerPartialContourEquiv K i m hi T)

theorem card_upperPartialContour_marks (K i m : ℕ) [NeZero K]
    (hi0 : 0 < i) (hiK : i ≤ K) (T : UpperPartialContour K i m) :
    Fintype.card (UpperPartialCorner K i m) = m + 1 := by
  rw [Fintype.card_congr (upperPartialMarkCutEquiv K i m hi0 hiK T)]
  exact card_rawPartialContourForest_upper_marks
    (upperPartialContourEquiv K i m hi0 hiK T)

theorem card_lowerMarkedPartialContour (K i m : ℕ) [NeZero K] (hi : i < K) :
    Fintype.card (LowerMarkedPartialContour K i m) =
      m * coeff m (fussCatalanSeries K ^ (i + 1)) := by
  rw [Fintype.card_congr (lowerMarkedPartialContourEquiv K i m hi)]
  exact card_pointedRawPartialContourForest K i m 0

theorem card_upperMarkedPartialContour (K i m : ℕ) [NeZero K]
    (hi0 : 0 < i) (hiK : i ≤ K) :
    Fintype.card (UpperMarkedPartialContour K i m) =
      (m + 1) * coeff m (fussCatalanSeries K ^ (K - i + 1)) := by
  rw [Fintype.card_congr (upperMarkedPartialContourEquiv K i m hi0 hiK)]
  exact card_pointedUpperRawPartialContourForest K (K - i) m (K : ZMod (2 * K))

/-- The fixed upper peak contributes one power of `X`, also at depth zero. -/
theorem card_upperPartialContour_eq_coeff_X (K i m : ℕ) [NeZero K]
    (hi0 : 0 < i) (hiK : i ≤ K) :
    Fintype.card (UpperPartialContour K i m) =
      coeff (m + 1) (X * fussCatalanSeries K ^ (K - i + 1)) := by
  rw [coeff_succ_X_mul]
  exact card_upperPartialContour K i m hi0 hiK

/-- Grade an actual upper partial contour by all its retained peak
occurrences, including the fixed closing or terminal core corner. -/
def UpperPartialAtPeaks (K i : ℕ) [NeZero K] : ℕ → Type
  | 0 => PEmpty
  | m + 1 => UpperPartialContour K i m

instance (K i n : ℕ) [NeZero K] : Fintype (UpperPartialAtPeaks K i n) := by
  cases n with
  | zero => unfold UpperPartialAtPeaks; infer_instance
  | succ m => unfold UpperPartialAtPeaks; infer_instance

/-- The whole upper family has the literal corner factor `X*F^(K-i+1)`. -/
theorem card_upperPartialAtPeaks (K i n : ℕ) [NeZero K]
    (hi0 : 0 < i) (hiK : i ≤ K) :
    Fintype.card (UpperPartialAtPeaks K i n) =
      coeff n (X * fussCatalanSeries K ^ (K - i + 1)) := by
  cases n with
  | zero => simp [UpperPartialAtPeaks]
  | succ m => exact card_upperPartialContour_eq_coeff_X K i m hi0 hiK

/-- Pointing chooses one retained literal occurrence in the upper piece. -/
def PointedUpperPartialAtPeaks (K i : ℕ) [NeZero K] : ℕ → Type
  | 0 => PEmpty
  | m + 1 => UpperMarkedPartialContour K i m

instance (K i n : ℕ) [NeZero K] : Fintype (PointedUpperPartialAtPeaks K i n) := by
  cases n with
  | zero => unfold PointedUpperPartialAtPeaks; infer_instance
  | succ m => unfold PointedUpperPartialAtPeaks; infer_instance

theorem card_pointedUpperPartialAtPeaks (K i n : ℕ) [NeZero K]
    (hi0 : 0 < i) (hiK : i ≤ K) :
    Fintype.card (PointedUpperPartialAtPeaks K i n) =
      n * coeff n (X * fussCatalanSeries K ^ (K - i + 1)) := by
  cases n with
  | zero => simp [PointedUpperPartialAtPeaks]
  | succ m =>
      simpa only [PointedUpperPartialAtPeaks, ← Nat.card_eq_fintype_card,
        coeff_succ_X_mul] using
        card_upperMarkedPartialContour K i m hi0 hiK

end GinibreProducts.Series.TreeContour
