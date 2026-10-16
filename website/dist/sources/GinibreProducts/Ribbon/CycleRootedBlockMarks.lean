import GinibreProducts.Ribbon.CycleBlockContourCounting
import GinibreProducts.Ribbon.OwnedCornerSeries

/-!
# Literal whole-face marks on rooted block contours

A mark retains its corner occurrence, side and finite local position.
Upper terminal occurrences belong to the actual `CornerMark` carrier.
The factors are derived by summing these carriers over the actual grades.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.CycleRootedBlockMarks
noncomputable section
attribute [local instance] Classical.propDecidable

open CycleBlockContourCounting OwnedCornerSeries PowerSeries Series

variable {K r : ℕ} [NeZero K]

abbrev OneFaceMark (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) {n : ℕ}
    (T : OneFaceAt B phase n) :=
  Sigma fun p : CornerOccurrence B × Bool =>
    CornerMark K (phase p.1 p.2) (corner B p.1) (T.1.val p) (T.2 p)

abbrev TwoFaceLeftMark (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) {n m : ℕ}
    (T : TwoFaceAt B phase n m) :=
  Sigma fun q : CornerOccurrence B =>
    CornerMark K (phase q false) (corner B q) (T.1.val q) (T.2.2 q).1

abbrev TwoFaceRightMark (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) {n m : ℕ}
    (T : TwoFaceAt B phase n m) :=
  Sigma fun q : CornerOccurrence B =>
    CornerMark K (phase q true) (corner B q) (T.2.1.val q) (T.2.2 q).2

instance oneFaceMarkFintype (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) {n : ℕ}
    (T : OneFaceAt B phase n) : Fintype (OneFaceMark B phase T) := inferInstance

instance twoFaceLeftMarkFintype (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) {n m : ℕ}
    (T : TwoFaceAt B phase n m) : Fintype (TwoFaceLeftMark B phase T) := inferInstance

instance twoFaceRightMarkFintype (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) {n m : ℕ}
    (T : TwoFaceAt B phase n m) : Fintype (TwoFaceRightMark B phase T) := inferInstance

theorem natCard_oneFaceMark (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) {n : ℕ}
    (T : OneFaceAt B phase n) : Nat.card (OneFaceMark B phase T) = n := by
  rw [Nat.card_sigma]
  calc
    (∑ p : CornerOccurrence B × Bool,
        Nat.card (CornerMark K (phase p.1 p.2) (corner B p.1) (T.1.val p) (T.2 p))) =
        ∑ p, T.1.val p := by
      apply Finset.sum_congr rfl
      intro p _
      exact natCard_cornerMark K _ _ _ _ (corner_admissible B p.1)
    _ = n := T.1.property

theorem natCard_twoFaceLeftMark (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) {n m : ℕ}
    (T : TwoFaceAt B phase n m) : Nat.card (TwoFaceLeftMark B phase T) = n := by
  rw [Nat.card_sigma]
  calc
    (∑ q : CornerOccurrence B,
        Nat.card (CornerMark K (phase q false) (corner B q) (T.1.val q) (T.2.2 q).1)) =
        ∑ q, T.1.val q := by
      apply Finset.sum_congr rfl
      intro q _
      exact natCard_cornerMark K _ _ _ _ (corner_admissible B q)
    _ = n := T.1.property

theorem natCard_twoFaceRightMark (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) {n m : ℕ}
    (T : TwoFaceAt B phase n m) : Nat.card (TwoFaceRightMark B phase T) = m := by
  rw [Nat.card_sigma]
  calc
    (∑ q : CornerOccurrence B,
        Nat.card (CornerMark K (phase q true) (corner B q) (T.2.1.val q) (T.2.2 q).2)) =
        ∑ q, T.2.1.val q := by
      apply Finset.sum_congr rfl
      intro q _
      exact natCard_cornerMark K _ _ _ _ (corner_admissible B q)
    _ = m := T.2.1.property

abbrev PointedOneFaceAt (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) (n : ℕ) :=
  Sigma fun T : OneFaceAt B phase n => OneFaceMark B phase T

abbrev PointedTwoFaceAt (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) (n m : ℕ) :=
  Sigma fun T : TwoFaceAt B phase n m =>
    TwoFaceLeftMark B phase T × TwoFaceRightMark B phase T

instance pointedOneFaceAtFintype (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) (n : ℕ) :
    Fintype (PointedOneFaceAt B phase n) := inferInstance

instance pointedTwoFaceAtFintype (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) (n m : ℕ) :
    Fintype (PointedTwoFaceAt B phase n m) := inferInstance

theorem natCard_pointedOneFaceAt (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) (n : ℕ) :
    Nat.card (PointedOneFaceAt B phase n) = n * Nat.card (OneFaceAt B phase n) := by
  rw [Nat.card_sigma]
  calc
    (∑ T : OneFaceAt B phase n, Nat.card (OneFaceMark B phase T)) =
        ∑ _T : OneFaceAt B phase n, n := by
      apply Finset.sum_congr rfl
      intro T _
      exact natCard_oneFaceMark B phase T
    _ = n * Nat.card (OneFaceAt B phase n) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.card_eq_fintype_card]
      exact Nat.mul_comm _ _

theorem natCard_pointedTwoFaceAt (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) (n m : ℕ) :
    Nat.card (PointedTwoFaceAt B phase n m) =
      (n * m) * Nat.card (TwoFaceAt B phase n m) := by
  rw [Nat.card_sigma]
  calc
    (∑ T : TwoFaceAt B phase n m,
        Nat.card (TwoFaceLeftMark B phase T × TwoFaceRightMark B phase T)) =
        ∑ _T : TwoFaceAt B phase n m, n * m := by
      apply Finset.sum_congr rfl
      intro T _
      rw [Nat.card_prod, natCard_twoFaceLeftMark, natCard_twoFaceRightMark]
    _ = (n * m) * Nat.card (TwoFaceAt B phase n m) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.card_eq_fintype_card]
      exact Nat.mul_comm _ _

abbrev PointedOneFaceRootedData (K r : ℕ) [NeZero K]
    (phase : PhaseFamily K r) (n : ℕ) :=
  Sigma fun B : RootedBlockData K r => PointedOneFaceAt B (phase B) n

abbrev PointedTwoFaceRootedData (K r : ℕ) [NeZero K]
    (phase : PhaseFamily K r) (n m : ℕ) :=
  Sigma fun B : RootedBlockData K r => PointedTwoFaceAt B (phase B) n m

instance pointedOneFaceRootedDataFintype (phase : PhaseFamily K r) (n : ℕ) :
    Fintype (PointedOneFaceRootedData K r phase n) := inferInstance

instance pointedTwoFaceRootedDataFintype (phase : PhaseFamily K r) (n m : ℕ) :
    Fintype (PointedTwoFaceRootedData K r phase n m) := inferInstance

theorem natCard_pointedOneFaceRootedData (phase : PhaseFamily K r)
    (n : ℕ) (hr : 0 < r) :
    (Nat.card (PointedOneFaceRootedData K r phase n) : ℚ) =
      n * coeff n (Matrix.trace ((cycleDiagonalOperator K) ^ r)) := by
  rw [Nat.card_sigma]
  simp only [natCard_pointedOneFaceAt, Nat.cast_sum, Nat.cast_mul]
  rw [← Finset.mul_sum, sum_card_oneFaceAt phase n hr]

theorem natCard_pointedTwoFaceRootedData (phase : PhaseFamily K r)
    (n m : ℕ) (hr : 0 < r) :
    (Nat.card (PointedTwoFaceRootedData K r phase n m) : ℚ) =
      (n * m) * bivariateCoeff n m (Matrix.trace ((cycleBivariateOperator K) ^ r)) := by
  rw [Nat.card_sigma]
  simp only [natCard_pointedTwoFaceAt, Nat.cast_sum, Nat.cast_mul]
  rw [← Finset.mul_sum, sum_card_twoFaceAt phase n m hr]

end
end GinibreProducts.Ribbon.CycleRootedBlockMarks
