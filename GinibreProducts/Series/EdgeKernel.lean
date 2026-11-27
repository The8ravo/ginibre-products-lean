import GinibreProducts.Series.EdgeTransfer
import Mathlib.Order.Interval.Finset.Basic

/-!
# Closed formulas for the edge kernel

The states at the two ends of an edge point outward. For decreasing states,
the index `a : Fin K` stands for the colors `(a + 1, a)`. The divided
differences are interpreted coefficientwise in the two independent variables.
-/

namespace GinibreProducts

noncomputable section

variable {R : Type*} [CommRing R]

/-- The edge kernel for two decreasing endpoint states. -/
def decreasingEdgeKernel (K : ℕ) (a b : Fin K) : BivariateSeries R :=
  thetaLower (min a.val b.val + 1) (bivariateFussLeft K) (bivariateFussRight K) *
    bivariateDividedDifference
      (PowerSeries.X * fussCatalanSeriesOver R K ^ (max a.val b.val + 1))

theorem decreasingEdgeKernel_symm (K : ℕ) (a b : Fin K) :
    decreasingEdgeKernel (R := R) K a b = decreasingEdgeKernel K b a := by
  simp only [decreasingEdgeKernel, min_comm, max_comm]

/-- The coefficients of the common singular series are the Raney numbers with
second parameter one, restricted to positive degree in the second variable. -/
theorem bivariateCoeff_edgeKernel_singular (K p q : ℕ) :
    bivariateCoeff p q
        (bivariateV * bivariateDividedDifference (fussCatalanSeriesOver R K)) =
      if q = 0 then 0 else PowerSeries.coeff (p + q) (fussCatalanSeriesOver R K) := by
  cases q with
  | zero => simp [bivariateCoeff, bivariateV]
  | succ q =>
    simp [bivariateCoeff, bivariateV, bivariateDividedDifference, Nat.add_assoc]

/-- The common singular series is exactly the difference of the `1-,1-`
kernel and the Fuss--Catalan series in the first variable. -/
theorem decreasingEdgeKernel_one_sub [IsDomain R] (K : ℕ) (hK : 0 < K) :
    decreasingEdgeKernel (R := R) K ⟨0, hK⟩ ⟨0, hK⟩ - bivariateFussLeft K =
      bivariateV * bivariateDividedDifference (fussCatalanSeriesOver R K) := by
  simp only [decreasingEdgeKernel, min_self, max_self, Nat.zero_add, thetaLower_one, one_mul,
    pow_one, bivariateDividedDifference_X_mul, bivariateFussLeft, add_sub_cancel_left]

theorem decreasingEdgeKernel_split [IsDomain R] (K : ℕ) (a b : Fin K) :
    decreasingEdgeKernel (R := R) K a b =
      bivariateFussLeft K ^ (max a.val b.val + 1) *
          thetaLower (min a.val b.val + 1) (bivariateFussLeft K) (bivariateFussRight K) +
        thetaLower (a.val + 1) (bivariateFussLeft K) (bivariateFussRight K) *
          thetaLower (b.val + 1) (bivariateFussLeft K) (bivariateFussRight K) *
          (bivariateV * bivariateDividedDifference (fussCatalanSeriesOver R K)) := by
  rw [decreasingEdgeKernel, bivariateDividedDifference_X_mul, bivariateDividedDifference_pow]
  simp only [map_pow]
  change
    thetaLower (min a.val b.val + 1) (bivariateFussLeft K) (bivariateFussRight K) *
        (bivariateFussLeft K ^ (max a.val b.val + 1) +
          bivariateV * (thetaLower (max a.val b.val + 1)
            (bivariateFussLeft K) (bivariateFussRight K) *
            bivariateDividedDifference (fussCatalanSeriesOver R K))) = _
  rcases le_total a.val b.val with h | h
  · rw [min_eq_left h, max_eq_right h]
    ring
  · rw [min_eq_right h, max_eq_left h]
    ring

theorem decreasingEdgeKernel_nonnegative (K : ℕ) (a b : Fin K) :
    BivariateCoeffNonnegative (decreasingEdgeKernel (R := ℝ) K a b) := by
  unfold decreasingEdgeKernel
  have hf := SeriesCoeffNonnegative.fuss (R := ℝ) K
  exact (hf.uMap.theta hf.vMap _).mul ((SeriesCoeffNonnegative.X.mul (hf.pow _)).dividedDifference)


variable {A : Type*} [CommRing A]

private theorem chainTridiagonal_mul_of_endpoint_rows
    (K : ℕ) (f g q : A)
    (hq : q * (f * g) ^ (K + 1) = f * g - (f + g) + 1)
    (D U : Matrix (Fin K) (Fin K) A)
    (hD : ∀ i j,
      D i j = (if i.val = 0 then 0 else f * g * D ⟨i.val - 1, by omega⟩ j) +
        (f * g) ^ (i.val + 1) * U i j)
    (hU : ∀ i j,
      U i j = (if i = j then 1 else 0) +
        (if h : i.val + 1 < K then f * g * U ⟨i.val + 1, h⟩ j else 0) +
        q * (f * g) ^ (K - i.val) * D i j) :
    chainTridiagonal K f g * D = Matrix.diagonal fun i : Fin K => (f * g) ^ (i.val + 1) := by
  classical
  ext i j
  rw [chainTridiagonal_mul_apply]
  let w := f * g
  have hi := i.isLt
  have hmul : w ^ (i.val + 1) * (q * w ^ (K - i.val)) =
      w - (f + g) + 1 := by
    calc
      _ = q * (w ^ (i.val + 1) * w ^ (K - i.val)) := by ring
      _ = q * w ^ (K + 1) := by rw [← pow_add, show i.val + 1 + (K - i.val) = K + 1 by omega]
      _ = _ := hq
  have hh := congrArg (w ^ (i.val + 1) * ·) (hU i j)
  rw [mul_add, mul_add, ← mul_assoc _ (q * _) _, hmul] at hh
  have hd := hD i j
  change D i j = (if i.val = 0 then 0 else w * D ⟨i.val - 1, by omega⟩ j) +
    w ^ (i.val + 1) * U i j at hd
  by_cases ht : i.val + 1 < K
  · let n : Fin K := ⟨i.val + 1, ht⟩
    have hn0 : n.val ≠ 0 := by dsimp [n]; omega
    have hp : (⟨n.val - 1, by omega⟩ : Fin K) = i := by
      apply Fin.ext
      dsimp [n]
    have hdnext := hD n j
    rw [if_neg hn0, hp] at hdnext
    change D n j = w * D i j + w ^ (i.val + 1 + 1) * U n j at hdnext
    simp only [dif_pos ht] at hh
    change w ^ (i.val + 1) * U i j =
      w ^ (i.val + 1) * (if i = j then 1 else 0) +
        w ^ (i.val + 1) * (w * U n j) + (w - (f + g) + 1) * D i j at hh
    rw [← mul_assoc (w ^ (i.val + 1)) w, ← pow_succ] at hh
    rw [dif_pos ht, chainDiagonal, if_neg (show i.val + 1 ≠ K by omega)]
    by_cases hij : i = j
    · subst j
      simp only [if_true, mul_one, Matrix.diagonal_apply_eq] at hh ⊢
      linear_combination hd + hh - hdnext
    · simp only [if_neg hij, mul_zero, Matrix.diagonal_apply_ne _ hij] at hh ⊢
      linear_combination hd + hh - hdnext
  · simp only [dif_neg ht, mul_zero, add_zero] at hh
    rw [dif_neg ht, chainDiagonal, if_pos (show i.val + 1 = K by omega), sub_zero]
    by_cases hij : i = j
    · subst j
      simp only [if_true, mul_one, Matrix.diagonal_apply_eq] at hh ⊢
      linear_combination hd + hh
    · simp only [if_neg hij, mul_zero, Matrix.diagonal_apply_ne _ hij] at hh ⊢
      linear_combination hd + hh

-- The common recurrence for the two factors leaves a diagonal term given by
-- their discrete Wronskian.
private theorem decreasingKernel_row (f g c : A) (a b : ℕ) :
    let D (n : ℕ) := thetaLower n f g
    let B (n : ℕ) := f ^ n + D n * c
    let C (i j : ℕ) := D (min i j) * B (max i j)
    (f + g) * C (a + 1) (b + 1) - f * g * C a (b + 1) - C (a + 2) (b + 1) =
      if a = b then (f * g) ^ (a + 1) else 0 := by
  let D (n : ℕ) := thetaLower n f g
  let B (n : ℕ) := f ^ n + D n * c
  let C (i j : ℕ) := D (min i j) * B (max i j)
  change (f + g) * C (a + 1) (b + 1) - f * g * C a (b + 1) - C (a + 2) (b + 1) = _
  have hD : D (a + 2) = (f + g) * D (a + 1) - f * g * D a :=
    thetaLower_recurrence f g a
  rcases lt_trichotomy a b with hab | rfl | hba
  · simp only [C, min_eq_left (show a ≤ b + 1 by omega),
      max_eq_right (show a ≤ b + 1 by omega), min_eq_left (show a + 1 ≤ b + 1 by omega),
      max_eq_right (show a + 1 ≤ b + 1 by omega), min_eq_left (show a + 2 ≤ b + 1 by omega),
      max_eq_right (show a + 2 ≤ b + 1 by omega), if_neg hab.ne]
    linear_combination -B (b + 1) * hD
  · have hW : D (a + 2) * B (a + 1) - D (a + 1) * B (a + 2) =
        (f * g) ^ (a + 1) := by
      dsimp only [B]
      rw [show D (a + 2) = g ^ (a + 1) + f * D (a + 1) from thetaLower_succ_left f g (a + 1),
        show f ^ (a + 2) = f ^ (a + 1) * f from pow_succ f (a + 1), mul_pow]
      ring
    simp only [C, min_self, max_self, min_eq_left (show a ≤ a + 1 by omega),
      max_eq_right (show a ≤ a + 1 by omega), min_eq_right (show a + 1 ≤ a + 2 by omega),
      max_eq_left (show a + 1 ≤ a + 2 by omega), if_true]
    linear_combination hW - B (a + 1) * hD
  · have hB : B (a + 2) = (f + g) * B (a + 1) - f * g * B a := by
      dsimp only [B]
      rw [hD]
      simp only [show a + 2 = (a + 1) + 1 from rfl, pow_succ']
      ring
    simp only [C, min_eq_right (show b + 1 ≤ a by omega),
      max_eq_left (show b + 1 ≤ a by omega), min_eq_right (show b + 1 ≤ a + 1 by omega),
      max_eq_left (show b + 1 ≤ a + 1 by omega), min_eq_right (show b + 1 ≤ a + 2 by omega),
      max_eq_left (show b + 1 ≤ a + 2 by omega), if_neg hba.ne.symm]
    linear_combination -D (b + 1) * hB

private theorem decreasingEdgeKernel_rows [IsDomain R] (K : ℕ) :
    let f := bivariateFussLeft (R := R) K
    let g := bivariateFussRight (R := R) K
    let E : Matrix (Fin K) (Fin K) (BivariateSeries R) := decreasingEdgeKernel K
    chainTridiagonal K f g * E =
      Matrix.diagonal (fun i : Fin K => (f * g) ^ (i.val + 1)) := by
  classical
  let f := bivariateFussLeft (R := R) K
  let g := bivariateFussRight (R := R) K
  let u := bivariateU (R := R)
  let v := bivariateV (R := R)
  let w := f * g
  let c := v * bivariateDividedDifference (fussCatalanSeriesOver R K)
  let D (n : ℕ) := thetaLower n f g
  let B (n : ℕ) := f ^ n + D n * c
  let C (i j : ℕ) := D (min i j) * B (max i j)
  have hB (n : ℕ) :
      bivariateDividedDifference (PowerSeries.X * fussCatalanSeriesOver R K ^ n) = B n := by
    simp only [bivariateDividedDifference_X_mul, bivariateDividedDifference_pow, map_pow]
    change f ^ n + v * (D n * bivariateDividedDifference (fussCatalanSeriesOver R K)) = _
    dsimp only [B, c]
    ac_rfl
  have hdiff (n : ℕ) : (u - v) * B n = u * f ^ n - v * g ^ n := by
    rw [← hB, bivariateDividedDifference_identity, map_mul, map_mul, map_pow, map_pow,
      bivariateUMap_X, bivariateVMap_X]
    rfl
  have hlast : B (K + 1) = w * B K := by
    apply mul_left_cancel₀ (bivariateU_sub_V_ne_zero (R := R))
    change (u - v) * B (K + 1) = (u - v) * (w * B K)
    rw [mul_left_comm (u - v), hdiff, hdiff]
    have hf := bivariateFussLeft_tree (R := R) K
    have hg := bivariateFussRight_tree (R := R) K
    change u * f ^ (K + 1) = f - 1 at hf
    change v * g ^ (K + 1) = g - 1 at hg
    dsimp only [w]
    simp only [pow_succ] at hf hg ⊢
    linear_combination (1 - g) * hf + (f - 1) * hg
  have hC (i j : Fin K) : decreasingEdgeKernel K i j = C (i.val + 1) (j.val + 1) := by
    simp only [decreasingEdgeKernel, C, D, hB,
      show min (i.val + 1) (j.val + 1) = min i.val j.val + 1 by omega,
      show max (i.val + 1) (j.val + 1) = max i.val j.val + 1 by omega]
    rfl
  apply Matrix.ext
  intro i j
  have hi := i.isLt
  have hj := j.isLt
  rw [chainTridiagonal_mul_apply, hC, Matrix.diagonal_apply]
  simp only [Fin.ext_iff]
  have hprev : (if i.val = 0 then 0 else w * decreasingEdgeKernel K ⟨i.val - 1, by omega⟩ j) =
      w * C i.val (j.val + 1) := by
    by_cases h : i.val = 0
    · simp [h, C, D]
    · rw [if_neg h, hC]
      change w * C (i.val - 1 + 1) (j.val + 1) = _
      rw [show i.val - 1 + 1 = i.val by omega]
  rw [hprev]
  have hrow := decreasingKernel_row f g c i.val j.val
  change (f + g) * C (i.val + 1) (j.val + 1) - w * C i.val (j.val + 1) -
    C (i.val + 2) (j.val + 1) = if i.val = j.val then w ^ (i.val + 1) else 0 at hrow
  by_cases h : i.val + 1 < K
  · rw [dif_pos h, hC, chainDiagonal, if_neg (by omega)]
    exact hrow
  · have he : i.val + 1 = K := by omega
    have hs : C (i.val + 2) (j.val + 1) = w * C (i.val + 1) (j.val + 1) := by
      rw [show i.val + 2 = K + 1 by omega, he]
      simp only [C, min_eq_right (show j.val + 1 ≤ K + 1 by omega),
        max_eq_left (show j.val + 1 ≤ K + 1 by omega), min_eq_right (show j.val + 1 ≤ K by omega),
        max_eq_left (show j.val + 1 ≤ K by omega), hlast, mul_left_comm]
    rw [hs] at hrow
    rw [dif_neg h, chainDiagonal, if_pos he]
    linear_combination hrow

/-- The transfer inverse for two decreasing outward states is the divided
difference kernel of the manuscript. -/
theorem edgeKernel_decreasing_eq [IsDomain R] (K : ℕ) (i j : Fin K) :
    edgeKernel (R := R) K (i, false) (j, false) = decreasingEdgeKernel K i j := by
  let f := bivariateFussLeft (R := R) K
  let g := bivariateFussRight (R := R) K
  let H := chainTridiagonal K f g
  let D : Matrix (Fin K) (Fin K) (BivariateSeries R) :=
    fun a b => edgeKernel (R := R) K (a, false) (b, false)
  have hrows : H * D = Matrix.diagonal (fun a : Fin K => (f * g) ^ (a.val + 1)) :=
    chainTridiagonal_mul_of_endpoint_rows K f g (bivariateU * bivariateV)
      (chainBlock_scalar_of_tree_equations K f g _ _
        (bivariateFussLeft_tree K) (bivariateFussRight_tree K)) D
      (fun a b => edgeKernel (R := R) K (a, true) (b, false))
      (fun a b => edgeKernel_decreasing_step K a b)
      (fun a b => edgeKernel_increasing_step K a b)
  have hdet : IsUnit H.det := by
    change IsUnit (chainTridiagonal K f g).det
    rw [chainTridiagonal_det]
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [chainContinuant_map_eq_one_of_left f g K PowerSeries.constantCoeff
      (constantCoeff_bivariateFussLeft K)]
    exact isUnit_one
  let E : Matrix (Fin K) (Fin K) (BivariateSeries R) := decreasingEdgeKernel K
  have hE : H * E = Matrix.diagonal (fun a : Fin K => (f * g) ^ (a.val + 1)) :=
    decreasingEdgeKernel_rows (R := R) K
  have hDE : D = E := by
    calc
      D = H⁻¹ * (H * D) := (Matrix.nonsing_inv_mul_cancel_left H D hdet).symm
      _ = H⁻¹ * (H * E) := congrArg (H⁻¹ * ·) (hrows.trans hE.symm)
      _ = E := Matrix.nonsing_inv_mul_cancel_left H E hdet
  exact congrFun (congrFun hDE i) j

/-- Each pair of side degrees at the two `1-` endpoints has one Fuss--Catalan
coefficient, at the sum of the degrees. -/
theorem bivariateCoeff_edgeKernel_base [IsDomain R] (K : ℕ) (hK : 0 < K) (p q : ℕ) :
    bivariateCoeff p q (edgeKernel (R := R) K (⟨0, hK⟩, false) (⟨0, hK⟩, false)) =
      PowerSeries.coeff (p + q) (fussCatalanSeriesOver R K) := by
  rw [edgeKernel_decreasing_eq]
  simp only [decreasingEdgeKernel, min_self, max_self, Nat.zero_add, thetaLower_one, one_mul,
    pow_one, bivariateCoeff_dividedDifference, PowerSeries.coeff_succ_X_mul]


private theorem edgeKernel_increasing_expand (K : ℕ) (i : Fin K) (t : EdgeState K) :
    let w := bivariateFussLeft (R := R) K * bivariateFussRight K
    edgeKernel K (i, true) t =
      (∑ k ∈ Finset.Ici i, if (k, true) = reverseEdgeState t then w ^ (k.val - i.val) else 0) +
        (bivariateU * bivariateV) * w ^ (K - i.val) *
          (∑ k ∈ Finset.Ici i, edgeKernel K (k, false) t) := by
  classical
  dsimp only
  let w := bivariateFussLeft (R := R) K * bivariateFussRight K
  let q := bivariateU (R := R) * bivariateV
  let δ (k : Fin K) : BivariateSeries R := if (k, true) = reverseEdgeState t then 1 else 0
  let A (k : Fin K) : BivariateSeries R := edgeKernel K (k, true) t
  let D (k : Fin K) : BivariateSeries R := edgeKernel K (k, false) t
  change A i =
    (∑ k ∈ Finset.Ici i, if (k, true) = reverseEdgeState t then w ^ (k.val - i.val) else 0) +
      q * w ^ (K - i.val) * (∑ k ∈ Finset.Ici i, D k)
  have hstep := edgeKernel_increasing_step_general (R := R) K i t
  change A i = δ i +
    (if h : i.val + 1 < K then w * A ⟨i.val + 1, h⟩ else 0) +
      q * w ^ (K - i.val) * D i at hstep
  by_cases hi : i.val + 1 < K
  · let n : Fin K := ⟨i.val + 1, hi⟩
    have hI : Finset.Ici i = insert i (Finset.Ici n) := by
      rw [← Finset.Ioi_insert i]
      congr 1
      ext k
      simp only [Finset.mem_Ioi, Finset.mem_Ici, Fin.lt_def, Fin.le_def, n]
      omega
    have hn : i ∉ Finset.Ici n := by
      simp only [Finset.mem_Ici, Fin.le_def, n]
      omega
    have hrec := edgeKernel_increasing_expand K n t
    change A n =
      (∑ k ∈ Finset.Ici n, if (k, true) = reverseEdgeState t then w ^ (k.val - n.val) else 0) +
        q * w ^ (K - n.val) * (∑ k ∈ Finset.Ici n, D k) at hrec
    have htail : w *
        (∑ k ∈ Finset.Ici n, if (k, true) = reverseEdgeState t then w ^ (k.val - n.val) else 0) =
          ∑ k ∈ Finset.Ici n, if (k, true) = reverseEdgeState t then w ^ (k.val - i.val) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hnk : n ≤ k := Finset.mem_Ici.mp hk
      change n.val ≤ k.val at hnk
      split_ifs
      · rw [← pow_succ', show k.val - n.val + 1 = k.val - i.val by dsimp [n] at *; omega]
      · rw [mul_zero]
    have hp : w * w ^ (K - n.val) = w ^ (K - i.val) := by
      rw [← pow_succ', show K - n.val + 1 = K - i.val by dsimp [n]; omega]
    rw [hI, Finset.sum_insert hn, Finset.sum_insert hn, Nat.sub_self, pow_zero]
    rw [hstep, dif_pos hi]
    change δ i + w * A n + _ = δ i + _ + _
    rw [hrec, mul_add, htail]
    simp only [mul_add]
    linear_combination (q * (∑ k ∈ Finset.Ici n, D k)) * hp
  · have hI : Finset.Ici i = {i} := by
      ext k
      simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
      have hk := k.isLt
      have hi' := i.isLt
      omega
    rw [hI, Finset.sum_singleton, Finset.sum_singleton, Nat.sub_self, pow_zero, hstep, dif_neg hi,
      add_zero]
termination_by K - i.val
decreasing_by omega

/-- An increasing and a decreasing endpoint have one possible monotone
path, followed by the sum over all possible first upper turns. -/
theorem edgeKernel_increasing_decreasing (K : ℕ) (i j : Fin K) :
    let w := bivariateFussLeft (R := R) K * bivariateFussRight K
    edgeKernel K (i, true) (j, false) = (if i ≤ j then w ^ (j.val - i.val) else 0) +
      (bivariateU * bivariateV) * w ^ (K - i.val) *
        (∑ k ∈ Finset.Ici i, edgeKernel K (k, false) (j, false)) := by
  classical
  simpa [reverseEdgeState, Finset.mem_Ici] using edgeKernel_increasing_expand (R := R) K i (j, false)

/-- Two increasing endpoints require an upper turn. -/
theorem edgeKernel_increasing_increasing (K : ℕ) (i j : Fin K) :
    let w := bivariateFussLeft (R := R) K * bivariateFussRight K
    edgeKernel K (i, true) (j, true) =
      (bivariateU * bivariateV) * w ^ (K - i.val) *
        (∑ k ∈ Finset.Ici i, edgeKernel K (j, true) (k, false)) := by
  classical
  have h := edgeKernel_increasing_expand (R := R) K i (j, true)
  simp only [reverseEdgeState, Bool.not_true, Prod.mk.injEq, Bool.true_eq_false, and_false, if_false,
    Finset.sum_const_zero, zero_add] at h
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  exact edgeKernel_symm K (k, false) (j, true)

end

end GinibreProducts

