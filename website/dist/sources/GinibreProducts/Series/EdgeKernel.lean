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

/-- The block matrix has one additional upper-turn weight after color reversal. -/
theorem bivariateFussChain_eq_decreasingEdgeKernel [IsDomain R] (K : ℕ) (a b : Fin K) :
    bivariateFussChain (R := R) K a b =
      (bivariateU * bivariateV) * decreasingEdgeKernel K a b := by
  rw [bivariateFussChain_entry, decreasingEdgeKernel, mul_assoc]

/-- Coefficient shift relating the decreasing edge kernel to the block matrix. -/
theorem bivariateCoeff_decreasingEdgeKernel [IsDomain R] (K : ℕ) (a b : Fin K)
    (p q : ℕ) :
    bivariateCoeff p q (decreasingEdgeKernel (R := R) K a b) =
      bivariateCoeff (p + 1) (q + 1) (bivariateFussChain K a b) := by
  rw [bivariateFussChain_eq_decreasingEdgeKernel, mul_assoc]
  simp [bivariateCoeff, bivariateU, bivariateV, PowerSeries.coeff_C_mul]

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

/-- The tridiagonal system identifies the decreasing block without any
division by the two formal variables. -/
private theorem bivariateFussChain_eq_of_edgeKernel_rows {R : Type*} [CommRing R]
    (K : ℕ) (D : Matrix (Fin K) (Fin K) (BivariateSeries R))
    (hD : let f := bivariateFussLeft (R := R) K
      let g := bivariateFussRight (R := R) K
      chainTridiagonal K f g * D = Matrix.diagonal fun i : Fin K => (f * g) ^ (i.val + 1)) :
    bivariateFussChain (R := R) K = (bivariateU (R := R) * bivariateV) • D := by
  classical
  let f := bivariateFussLeft (R := R) K
  let g := bivariateFussRight (R := R) K
  let q := bivariateU (R := R) * bivariateV
  let H := chainTridiagonal K f g
  let I := chainFormalContinuantInverse K f g • chainGreenNumerator K f g
  have hconst : PowerSeries.constantCoeff (chainContinuant K f g) = 1 :=
    chainContinuant_map_eq_one_of_left f g K PowerSeries.constantCoeff
      (constantCoeff_bivariateFussLeft K)
  have hinv : I * H = 1 :=
    mul_eq_one_comm.mp (chainTridiagonal_mul_greenInverse K f g _
      (PowerSeries.invOfUnit_mul _ _ hconst))
  change H * D = Matrix.diagonal (fun i : Fin K => (f * g) ^ (i.val + 1)) at hD
  have hscale : H * (q • D) = chainScaleMatrix K q (f * g) := by
    rw [Matrix.mul_smul, hD, chainScaleMatrix]
    apply Matrix.ext
    intro i j
    by_cases hij : i = j <;> simp [hij]
  calc
    bivariateFussChain (R := R) K = I * chainScaleMatrix K q (f * g) :=
      chainFormalMatrix_greenFormula K f g _ _ constantCoeff_bivariateU
        (bivariateFussLeft_tree K) (bivariateFussRight_tree K)
    _ = q • D := by rw [← hscale, ← mul_assoc, hinv, one_mul]


/-- The transfer inverse for two decreasing outward states is the divided
difference kernel of the manuscript. -/
theorem edgeKernel_decreasing_eq [IsDomain R] (K : ℕ) (i j : Fin K) :
    edgeKernel (R := R) K (i, false) (j, false) = decreasingEdgeKernel K i j := by
  let f := bivariateFussLeft (R := R) K
  let g := bivariateFussRight (R := R) K
  let q := bivariateU (R := R) * bivariateV
  let D : Matrix (Fin K) (Fin K) (BivariateSeries R) :=
    fun a b => edgeKernel (R := R) K (a, false) (b, false)
  let U : Matrix (Fin K) (Fin K) (BivariateSeries R) :=
    fun a b => edgeKernel (R := R) K (a, true) (b, false)
  have hrows := chainTridiagonal_mul_of_endpoint_rows K f g q
    (chainBlock_scalar_of_tree_equations K f g _ _
      (bivariateFussLeft_tree K) (bivariateFussRight_tree K)) D U
    (fun a b => edgeKernel_decreasing_step K a b)
    (fun a b => edgeKernel_increasing_step K a b)
  have hm := congrArg (fun M : Matrix (Fin K) (Fin K) (BivariateSeries R) => M i j)
    (bivariateFussChain_eq_of_edgeKernel_rows K D hrows)
  change bivariateFussChain (R := R) K i j = q * D i j at hm
  rw [bivariateFussChain_eq_decreasingEdgeKernel] at hm
  have hv : bivariateV (R := R) ≠ 0 := by
    intro h
    have hc := congrArg PowerSeries.constantCoeff h
    simp [bivariateV] at hc
  exact mul_left_cancel₀ (mul_ne_zero PowerSeries.X_ne_zero hv) hm.symm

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

