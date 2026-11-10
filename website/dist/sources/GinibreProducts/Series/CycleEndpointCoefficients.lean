import GinibreProducts.Series.BivariateEuler
import GinibreProducts.Series.CycleDiagonalSpecialization
import GinibreProducts.Series.CycleMixedCoefficient
import GinibreProducts.Series.CycleOneFaceBridge
import GinibreProducts.Series.EdgeTransferDeterminant
import GinibreProducts.Series.ResolventLog
import Mathlib.Algebra.BigOperators.Intervals

namespace GinibreProducts

open PowerSeries
open scoped Matrix
noncomputable section

private theorem bivariateCoeff_eulerU {R : Type*} [CommRing R]
    (F : BivariateSeries R) (i j : ℕ) :
    bivariateCoeff i j (X * derivative (PowerSeries R) F) =
      (i : R) * bivariateCoeff i j F := by
  cases i with
  | zero => simp [bivariateCoeff]
  | succ i =>
    simp only [bivariateCoeff, coeff_succ_X_mul, coeff_derivative]
    rw [mul_comm (coeff (i + 1) F), ← Nat.cast_succ, ← nsmul_eq_mul, map_nsmul,
      nsmul_eq_mul]

private theorem bivariateCoeff_edgeTransfer_log_real (K i j : ℕ) :
    bivariateCoeff i j (-PowerSeries.logOf (1 - edgeTransfer (R := ℝ) K).det) =
      ((bivariateCoeff i j (-PowerSeries.logOf (cycleBivariateDeterminant K)) : ℚ) : ℝ) := by
  let m : PowerSeries ℚ →+* PowerSeries ℝ := PowerSeries.map (algebraMap ℚ ℝ)
  have hm : (PowerSeries.map m) (cycleBivariateDeterminant K) =
      (1 - edgeTransfer (R := ℝ) K).det := by
    rw [edgeTransfer_det, cycleBivariateDeterminant, chainContinuant_map]
    congr 1
    · ext i j
      simp [bivariateFussLeft, bivariateUMap, m]
    · change PowerSeries.map m (PowerSeries.C (fussCatalanSeriesOver ℚ K)) =
        PowerSeries.C (fussCatalanSeriesOver ℝ K)
      rw [PowerSeries.map_C]
      congr 1
  have hc : PowerSeries.constantCoeff (cycleBivariateDeterminant K) = 1 := by
    rw [cycleBivariateDeterminant, ← edgeTransfer_det, edgeTransfer_det_outerConstant]
  have hlog := Series.map_logOf_general m (cycleBivariateDeterminant K) hc
  rw [hm] at hlog
  rw [← hlog, ← map_neg]
  simp [bivariateCoeff, m, coeff_map]

/-- The two possible positions of the second face mark give the two traces.
The relative face orientation contributes the overall factor two. -/
theorem twoFaceCycleCoefficient_eq_endpoint_traces (K n m : ℕ)
    (hn : 0 < n) (hm : 0 < m) :
    let T := edgeTransfer (R := ℝ) K
    let R := (1 - T)⁻¹
    let D := (X : BivariateSeries ℝ) • matrixCoeffDerivative T
    (twoFaceCycleCoefficient K n m : ℝ) =
      2 * bivariateCoeff n m
        ((R * matrixEulerV D).trace + (R * matrixEulerV T * R * D).trace) := by
  let T := edgeTransfer (R := ℝ) K
  let R := (1 - T)⁻¹
  let D := (X : BivariateSeries ℝ) • matrixCoeffDerivative T
  change (twoFaceCycleCoefficient K n m : ℝ) = 2 * bivariateCoeff n m
    ((R * matrixEulerV D).trace + (R * matrixEulerV T * R * D).trace)
  have hmark := congrArg bivariateEulerV (euler_neg_log_det_one_sub T
    (edgeTransfer_det_outerConstant K))
  change bivariateEulerV (X * derivative _ (-logOf (1 - T).det)) =
    bivariateEulerV (R * D).trace at hmark
  rw [matrixEulerV_trace, matrixEulerV_mul, Matrix.trace_add, add_comm,
    show matrixEulerV R = R * matrixEulerV T * R from
      matrixEulerV_inv_one_sub T (edgeTransfer_det_isUnit K)] at hmark
  rw [← hmark, bivariateEulerV_coeff, bivariateCoeff_eulerU, bivariateCoeff_edgeTransfer_log_real,
    twoFaceCycleCoefficient_eq_determinant_log K n m hn hm]
  push_cast
  ring

private theorem map_cycleTreeSeries (R : Type*) [CommRing R] [Algebra ℚ R] (K : ℕ) :
    PowerSeries.map (algebraMap ℚ R) (cycleTreeSeries K) = fussCatalanSeriesOver R K := by
  ext n
  simp [cycleTreeSeries]

private theorem diagonal_trace_euler (R : Type*) [CommRing R] [Algebra ℚ R] (K : ℕ) :
    let T := edgeTransfer (R := R) K
    let F := fussCatalanSeriesOver R K
    (2 : PowerSeries R) *
        bivariateDiagonal (Matrix.trace ((1 - T)⁻¹ * ((bivariateU (R := R)) • matrixCoeffDerivative T))) =
      X * derivative R (-PowerSeries.logOf (chainContinuant K F F)) := by
  intro T F
  let d : BivariateSeries R →+* PowerSeries R := bivariateDiagonal
  let A := d.mapMatrix T
  have hmap : d.mapMatrix (1 - T) = 1 - A := by
    rw [map_sub, map_one]
  have hdet : (1 - A).det = chainContinuant K F F := by
    rw [← hmap, ← d.map_det, edgeTransfer_det, chainContinuant_map]
    simp [d, bivariateFussLeft, bivariateFussRight, F]
  have hconst : PowerSeries.constantCoeff (1 - A).det = 1 := by
    rw [hdet]
    exact chainContinuant_map_eq_one_of_left F F K PowerSeries.constantCoeff
      (constantCoeff_fussCatalanSeriesOver K)
  have hInv : d.mapMatrix (1 - T)⁻¹ = (1 - A)⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [← hmap, ← map_mul, Matrix.mul_nonsing_inv _ (edgeTransfer_det_isUnit K), map_one]
  have hD : (2 : PowerSeries R) • d.mapMatrix ((bivariateU (R := R)) • matrixCoeffDerivative T) =
      (X : PowerSeries R) • matrixCoeffDerivative A := by
    apply Matrix.ext
    intro s t
    exact diagonal_euler_edgeTransfer (R := R) K s t
  have hTrace (B : Matrix (EdgeState K) (EdgeState K) (BivariateSeries R)) :
      d (Matrix.trace B) = Matrix.trace (d.mapMatrix B) := by
    simp [Matrix.trace, Matrix.diag_apply, RingHom.mapMatrix_apply]
  change (2 : PowerSeries R) *
      d (Matrix.trace ((1 - T)⁻¹ * ((bivariateU (R := R)) • matrixCoeffDerivative T))) = _
  rw [hTrace, map_mul, hInv, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.mul_smul, hD,
    ← euler_neg_log_det_one_sub A hconst, hdet]

/-- Diagonal coefficient of the one-face endpoint trace, in the same
normalization as the binomial formula. -/
theorem oneFaceCycleCoefficient_eq_endpoint_trace (K n : ℕ) (hn : 0 < n) :
    let T := edgeTransfer (R := ℝ) K
    coeff n (bivariateDiagonal (Matrix.trace ((1 - T)⁻¹ * ((bivariateU (R := ℝ)) • matrixCoeffDerivative T)))) =
      (oneFaceCycleCoefficient K n : ℝ) := by
  intro T
  let F := cycleTreeSeries K
  let f := fussCatalanSeriesOver ℝ K
  have hF0 : constantCoeff (chainContinuant K F F) = 1 :=
    chainContinuant_map_eq_one_of_left F F K constantCoeff
      (constantCoeff_fussCatalanSeriesOver K)
  have hcoeff : coeff n (-PowerSeries.logOf (chainContinuant K f f)) =
      algebraMap ℚ ℝ (coeff n (-PowerSeries.logOf (chainContinuant K F F))) := by
    have hm : PowerSeries.map (algebraMap ℚ ℝ) (chainContinuant K F F) =
        chainContinuant K f f := by
      rw [chainContinuant_map]
      simp [F, f, map_cycleTreeSeries]
    rw [← hm, ← Series.map_logOf_general _ _ hF0, ← map_neg, coeff_map]
  have hq : (n : ℚ) / 2 * coeff n (-PowerSeries.logOf (chainContinuant K F F)) =
      oneFaceCycleCoefficient K n := by
    rw [chainContinuant_self, ← cycleDiagonal_chainDet K]
    exact oneFaceCycleCoefficient_eq_diagonalLog K n hn
  have hqR : (n : ℝ) / 2 * coeff n (-PowerSeries.logOf (chainContinuant K f f)) =
      (oneFaceCycleCoefficient K n : ℝ) := by
    rw [hcoeff]
    change (n : ℝ) / 2 * algebraMap ℚ ℝ _ = algebraMap ℚ ℝ _
    simpa only [map_mul, map_div₀, map_natCast, map_ofNat] using
      congrArg (algebraMap ℚ ℝ) hq
  have h := congrArg (coeff n) (diagonal_trace_euler ℝ K)
  change coeff n (2 * bivariateDiagonal
      (Matrix.trace ((1 - T)⁻¹ * ((bivariateU (R := ℝ)) • matrixCoeffDerivative T)))) =
    coeff n (X * derivative ℝ (-PowerSeries.logOf (chainContinuant K f f))) at h
  simp only [two_mul, map_add, coeff_euler_derivative] at h
  linear_combination h / 2 + hqR

section TraceLog

open scoped PowerSeries
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Matrix Leibniz rule for the entrywise formal derivative. -/
private theorem matrixCoeffDerivative_mul
    (A B : Matrix ι ι (PowerSeries R)) :
    matrixCoeffDerivative (A * B) =
      matrixCoeffDerivative A * B + A * matrixCoeffDerivative B := by
  apply Matrix.ext
  intro i j
  simp only [matrixCoeffDerivative_apply, Matrix.mul_apply, Matrix.add_apply,
    map_sum, Derivation.leibniz, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

private theorem trace_derivative_pow_mul
    (A : Matrix ι ι (PowerSeries R)) (n m : ℕ) :
    Matrix.trace (matrixCoeffDerivative (A ^ (n + 1)) * A ^ m) =
      ((n + 1 : ℕ) : PowerSeries R) *
        Matrix.trace (matrixCoeffDerivative A * A ^ (n + m)) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
      have hlast :
          Matrix.trace (A ^ (n + 1) * matrixCoeffDerivative A * A ^ m) =
            Matrix.trace (matrixCoeffDerivative A * A ^ (n + 1 + m)) := by
        rw [Matrix.trace_mul_cycle, ← pow_add, Nat.add_comm m, Matrix.trace_mul_comm]
      rw [pow_succ A (n + 1), matrixCoeffDerivative_mul, add_mul, Matrix.trace_add,
        Matrix.mul_assoc, ← pow_succ' A m, ih, hlast]
      rw [show n + (m + 1) = n + 1 + m by omega]
      push_cast
      ring

/-- The derivative of a matrix power under the trace, by cyclicity. -/
private theorem derivative_matrix_trace_pow
    (A : Matrix ι ι (PowerSeries R)) (n : ℕ) (hn : 0 < n) :
    d⁄dX R (Matrix.trace (A ^ n)) =
      (n : PowerSeries R) *
        Matrix.trace (matrixCoeffDerivative A * A ^ (n - 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have htrace : d⁄dX R (Matrix.trace (A ^ (n + 1))) =
      Matrix.trace (matrixCoeffDerivative (A ^ (n + 1))) := by
    simp only [Matrix.trace, Matrix.diag_apply, map_sum, matrixCoeffDerivative_apply]
  rw [htrace]
  simpa only [pow_zero, Matrix.mul_one, Nat.add_zero, Nat.succ_sub_one,
    Nat.add_sub_cancel] using trace_derivative_pow_mul A n 0

/-- If `A^m` vanishes through degree `n`, the first `m` powers suffice
to calculate the degree-`n` trace of the geometric inverse. -/
private theorem coeff_trace_mul_inv_one_sub
    (A C : Matrix ι ι (PowerSeries R)) (hunit : IsUnit (Matrix.det (1 - A)))
    (n m : ℕ) (hvanish : ∀ q ≤ n, ∀ i j, coeff q ((A ^ m) i j) = 0) :
    coeff n (Matrix.trace (C * (1 - A)⁻¹)) =
      ∑ k ∈ Finset.range m, coeff n (Matrix.trace (C * A ^ k)) := by
  let G := (1 - A)⁻¹
  have hG : G * (1 - A) = 1 := Matrix.nonsing_inv_mul _ hunit
  have hfinite : G * (1 - A ^ m) = ∑ k ∈ Finset.range m, A ^ k := by
    rw [← mul_neg_geom_sum, ← mul_assoc, hG, one_mul]
  have hzero : coeff n (Matrix.trace (C * G * A ^ m)) = 0 := by
    rw [Matrix.trace, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq => ?_
    have hp := Finset.mem_antidiagonal.mp hpq
    rw [hvanish pq.2 (by omega) j i, mul_zero]
  rw [← map_sum, ← Matrix.trace_sum, ← Finset.mul_sum, ← hfinite, mul_sub, mul_one, mul_sub,
    ← mul_assoc, Matrix.trace_sub, map_sub, hzero, sub_zero]

variable [Algebra ℚ R]

private theorem ratInv_mul_natCast (r : ℕ) (hr : 0 < r) :
    algebraMap ℚ R (1 / (r : ℚ)) * (r : R) = 1 := by
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, div_mul_cancel₀ _ (by positivity), map_one]

private theorem coeff_succ_neg_logOf_det_one_sub
    (A : Matrix ι ι (PowerSeries R)) (hdet : constantCoeff (Matrix.det (1 - A)) = 1)
    (n m : ℕ) (hvanish : ∀ q ≤ n, ∀ i j, coeff q ((A ^ m) i j) = 0) :
    coeff (n + 1) (-PowerSeries.logOf (Matrix.det (1 - A))) =
      ∑ r ∈ Finset.Icc 1 m,
        algebraMap ℚ R (1 / (r : ℚ)) * coeff (n + 1) (Matrix.trace (A ^ r)) := by
  have hunit : IsUnit (Matrix.det (1 - A)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (hdet ▸ isUnit_one)
  have hgeom := coeff_trace_mul_inv_one_sub A (matrixCoeffDerivative A) hunit n m hvanish
  rw [Matrix.trace_mul_comm, ← derivative_neg_log_det_one_sub A hdet,
    coeff_derivative,
    ← Nat.cast_succ] at hgeom
  have hn := IsUnit.of_mul_eq_one_right _
    (ratInv_mul_natCast (R := R) (n + 1) (Nat.succ_pos n))
  apply hn.mul_left_inj.mp
  rw [hgeom, Finset.sum_mul, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.add_comm 1 k]
  have hd := congrArg (coeff n) (derivative_matrix_trace_pow A (k + 1) (Nat.succ_pos k))
  rw [coeff_derivative, ← Nat.cast_succ,
    show (((k + 1 : ℕ) : PowerSeries R)) = C ((k + 1 : ℕ) : R) by simp,
    coeff_C_mul, Nat.add_sub_cancel] at hd
  rw [mul_assoc, hd, ← mul_assoc, ratInv_mul_natCast (R := R) _ (Nat.succ_pos k), one_mul]

/-- The trace-log formula for the unit-step transfer. The coefficient of `u^n`
only receives traces of lengths at most `2Kn`. -/
theorem coeff_edgeTransfer_neg_log_det_eq_trace_sum (K n : ℕ) :
    let T := edgeTransfer (R := ℚ) K
    coeff n (-PowerSeries.logOf (1 - T).det) =
      ∑ r ∈ Finset.Icc 1 ((K + K) * n),
        PowerSeries.C (1 / (r : ℚ)) * coeff n (Matrix.trace (T ^ r)) := by
  let T := edgeTransfer (R := ℚ) K
  have hdet : constantCoeff (1 - T).det = 1 := edgeTransfer_det_outerConstant K
  change coeff n (-PowerSeries.logOf (1 - T).det) = _
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_logOf, hdet]
  | succ n =>
      have hvanish (q : ℕ) (hq : q ≤ n) (i j : EdgeState K) :
          coeff q ((T ^ ((K + K) * (n + 1))) i j) = 0 :=
        coeff_edgeTransfer_pow_eq_zero_of_le K _ q i j
          (Nat.mul_le_mul_left _ (Nat.succ_le_succ hq))
      simpa only [PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply] using
        coeff_succ_neg_logOf_det_one_sub T hdet n ((K + K) * (n + 1)) hvanish

end TraceLog

end

end GinibreProducts
