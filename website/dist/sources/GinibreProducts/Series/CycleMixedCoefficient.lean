import GinibreProducts.Series.BivariateEuler
import GinibreProducts.Series.CycleDiagonalSpecialization
import GinibreProducts.Series.CycleLog
import GinibreProducts.Exceptional.CycleCoefficients
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Tactic.LinearCombination

/-!
# The exact two-face cycle logarithm

After the total-degree derivative, the determinant logarithm factors into two
one-variable Fuss series. This computes the mixed coefficients directly.
-/

set_option autoImplicit false

namespace GinibreProducts

noncomputable section

open PowerSeries

local instance : IsAddTorsionFree (PowerSeries ℚ) :=
  IsAddTorsionFree.of_module_rat (PowerSeries ℚ)

private def euler {R : Type*} [CommRing R] (f : PowerSeries R) : PowerSeries R :=
  X * derivative R f

private theorem coeff_euler {R : Type*} [CommRing R] (n : ℕ) (f : PowerSeries R) :
    coeff n (euler f) = (n : R) * coeff n f := by
  cases n <;> simp [euler, coeff_succ_X_mul, coeff_derivative, mul_comm]

private def innerEuler : Derivation ℚ (BivariateSeries ℚ) (BivariateSeries ℚ) :=
  Derivation.mk'
    { toFun := bivariateEulerV
      map_add' := map_add bivariateEulerV
      map_smul' := fun r f => by
        apply PowerSeries.ext
        intro n
        simp [coeff_bivariateEulerV] }
    (by
      intro f g
      change bivariateEulerV (f * g) = f * bivariateEulerV g + g * bivariateEulerV f
      simpa only [add_comm, mul_comm g] using bivariateEulerV_mul f g)

private theorem coeff_innerEuler (n : ℕ) (f : BivariateSeries ℚ) :
    coeff n (innerEuler f) = euler (coeff n f) :=
  coeff_bivariateEulerV f n

private theorem innerEuler_derivative (f : BivariateSeries ℚ) :
    innerEuler (derivative (PowerSeries ℚ) f) =
      derivative (PowerSeries ℚ) (innerEuler f) := by
  apply PowerSeries.ext
  intro n
  simp [coeff_innerEuler, coeff_derivative, euler, Derivation.leibniz, smul_eq_mul, mul_assoc]
  exact mul_comm _ _

/-- Logarithmic differentiation in the coefficient variable. -/
private theorem innerEuler_log_mul (f : BivariateSeries ℚ) (hf : constantCoeff f = 1) :
    innerEuler (logOf f) * f = innerEuler f := by
  let g := PowerSeries.invOfUnit f (1 : (PowerSeries ℚ)ˣ)
  have hgf : g * f = 1 := PowerSeries.invOfUnit_mul _ _ (by simpa using hf)
  have hfne : f ≠ 0 := by
    intro he
    simp [he] at hf
  have hl := Series.derivative_logOf_mul_self_general f hf
  have he := congrArg innerEuler hl
  simp only [Derivation.leibniz, smul_eq_mul, innerEuler_derivative] at he
  have hg := congrArg (derivative (PowerSeries ℚ)) hgf
  simp only [Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero] at hg
  have hgi : derivative (PowerSeries ℚ) g * f = -derivative (PowerSeries ℚ) (logOf f) := by
    linear_combination hg + g * hl - derivative (PowerSeries ℚ) (logOf f) * hgf
  have h : innerEuler (logOf f) = innerEuler f * g := by
    apply PowerSeries.derivative.ext
    · apply mul_right_cancel₀ hfne
      simp only [Derivation.leibniz, smul_eq_mul]
      linear_combination he - innerEuler f * hgi - derivative (PowerSeries ℚ) (innerEuler f) * hgf
    · rw [map_mul, ← coeff_zero_eq_constantCoeff_apply (innerEuler (logOf f)),
        ← coeff_zero_eq_constantCoeff_apply (innerEuler f), coeff_innerEuler, coeff_innerEuler]
      simp [euler, hf, constantCoeff_logOf]
  rw [h, mul_assoc, hgf, mul_one]

private def totalEuler (f : BivariateSeries ℚ) : BivariateSeries ℚ :=
  euler f + innerEuler f

private theorem totalEuler_mul (f g : BivariateSeries ℚ) :
    totalEuler (f * g) = totalEuler f * g + f * totalEuler g := by
  simp only [totalEuler, euler, Derivation.leibniz, smul_eq_mul]
  ring

private theorem totalEuler_sub (f g : BivariateSeries ℚ) :
    totalEuler (f - g) = totalEuler f - totalEuler g := by
  simp only [totalEuler, euler, map_sub]
  ring

private theorem totalEuler_pow (f : BivariateSeries ℚ) (r : ℕ) :
    totalEuler (f ^ r) = (r : BivariateSeries ℚ) * f ^ (r - 1) * totalEuler f := by
  simp only [totalEuler, euler, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
  ring

private theorem totalEuler_neg_log_mul (f : BivariateSeries ℚ) (hf : constantCoeff f = 1) :
    totalEuler (-logOf f) * f = -totalEuler f := by
  simp only [totalEuler, euler, map_neg, add_mul, mul_neg, neg_mul, mul_assoc,
    Series.derivative_logOf_mul_self_general f hf, innerEuler_log_mul f hf]
  ring

private theorem bivariateCoeff_totalEuler (f : BivariateSeries ℚ) (n m : ℕ) :
    bivariateCoeff n m (totalEuler f) = ((n : ℚ) + (m : ℚ)) * bivariateCoeff n m f := by
  simp only [bivariateCoeff, totalEuler, map_add, coeff_euler, coeff_innerEuler]
  rw [← map_natCast (C : ℚ →+* PowerSeries ℚ), coeff_C_mul]
  ring

private theorem totalEuler_left (f : PowerSeries ℚ) :
    totalEuler (bivariateUMap f) = bivariateUMap (euler f) := by
  apply PowerSeries.ext
  intro n
  simp only [totalEuler, map_add, coeff_euler, coeff_innerEuler, bivariateUMap, coeff_map]
  have he : euler (C (coeff n f)) = 0 := by simp [euler]
  rw [he, add_zero, ← map_natCast (C : ℚ →+* PowerSeries ℚ), ← map_mul]

private theorem totalEuler_right (f : PowerSeries ℚ) :
    totalEuler (bivariateVMap f) = bivariateVMap (euler f) := by
  apply PowerSeries.ext
  intro n
  rw [totalEuler, map_add, coeff_euler, coeff_innerEuler]
  cases n <;> simp [bivariateVMap, euler, coeff_succ_C]

/-- The chain determinant for independent face variables. -/
def cycleBivariateDeterminant (K : ℕ) : BivariateSeries ℚ :=
  chainContinuant K (bivariateFussLeft K) (bivariateFussRight K)

private theorem cycleBivariateDeterminant_relation (K : ℕ) :
    (bivariateFussLeft K - bivariateFussRight K) * cycleBivariateDeterminant K =
      bivariateFussLeft K ^ (K + 1) * bivariateFussRight K ^ (K + 1) *
        (bivariateU - bivariateV) := by
  exact sub_mul_chainContinuant_of_tree_equation _ _ K _ _
    (bivariateFussLeft_tree (R := ℚ) K) (bivariateFussRight_tree (R := ℚ) K)

private theorem cycleBivariateDeterminant_outerConstant (K : ℕ) :
    constantCoeff (cycleBivariateDeterminant K) = 1 := by
  exact chainContinuant_map_eq_one_of_left (bivariateFussLeft (R := ℚ) K)
    (bivariateFussRight K) K (constantCoeff : BivariateSeries ℚ →+* PowerSeries ℚ)
    (constantCoeff_bivariateFussLeft K)

/-- The scalar series `(F-1)/(1-K(F-1))`, with its unit inverse in the
power-series ring. -/
private def fussEulerRatio (K : ℕ) : PowerSeries ℚ :=
  let F := fussCatalanSeriesOver ℚ K
  (F - 1) * PowerSeries.invOfUnit (1 - (K : PowerSeries ℚ) * (F - 1)) (1 : ℚˣ)

private theorem fussEulerRatio_mul (K : ℕ) :
    (1 - (K : PowerSeries ℚ) * (fussCatalanSeriesOver ℚ K - 1)) * fussEulerRatio K =
      fussCatalanSeriesOver ℚ K - 1 := by
  let F := fussCatalanSeriesOver ℚ K
  let A := 1 - (K : PowerSeries ℚ) * (F - 1)
  have hA : constantCoeff A = (1 : ℚˣ) := by simp [A, F]
  change A * ((F - 1) * invOfUnit A 1) = F - 1
  rw [mul_left_comm, PowerSeries.mul_invOfUnit _ _ hA, mul_one]

private theorem euler_fussCatalanSeries (K : ℕ) :
    euler (fussCatalanSeriesOver ℚ K) = fussCatalanSeriesOver ℚ K * fussEulerRatio K := by
  let F := fussCatalanSeriesOver ℚ K
  let A := 1 - (K : PowerSeries ℚ) * (F - 1)
  let T := fussEulerRatio K
  have hA : constantCoeff A = 1 := by simp [A, F]
  have ha : A ≠ 0 := by intro hz; simp [hz] at hA
  have htree : F - 1 = X * F ^ (K + 1) := by
    have h := fussCatalanSeriesOver_equation ℚ K
    change F = 1 + X * F ^ (K + 1) at h
    linear_combination h
  have hd := congrArg (derivative ℚ) htree
  simp only [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz, smul_eq_mul,
    derivative_X, mul_one, Derivation.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hd
  have h := fussEulerRatio_mul K
  change A * T = F - 1 at h
  change euler F = F * T
  apply mul_right_cancel₀ ha
  rw [mul_assoc F T A, mul_comm T A, h]
  dsimp only [euler, A]
  rw [pow_succ] at htree hd
  linear_combination X * F * hd -
    (F + X * derivative ℚ F * ((K : PowerSeries ℚ) + 1)) * htree

private theorem coeff_fussEulerRatio (K n : ℕ) (hn : 0 < n) :
    coeff n (fussEulerRatio K) =
      (((K + 1) * n).choose n : ℚ) / (K + 1 : ℚ) := by
  let F := fussCatalanSeriesOver ℚ K
  have h : C (K + 1 : ℚ) * fussEulerRatio K = F - 1 + C (K : ℚ) * euler F := by
    rw [show euler F = F * fussEulerRatio K from euler_fussCatalanSeries K]
    have hratio := fussEulerRatio_mul K
    change (1 - (K : PowerSeries ℚ) * (F - 1)) * fussEulerRatio K = F - 1 at hratio
    simp only [map_add, map_natCast, map_one]
    linear_combination hratio
  have hh := congrArg (coeff n) h
  rw [coeff_C_mul] at hh
  simp only [coeff_C_mul, map_add, map_sub, coeff_one, if_neg hn.ne', sub_zero,
    coeff_euler, F, coeff_fussCatalanSeriesOver] at hh
  have hw := congrArg (fun m : ℕ => (m : ℚ)) (fussCatalanCoefficient_weighted K n)
  push_cast at hw
  apply (eq_div_iff (by positivity : (K + 1 : ℚ) ≠ 0)).2
  linear_combination hh + hw

private theorem coeff_zero_fussEulerRatio (K : ℕ) : coeff 0 (fussEulerRatio K) = 0 := by
  simp [fussEulerRatio, coeff_zero_eq_constantCoeff]

/-- The total Euler derivative removes the mixed logarithm's denominator
`n+m`, leaving a product of the two scalar Euler ratios. -/
private theorem cycleDeterminant_euler (K : ℕ) :
    totalEuler (-logOf (cycleBivariateDeterminant K)) =
      (K : BivariateSeries ℚ) * ((K : BivariateSeries ℚ) + 1) *
        (bivariateUMap (fussEulerRatio K) * bivariateVMap (fussEulerRatio K)) := by
  let f : BivariateSeries ℚ := bivariateFussLeft K
  let g : BivariateSeries ℚ := bivariateFussRight K
  let p := bivariateUMap (fussEulerRatio K)
  let q := bivariateVMap (fussEulerRatio K)
  let D := cycleBivariateDeterminant K
  let k : BivariateSeries ℚ := K
  let c := k + 1
  let z : BivariateSeries ℚ := bivariateU - bivariateV
  have hf : totalEuler f = f * p := by
    change totalEuler (bivariateUMap _) = _
    rw [totalEuler_left, euler_fussCatalanSeries, bivariateUMap_mul]
    rfl
  have hg : totalEuler g = g * q := by
    change totalEuler (bivariateVMap _) = _
    rw [totalEuler_right, euler_fussCatalanSeries, bivariateVMap_mul]
    rfl
  have hp : (f - 1) * (1 + k * p) = p := by
    have h := congrArg (bivariateUMap (R := ℚ)) (fussEulerRatio_mul K)
    simp only [map_sub, map_mul, map_one, map_natCast, bivariateFussLeft, f, p, k] at h ⊢
    linear_combination -h
  have hq : (g - 1) * (1 + k * q) = q := by
    have h := congrArg (bivariateVMap (R := ℚ)) (fussEulerRatio_mul K)
    simp only [map_sub, map_mul, map_one, map_natCast, bivariateFussRight, g, q, k] at h ⊢
    linear_combination -h
  have hdiff : (f - g) * (1 + k * p) * (1 + k * q) = p - q := by
    linear_combination (1 + k * q) * hp - (1 + k * p) * hq
  have hquot : f * p - g * q = (f - g) * (1 + c * (p + q) + k * c * p * q) := by
    dsimp only [c]
    linear_combination -f * hdiff + (f - g) * (1 + k * q) * hp
  have hz : totalEuler z = z := by
    rw [show z = bivariateUMap (X : PowerSeries ℚ) - bivariateVMap (X : PowerSeries ℚ) by simp [z]]
    rw [totalEuler_sub, totalEuler_left, totalEuler_right]
    simp [euler]
  have hpf : totalEuler (f ^ (K + 1)) = c * f ^ (K + 1) * p := by
    rw [totalEuler_pow, hf, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    dsimp only [c, k]
    ring
  have hpg : totalEuler (g ^ (K + 1)) = c * g ^ (K + 1) * q := by
    rw [totalEuler_pow, hg, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    dsimp only [c, k]
    ring
  have hrel : (f - g) * D = f ^ (K + 1) * g ^ (K + 1) * z :=
    cycleBivariateDeterminant_relation K
  have hd := congrArg totalEuler hrel
  rw [totalEuler_mul, totalEuler_sub, hf, hg, totalEuler_mul, hz, totalEuler_mul, hpf, hpg] at hd
  have hc : constantCoeff D = 1 := cycleBivariateDeterminant_outerConstant K
  have hdne : D ≠ 0 := by intro he; simp [he] at hc
  have hl := totalEuler_neg_log_mul D hc
  change totalEuler (-logOf D) = k * c * (p * q)
  apply mul_left_cancel₀ (mul_ne_zero (bivariateFuss_sub_ne_zero K) hdne)
  linear_combination (f - g) * hl - hd + D * hquot + (1 + c * (p + q)) * hrel

private theorem bivariateCoeff_fussEulerRatio (K n m : ℕ) :
    bivariateCoeff n m
        ((K : BivariateSeries ℚ) * ((K : BivariateSeries ℚ) + 1) *
          (bivariateUMap (fussEulerRatio K) * bivariateVMap (fussEulerRatio K))) =
      (K : ℚ) * (K + 1 : ℚ) * (coeff n (fussEulerRatio K) * coeff m (fussEulerRatio K)) := by
  let T := fussEulerRatio K
  let a : ℚ := (K : ℚ) * (K + 1 : ℚ)
  have ha : (K : BivariateSeries ℚ) * ((K : BivariateSeries ℚ) + 1) =
      PowerSeries.C (PowerSeries.C a) := by simp [a]
  rw [ha]
  unfold bivariateCoeff
  rw [coeff_C_mul, coeff_C_mul, mul_comm (bivariateUMap T), bivariateVMap, coeff_C_mul,
    bivariateUMap, coeff_map, mul_comm T, coeff_C_mul]

/-- The exact two-face coefficient comes from the negative logarithm of
the genuine chain determinant with normalization `2nm`. -/
theorem twoFaceCycleCoefficient_eq_determinant_log (K n m : ℕ)
    (hn : 0 < n) (hm : 0 < m) :
    twoFaceCycleCoefficient K n m =
      2 * (n : ℚ) * (m : ℚ) *
        bivariateCoeff n m (-PowerSeries.logOf (cycleBivariateDeterminant K)) := by
  have hc : twoFaceCycleCoefficient K n m = twoFaceCycleClosedForm K n m := by
    by_cases hK : 0 < K
    · exact twoFaceCycleCoefficient_eq_closedForm K n m hK hn hm
    · obtain rfl : K = 0 := by omega
      simp [twoFaceCycleClosedForm]
  have h := congrArg (bivariateCoeff n m) (cycleDeterminant_euler K)
  rw [bivariateCoeff_totalEuler, bivariateCoeff_fussEulerRatio,
    coeff_fussEulerRatio K n hn, coeff_fussEulerRatio K m hm] at h
  rw [hc, twoFaceCycleClosedForm, Nat.cast_add]
  have hkq : (K + 1 : ℚ) ≠ 0 := by positivity
  have hnm : (n : ℚ) + (m : ℚ) ≠ 0 := by positivity
  field_simp [hkq] at h
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply (div_eq_iff (mul_ne_zero hkq hnm)).2
  linear_combination -2 * (n : ℚ) * (m : ℚ) * h

private theorem diagonal_totalEuler (f : BivariateSeries ℚ) :
    bivariateDiagonal (totalEuler f) = euler (bivariateDiagonal f) := by
  ext n
  rw [coeff_bivariateDiagonal, coeff_euler, coeff_bivariateDiagonal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [bivariateCoeff_totalEuler, ← Nat.cast_add, Finset.mem_antidiagonal.mp hp]

/-- The diagonal marking counts the same two-variable coefficients by their
total degree. The logarithmic derivative supplies one common convolution. -/
theorem oneFaceCycleCoefficient_eq_diagonalLog (K n : ℕ) :
    (n : ℚ) / 2 * coeff n
        (-logOf (chainContinuant K (fussCatalanSeriesOver ℚ K) (fussCatalanSeriesOver ℚ K))) =
      oneFaceCycleCoefficient K n := by
  let D := cycleBivariateDeterminant K
  let d : BivariateSeries ℚ →+* PowerSeries ℚ := bivariateDiagonal
  let F := fussCatalanSeriesOver ℚ K
  have hdiag : d D = chainContinuant K F F := by
    simp [d, D, F, cycleBivariateDeterminant, chainContinuant_map, bivariateFussLeft,
      bivariateFussRight]
  have hc : constantCoeff (d D) = 1 := by
    rw [hdiag]
    exact chainContinuant_map_eq_one_of_left F F K constantCoeff
      (constantCoeff_fussCatalanSeriesOver K)
  have hD : d D ≠ 0 := by intro e; simp [e] at hc
  have hm := congrArg d (totalEuler_neg_log_mul D (cycleBivariateDeterminant_outerConstant K))
  change d (totalEuler (-logOf D) * D) = d (-totalEuler D) at hm
  simp only [map_mul, map_neg, show ∀ f, d (totalEuler f) = euler (d f) from diagonal_totalEuler] at hm
  have hlog : euler (-logOf (d D)) * d D = -euler (d D) := by
    simp only [euler, map_neg, mul_neg, neg_mul, mul_assoc,
      Series.derivative_logOf_mul_self_general _ hc]
  have he := mul_right_cancel₀ hD (hlog.trans hm.symm)
  rw [← map_neg d, ← diagonal_totalEuler, cycleDeterminant_euler] at he
  simp only [d, map_mul, map_add, map_natCast, map_one, bivariateDiagonal_bivariateUMap,
    bivariateDiagonal_bivariateVMap] at he
  rw [show bivariateDiagonal D = chainContinuant K F F from hdiag] at he
  have hcoeff := congrArg (coeff n) he
  rw [coeff_euler, show (K : PowerSeries ℚ) * ((K : PowerSeries ℚ) + 1) =
      C ((K : ℚ) * (K + 1)) by simp only [map_mul, map_add, map_natCast, map_one],
    coeff_C_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  have hs : Finset.Icc 1 (n - 1) ⊆ Finset.range (n + 1) := by
    intro j hj
    have := Finset.mem_Icc.mp hj
    exact Finset.mem_range.mpr (by omega)
  have hzero j (hj : j ∈ Finset.range (n + 1)) (hnot : j ∉ Finset.Icc 1 (n - 1)) :
      coeff j (fussEulerRatio K) * coeff (n - j) (fussEulerRatio K) = 0 := by
    have hjn := Finset.mem_range.mp hj
    simp only [Finset.mem_Icc] at hnot
    rcases (show j = 0 ∨ n - j = 0 by omega) with h | h <;>
      simp [h, coeff_zero_fussEulerRatio]
  rw [← Finset.sum_subset hs hzero] at hcoeff
  rw [oneFaceCycleCoefficient, Finset.mul_sum]
  calc
    _ = ∑ j ∈ Finset.Icc 1 (n - 1),
          ((K : ℚ) * (K + 1) / 2) *
            (coeff j (fussEulerRatio K) * coeff (n - j) (fussEulerRatio K)) := by
      rw [← Finset.mul_sum]
      linear_combination hcoeff / 2
    _ = _ := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hp := Finset.mem_Icc.mp hj
      rw [coeff_fussEulerRatio K j (by omega), coeff_fussEulerRatio K (n - j) (by omega)]
      field_simp

/-- Squaring the central binomial series gives the geometric series.
This supplies a reference convolution of mass one after normalization. -/
theorem sum_centralBinomial_mul (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), ((2 * j).choose j : ℚ) *
      ((2 * (n - j)).choose (n - j) : ℚ)) = (4 : ℚ) ^ n := by
  let F := fussCatalanSeriesOver ℚ 1
  let P := fussEulerRatio 1
  let B := 1 + C (2 : ℚ) * P
  have hBP : (2 - F) * B = F := by
    have hP := fussEulerRatio_mul 1
    change (1 - (1 : PowerSeries ℚ) * (F - 1)) * P = F - 1 at hP
    simp only [B, map_ofNat]
    linear_combination 2 * hP
  have htree := fussCatalanSeriesOver_equation ℚ 1
  change F = 1 + X * F ^ 2 at htree
  have hF : (1 - C 4 * X) * (F * F) = (2 - F) ^ 2 := by
    rw [map_ofNat]
    linear_combination 4 * htree
  have hne : (2 - F) ≠ 0 := by
    intro h
    have hc := congrArg (constantCoeff : PowerSeries ℚ →+* ℚ) h
    norm_num [F, map_ofNat] at hc
  have hB : (1 - C 4 * X) * (B * B) = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hne)
    calc
      _ = (1 - C 4 * X) * ((2 - F) * B) ^ 2 := by ring
      _ = _ := by rw [hBP, pow_two F, hF, mul_one]
  have hcoeff (j : ℕ) : coeff j B = ((2 * j).choose j : ℚ) := by
    change coeff j (1 + C (2 : ℚ) * P) = _
    rw [map_add, coeff_C_mul]
    cases j with
    | zero => simp [P, coeff_zero_fussEulerRatio]
    | succ j =>
        have h := coeff_fussEulerRatio 1 (j + 1) (Nat.succ_pos j)
        norm_num at h
        rw [show coeff (j + 1) P = _ from h]
        simp
        ring
  have hgeom (j : ℕ) : coeff j (B * B) = (4 : ℚ) ^ j := by
    induction j with
    | zero =>
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        simp [hcoeff]
    | succ j ih =>
        have h := congrArg (coeff (j + 1)) hB
        rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_succ_X_mul] at h
        rw [pow_succ', ← ih]
        exact sub_eq_zero.mp (by simpa using h)
  rw [← hgeom n, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [hcoeff]

end
end GinibreProducts
