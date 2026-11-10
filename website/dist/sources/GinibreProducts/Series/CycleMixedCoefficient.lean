import GinibreProducts.Series.BivariateChain
import GinibreProducts.Series.LagrangeFuss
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

private def innerEulerLinear : BivariateSeries ℚ →ₗ[ℚ] BivariateSeries ℚ where
  toFun f := PowerSeries.mk (fun n => euler (coeff n f))
  map_add' f g := by
    apply PowerSeries.ext
    intro n
    simp [euler, mul_add]
  map_smul' r f := by
    apply PowerSeries.ext
    intro n
    simp [euler]

private theorem coeff_innerEulerLinear (n : ℕ) (f : BivariateSeries ℚ) :
    coeff n (innerEulerLinear f) = euler (coeff n f) := by
  change coeff n (PowerSeries.mk fun i => euler (coeff i f)) = _
  rw [coeff_mk]

private def innerEuler : Derivation ℚ (BivariateSeries ℚ) (BivariateSeries ℚ) :=
  Derivation.mk' innerEulerLinear (by
    intro f g
    apply PowerSeries.ext
    intro n
    rw [smul_eq_mul, smul_eq_mul, mul_comm g (innerEulerLinear f)]
    simp only [map_add, coeff_innerEulerLinear, coeff_mul, euler, map_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    simp only [Derivation.leibniz, smul_eq_mul]
    ring)

private theorem coeff_innerEuler (n : ℕ) (f : BivariateSeries ℚ) :
    coeff n (innerEuler f) = euler (coeff n f) :=
  coeff_innerEulerLinear n f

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

private theorem fuss_diff_nonzero (K : ℕ) :
    (bivariateFussLeft (R := ℚ) K - bivariateFussRight K) ≠ 0 := by
  intro h
  have he := congrArg (bivariateCoeff 1 0) h
  simp [bivariateCoeff, bivariateFussLeft, bivariateFussRight, bivariateUMap, bivariateVMap] at he

private theorem cycleBivariateDeterminant_outerConstant (K : ℕ) :
    constantCoeff (cycleBivariateDeterminant K) = 1 := by
  let F := fussCatalanSeriesOver ℚ K
  have h := congrArg constantCoeff (cycleBivariateDeterminant_relation K)
  have hF := fussCatalanSeriesOver_equation ℚ K
  change F = 1 + X * F ^ (K + 1) at hF
  have hprod : X * F ^ (K + 1) ≠ 0 :=
    mul_ne_zero PowerSeries.X_ne_zero (pow_ne_zero _ (by
      intro hz
      have ht : constantCoeff F = 1 := by simp [F]
      simp [hz] at ht))
  have hnz : 1 - F ≠ 0 := by
    rw [show 1 - F = -(X * F ^ (K + 1)) by linear_combination -hF]
    exact neg_ne_zero.mpr hprod
  apply mul_left_cancel₀ hnz
  simp only [map_mul, map_pow, map_sub, constantCoeff_bivariateFussLeft, one_pow, one_mul,
    bivariateFussRight, bivariateVMap, constantCoeff_C, bivariateU, bivariateV,
    constantCoeff_X, zero_sub] at h
  linear_combination h + hF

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
  let B : PowerSeries ℚ := 1 + X
  let H := logOf B
  have hF : constantCoeff F = 1 := by simp [F]
  have hFn : F ≠ 0 := by intro hz; simp [hz] at hF
  have ht : euler (logOf F) = fussEulerRatio K := by
    apply mul_right_cancel₀ hFn
    rw [euler, mul_assoc, Series.derivative_logOf_mul_self_general _ hF]
    change euler F = _
    rw [euler_fussCatalanSeries]
    ring
  have hs : HasSubst (F - 1) := HasSubst.of_constantCoeff_zero' (by simp [hF])
  have hsub : H.subst (F - 1) = logOf F := by
    rw [← Series.logOf_subst_general B _ (by simp [B]) (by simp [hF])]
    have hB : B.subst (F - 1) = F := by
      simp [B, ← coe_substAlgHom hs, substAlgHom_X]
    rw [hB]
  have hlog : derivative ℚ H * B = 1 := by
    rw [Series.derivative_logOf_mul_self_general B (by simp [B])]
    simp [B]
  let d := (K + 1) * n - 1
  have hd : d + 1 = (K + 1) * n := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos K) hn)
  have hp : derivative ℚ H * B ^ ((K + 1) * n) = B ^ d := by
    rw [← hd, pow_succ', ← mul_assoc, hlog, one_mul]
  have hl := lagrange_cycleTreeSeries K n H hn
  change (n : ℚ) * coeff n (H.subst (F - 1)) =
    coeff (n - 1) (derivative ℚ H * B ^ ((K + 1) * n)) at hl
  rw [hsub, hp] at hl
  rw [← ht, coeff_euler, hl]
  have hbin : coeff (n - 1) (B ^ d) = (d.choose (n - 1) : ℚ) := by
    change coeff (n - 1) ((1 + X : PowerSeries ℚ) ^ d) = _
    rw [← PowerSeries.binomialSeries_nat (R := ℚ) (A := ℚ) d, PowerSeries.binomialSeries_coeff]
    simp [Ring.choose_natCast]
  rw [hbin]
  have hchoose : ((d + 1 : ℕ) : ℚ) * (d.choose (n - 1) : ℚ) =
      (((d + 1).choose n : ℕ) : ℚ) * (n : ℚ) := by
    exact_mod_cast (by simpa only [Nat.sub_add_cancel hn] using
      Nat.add_one_mul_choose_eq d (n - 1))
  rw [hd] at hchoose
  push_cast at hchoose
  apply (eq_div_iff (by positivity : (K + 1 : ℚ) ≠ 0)).2
  apply mul_right_cancel₀ (by positivity : (n : ℚ) ≠ 0)
  linear_combination hchoose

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
  apply mul_left_cancel₀ (mul_ne_zero (fuss_diff_nonzero K) hdne)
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

end
end GinibreProducts
