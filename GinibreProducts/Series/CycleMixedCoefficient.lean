import GinibreProducts.Series.BivariateChain
import GinibreProducts.Series.CycleLog
import GinibreProducts.Series.FussCoefficients
import GinibreProducts.Series.LagrangeFuss
import GinibreProducts.Series.LogAlgebraGeneral
import GinibreProducts.Exceptional.CycleCoefficients
import Mathlib.Algebra.Module.Rat
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The mixed coefficient of the real two-face cycle determinant

The variable `u` is the outer power-series variable and `v` is the inner
variable.  The divided difference of the Fuss--Catalan series has an outer
constant coefficient equal to `F_K(v)^(K+1)`.  Dividing by this *unit* gives a
series with outer constant coefficient one.  Its formal logarithm is therefore
well-defined in the ordinary iterated power-series ring.  This normalization
retains the two independent face variables.

The coefficient calculation below uses the elementary substitution `u ↦ vt`
(`PowerSeries.rescale`) and an ordinary inverse of `F_K(v)^(K+1)`.  It never
requires a Laurent series or an invalid outer-variable logarithm of a series
whose outer constant coefficient differs from one.
-/

namespace GinibreProducts

noncomputable section

open PowerSeries

local instance : IsAddTorsionFree (PowerSeries ℚ) :=
  IsAddTorsionFree.of_module_rat (PowerSeries ℚ)

/-- The exact scalar determinant of the two-variable chain operator. -/
def cycleBivariateDeterminant (K : ℕ) : BivariateSeries ℚ :=
  chainContinuant K (bivariateFussLeft K) (bivariateFussRight K)

/-- The divided difference `(F_K(u)-F_K(v))/(u-v)`, defined coefficientwise. -/
def cycleBivariateDividedDifference (K : ℕ) : BivariateSeries ℚ :=
  bivariateDividedDifference (fussCatalanSeriesOver ℚ K)

/-- The constant-in-`u` factor of the divided difference. -/
def cycleFussSlope (K : ℕ) : PowerSeries ℚ :=
  fussCatalanSeriesOver ℚ K ^ (K + 1)

/-- The normalized divided difference, whose outer constant coefficient is one. -/
def cycleNormalizedDividedDifference (K : ℕ) : BivariateSeries ℚ :=
  cycleBivariateDividedDifference K * PowerSeries.C ((cycleFussSlope K)⁻¹)

theorem cycleFussSlope_constantCoeff (K : ℕ) :
    PowerSeries.constantCoeff (cycleFussSlope K) = 1 := by
  simp [cycleFussSlope]

theorem cycleDividedDifference_outerConstant (K : ℕ) :
    PowerSeries.constantCoeff (cycleBivariateDividedDifference K) =
      cycleFussSlope K := by
  apply PowerSeries.ext
  intro j
  simp only [cycleBivariateDividedDifference, bivariateDividedDifference,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
    Nat.zero_add, cycleFussSlope]
  have h := congrArg (PowerSeries.coeff (j + 1))
    (fussCatalanSeriesOver_equation ℚ K)
  simpa using h

theorem cycleNormalizedDividedDifference_outerConstant (K : ℕ) :
    PowerSeries.constantCoeff (cycleNormalizedDividedDifference K) = 1 := by
  have hA : PowerSeries.constantCoeff (cycleFussSlope K) ≠ 0 := by
    rw [cycleFussSlope_constantCoeff]
    exact one_ne_zero
  rw [cycleNormalizedDividedDifference, map_mul,
    cycleDividedDifference_outerConstant]
  change cycleFussSlope K * (cycleFussSlope K)⁻¹ = 1
  exact PowerSeries.mul_inv_cancel (cycleFussSlope K) hA

/-- The polynomial determinant identity after canceling `u-v` in the domain
of iterated power series. -/
theorem cycleDeterminant_mul_dividedDifference (K : ℕ) :
    cycleBivariateDeterminant K * cycleBivariateDividedDifference K =
      (bivariateFussLeft K * bivariateFussRight K) ^ (K + 1) := by
  let f : BivariateSeries ℚ := bivariateFussLeft K
  let g : BivariateSeries ℚ := bivariateFussRight K
  let d : BivariateSeries ℚ := cycleBivariateDividedDifference K
  let c : BivariateSeries ℚ := cycleBivariateDeterminant K
  have hdiff : (bivariateU - bivariateV) * d = f - g := by
    simpa only [d, cycleBivariateDividedDifference, f, g,
      bivariateFussLeft, bivariateFussRight] using
      (bivariateDividedDifference_identity (fussCatalanSeriesOver ℚ K))
  have hdet : (f - g) * c =
      f ^ (K + 1) * g ^ (K + 1) * (bivariateU - bivariateV) := by
    exact sub_mul_chainContinuant_of_tree_equation f g K
      bivariateU bivariateV (bivariateFussLeft_tree K)
      (bivariateFussRight_tree K)
  apply mul_left_cancel₀ (bivariateU_sub_V_ne_zero (R := ℚ))
  change (bivariateU - bivariateV) * (c * d) =
    (bivariateU - bivariateV) * ((f * g) ^ (K + 1))
  rw [mul_pow]
  calc
    (bivariateU - bivariateV) * (c * d) =
        (f - g) * c := by rw [← hdiff]; ring
    _ = f ^ (K + 1) * g ^ (K + 1) * (bivariateU - bivariateV) := hdet
    _ = (bivariateU - bivariateV) * (f ^ (K + 1) * g ^ (K + 1)) := by ring

/-- The chain determinant times the normalized divided difference is the
pure-`u` Fuss power.  This is the precise formal counterpart of the
manuscript's determinant quotient. -/
theorem cycleDeterminant_mul_normalized (K : ℕ) :
    cycleBivariateDeterminant K * cycleNormalizedDividedDifference K =
      bivariateFussLeft K ^ (K + 1) := by
  have hA : PowerSeries.constantCoeff (cycleFussSlope K) ≠ 0 := by
    rw [cycleFussSlope_constantCoeff]
    exact one_ne_zero
  have hg : bivariateFussRight (R := ℚ) K ^ (K + 1) =
      PowerSeries.C (cycleFussSlope K) := by
    simp [bivariateFussRight, bivariateVMap, cycleFussSlope]
  rw [cycleNormalizedDividedDifference, ← mul_assoc,
    cycleDeterminant_mul_dividedDifference, mul_pow, hg]
  have hi : PowerSeries.C (cycleFussSlope K) *
      PowerSeries.C ((cycleFussSlope K)⁻¹) =
      (1 : BivariateSeries ℚ) := by
    rw [← map_mul, PowerSeries.mul_inv_cancel (cycleFussSlope K) hA, map_one]
  calc
    bivariateFussLeft K ^ (K + 1) *
        PowerSeries.C (cycleFussSlope K) *
          PowerSeries.C ((cycleFussSlope K)⁻¹) =
        bivariateFussLeft K ^ (K + 1) *
          (PowerSeries.C (cycleFussSlope K) *
            PowerSeries.C ((cycleFussSlope K)⁻¹)) := by ring
    _ = _ := by rw [hi, mul_one]

theorem cycleBivariateDeterminant_outerConstant (K : ℕ) :
    PowerSeries.constantCoeff (cycleBivariateDeterminant K) = 1 := by
  have h := congrArg PowerSeries.constantCoeff
    (cycleDeterminant_mul_normalized K)
  simp only [map_mul, map_pow, cycleNormalizedDividedDifference_outerConstant,
    constantCoeff_bivariateFussLeft, mul_one, one_pow] at h
  exact h

/-- In the outer `u` variable the logarithm is taken only after the
normalization above.  The factor `F_K(u)^(K+1)` depends on `u` alone. -/
theorem cycleNegLogDeterminant_eq_normalized (K : ℕ) :
    -PowerSeries.logOf (cycleBivariateDeterminant K) =
      PowerSeries.logOf (cycleNormalizedDividedDifference K) -
        PowerSeries.logOf (bivariateFussLeft K ^ (K + 1)) := by
  have hlog := GinibreProducts.Series.logOf_mul_general
    (cycleBivariateDeterminant K)
    (cycleNormalizedDividedDifference K)
    (cycleBivariateDeterminant_outerConstant K)
    (cycleNormalizedDividedDifference_outerConstant K)
  rw [cycleDeterminant_mul_normalized] at hlog
  rw [hlog]
  abel

/-- The pure-`u` logarithm has no coefficient involving a positive power of
`v`.  Thus the mixed coefficient of the negative determinant logarithm comes
entirely from the normalized divided difference. -/
theorem cycleMixedCoeff_negLogDeterminant_eq_normalized
    (K n m : ℕ) (hm : 0 < m) :
    bivariateCoeff n m (-PowerSeries.logOf (cycleBivariateDeterminant K)) =
      bivariateCoeff n m (PowerSeries.logOf (cycleNormalizedDividedDifference K)) := by
  rw [cycleNegLogDeterminant_eq_normalized]
  have hmap : bivariateFussLeft (R := ℚ) K ^ (K + 1) =
      bivariateUMap (cycleFussSlope K) := by
    simp [bivariateFussLeft, bivariateUMap, cycleFussSlope]
  have hpure : PowerSeries.logOf (bivariateFussLeft (R := ℚ) K ^ (K + 1)) =
      bivariateUMap (PowerSeries.logOf (cycleFussSlope K)) := by
    rw [hmap]
    exact (GinibreProducts.Series.map_logOf_general
      (PowerSeries.C : ℚ →+* PowerSeries ℚ)
      (cycleFussSlope K) (cycleFussSlope_constantCoeff K)).symm
  rw [hpure]
  simp [bivariateCoeff, bivariateUMap, PowerSeries.coeff_map,
    PowerSeries.coeff_C_of_ne_zero (Nat.ne_of_gt hm)]

/-- The positive-power Lagrange coefficient of `X=F_K-1`, derived from the
already proved Fuss--Catalan power-coefficient theorem. -/
theorem cycleFussPositivePower_coeff (K n ell : ℕ)
    (hn : 0 < n) (hell : 0 < ell) (hle : ell ≤ n) :
    PowerSeries.coeff n ((fussCatalanSeriesOver ℚ K - 1) ^ ell) =
      (ell : ℚ) / (n : ℚ) *
        (Nat.choose ((K + 1) * n) (n - ell) : ℚ) := by
  let F := fussCatalanSeriesOver ℚ K
  have htree : F - 1 = PowerSeries.X * F ^ (K + 1) := by
    have h := fussCatalanSeriesOver_equation ℚ K
    change F = 1 + PowerSeries.X * F ^ (K + 1) at h
    linear_combination h
  have hmul : (K + 1) * (n - ell) + (K + 1) * ell =
      (K + 1) * n := by
    rw [← mul_add, Nat.sub_add_cancel hle]
  have hν : 0 < (K + 1) * ell := Nat.mul_pos (Nat.succ_pos K) hell
  have hB : (K : ℚ) + 1 ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero K)
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  change PowerSeries.coeff n ((F - 1) ^ ell) = _
  rw [htree, mul_pow, ← pow_mul, PowerSeries.coeff_X_pow_mul', if_pos hle]
  rw [coeff_fussCatalanSeriesOver_pow_closed ℚ K (n - ell)
    ((K + 1) * ell) hν, hmul]
  push_cast
  field_simp [hB, hnq]

/-- This identity is the divided difference after its `u=0` factor is
removed.  It is written without dividing by either `u-v` or `v`. -/
theorem cycleNormalized_difference_identity (K : ℕ) :
    (bivariateV - bivariateU) * cycleNormalizedDividedDifference K =
      bivariateV - bivariateU * bivariateUMap (cycleFussSlope K) *
        PowerSeries.C ((cycleFussSlope K)⁻¹) := by
  let f : BivariateSeries ℚ := bivariateFussLeft K
  let g : BivariateSeries ℚ := bivariateFussRight K
  let H : BivariateSeries ℚ := cycleBivariateDividedDifference K
  let A : PowerSeries ℚ := cycleFussSlope K
  have hdiff : (bivariateV - bivariateU) * H = g - f := by
    have h := bivariateDividedDifference_identity
      (fussCatalanSeriesOver ℚ K)
    change (bivariateU - bivariateV) * H = f - g at h
    linear_combination -h
  have hf : bivariateU * bivariateUMap A = f - 1 := by
    simpa only [A, cycleFussSlope, f, bivariateFussLeft,
      map_pow] using (bivariateFussLeft_tree (R := ℚ) K)
  have hg : bivariateV * PowerSeries.C A = g - 1 := by
    simpa only [A, cycleFussSlope, g, bivariateFussRight,
      bivariateVMap, map_pow] using (bivariateFussRight_tree (R := ℚ) K)
  have hA : PowerSeries.constantCoeff A ≠ 0 := by
    simpa only [A, cycleFussSlope_constantCoeff] using
      (one_ne_zero : (1 : ℚ) ≠ 0)
  have hinv : PowerSeries.C A * PowerSeries.C (A⁻¹) =
      (1 : BivariateSeries ℚ) := by
    rw [← map_mul, PowerSeries.mul_inv_cancel A hA, map_one]
  change (bivariateV - bivariateU) * (H * PowerSeries.C (A⁻¹)) =
    bivariateV - bivariateU * bivariateUMap A * PowerSeries.C (A⁻¹)
  calc
    (bivariateV - bivariateU) * (H * PowerSeries.C (A⁻¹)) =
        (g - f) * PowerSeries.C (A⁻¹) := by rw [← mul_assoc, hdiff]
    _ = (bivariateV * PowerSeries.C A -
          bivariateU * bivariateUMap A) * PowerSeries.C (A⁻¹) := by
          rw [hf, hg]
          ring
    _ = _ := by rw [sub_mul]; rw [mul_assoc, hinv]; ring

/-- Substitution `u ↦ vt` implemented by the standard rescaling homomorphism.
The new outer variable is still denoted `X` by Lean. -/
def cycleRescaledNormalized (K : ℕ) : BivariateSeries ℚ :=
  PowerSeries.rescale (PowerSeries.X : PowerSeries ℚ)
    (cycleNormalizedDividedDifference K)

/-- The rescaled Fuss slope `F_K(vt)^(K+1)`. -/
def cycleRescaledSlope (K : ℕ) : BivariateSeries ℚ :=
  PowerSeries.rescale (PowerSeries.X : PowerSeries ℚ)
    (bivariateUMap (cycleFussSlope K))

/-- The series whose powers give the mixed logarithmic coefficients. -/
def cycleRescaledDefect (K : ℕ) : BivariateSeries ℚ :=
  bivariateU * cycleRescaledSlope K *
    PowerSeries.C ((cycleFussSlope K)⁻¹)

private theorem rescale_cycle_constant (a b : PowerSeries ℚ) :
    PowerSeries.rescale a (PowerSeries.C b : BivariateSeries ℚ) =
      PowerSeries.C b := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_rescale]
  by_cases hn : n = 0
  · subst n
    simp
  · simp [PowerSeries.coeff_C_of_ne_zero hn]

private theorem cycle_bivariateV_ne_zero :
    (bivariateV (R := ℚ)) ≠ 0 := by
  intro h
  have hh := congrArg (PowerSeries.coeff 0) h
  have hx : (PowerSeries.X : PowerSeries ℚ) ≠ 0 := by
    intro hz
    have he := congrArg (PowerSeries.coeff 1) hz
    norm_num at he
  have hX : (PowerSeries.X : PowerSeries ℚ) = 0 := by
    simp [bivariateV] at hh
  exact hx hX

/-- The substitution identity used to extract the mixed coefficient. -/
theorem cycleRescaledNormalized_identity (K : ℕ) :
    (1 - bivariateU) * cycleRescaledNormalized K =
      1 - cycleRescaledDefect K := by
  let v : BivariateSeries ℚ := bivariateV
  have h := congrArg
    (PowerSeries.rescale (PowerSeries.X : PowerSeries ℚ))
    (cycleNormalized_difference_identity K)
  simp only [map_mul, map_sub, 
    bivariateU, bivariateV, rescale_cycle_constant, PowerSeries.rescale_X] at h
  change (v - v * bivariateU) * cycleRescaledNormalized K =
    v - v * bivariateU * cycleRescaledSlope K *
      PowerSeries.C ((cycleFussSlope K)⁻¹) at h
  apply mul_left_cancel₀ cycle_bivariateV_ne_zero
  change v * ((1 - bivariateU) * cycleRescaledNormalized K) =
    v * (1 - cycleRescaledDefect K)
  dsimp [cycleRescaledDefect]
  linear_combination h

theorem cycleRescaledNormalized_outerConstant (K : ℕ) :
    PowerSeries.constantCoeff (cycleRescaledNormalized K) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    cycleRescaledNormalized, PowerSeries.coeff_rescale]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply,
    cycleNormalizedDividedDifference_outerConstant]

theorem cycleRescaledDefect_outerConstant (K : ℕ) :
    PowerSeries.constantCoeff (cycleRescaledDefect K) = 0 := by
  simp [cycleRescaledDefect, bivariateU]

/-- Formal logarithms of the rescaled identity are valid in the outer
variable because all three factors have outer constant coefficient one. -/
theorem cycleRescaled_log_identity (K : ℕ) :
    PowerSeries.logOf (cycleRescaledNormalized K) =
      PowerSeries.logOf (1 - cycleRescaledDefect K) -
        PowerSeries.logOf (1 - bivariateU) := by
  have hfirst : PowerSeries.constantCoeff (1 - bivariateU (R := ℚ)) = 1 := by
    simp [bivariateU]
  have hlast : PowerSeries.constantCoeff (1 - cycleRescaledDefect K) = 1 := by
    simp [cycleRescaledDefect_outerConstant]
  have hlog := GinibreProducts.Series.logOf_mul_general
    (1 - bivariateU)
    (cycleRescaledNormalized K)
    hfirst (cycleRescaledNormalized_outerConstant K)
  rw [cycleRescaledNormalized_identity] at hlog
  rw [hlog]
  abel

private theorem cycle_rescale_eq_subst_C_mul_X
    {S : Type*} [CommRing S] (r : S) (f : PowerSeries S) :
    PowerSeries.rescale r f = f.subst (PowerSeries.C r * PowerSeries.X) := by
  rw [PowerSeries.rescale_eq_subst, PowerSeries.smul_eq_C_mul]

/-- The standard rescaling homomorphism commutes with the formal logarithm
on the constant-one subgroup.  Writing the rescaling argument as `C v * X`
fixes the coefficient-ring action explicitly in the iterated series ring. -/
theorem cycleRescale_log_normalized (K : ℕ) :
    PowerSeries.rescale (PowerSeries.X : PowerSeries ℚ)
      (PowerSeries.logOf (cycleNormalizedDividedDifference K)) =
        PowerSeries.logOf (cycleRescaledNormalized K) := by
  unfold cycleRescaledNormalized
  rw [cycle_rescale_eq_subst_C_mul_X, cycle_rescale_eq_subst_C_mul_X]
  have hzero : PowerSeries.constantCoeff
      (PowerSeries.C (PowerSeries.X : PowerSeries ℚ) *
        (PowerSeries.X : BivariateSeries ℚ)) = 0 := by
    rw [map_mul, PowerSeries.constantCoeff_X, mul_zero]
  exact (GinibreProducts.Series.logOf_subst_general
    (cycleNormalizedDividedDifference K)
    (PowerSeries.C (PowerSeries.X : PowerSeries ℚ) *
      (PowerSeries.X : BivariateSeries ℚ))
    (cycleNormalizedDividedDifference_outerConstant K)
    hzero).symm

/-- The rescaling `u↦vt` shifts the inner degree by exactly the outer degree. -/
theorem cycleMixedCoeff_normalized_eq_rescaled (K n m : ℕ) :
    bivariateCoeff n m (PowerSeries.logOf (cycleNormalizedDividedDifference K)) =
      PowerSeries.coeff (m + n)
        (PowerSeries.coeff n (PowerSeries.logOf (cycleRescaledNormalized K))) := by
  have h := congrArg (PowerSeries.coeff n)
    (cycleRescale_log_normalized K)
  rw [PowerSeries.coeff_rescale] at h
  have hcoeff := congrArg (PowerSeries.coeff (m + n)) h
  change PowerSeries.coeff (m + n)
      ((PowerSeries.X : PowerSeries ℚ) ^ n *
        PowerSeries.coeff n
          (PowerSeries.logOf (cycleNormalizedDividedDifference K))) =
      PowerSeries.coeff (m + n)
        (PowerSeries.coeff n (PowerSeries.logOf (cycleRescaledNormalized K))) at hcoeff
  rw [PowerSeries.coeff_X_pow_mul] at hcoeff
  exact hcoeff

private theorem cycleFussPower_shift (K n ell : ℕ) (hle : ell ≤ n) :
    PowerSeries.coeff n ((fussCatalanSeriesOver ℚ K - 1) ^ ell) =
      PowerSeries.coeff (n - ell) (cycleFussSlope K ^ ell) := by
  let F := fussCatalanSeriesOver ℚ K
  have htree : F - 1 = PowerSeries.X * F ^ (K + 1) := by
    have h := fussCatalanSeriesOver_equation ℚ K
    change F = 1 + PowerSeries.X * F ^ (K + 1) at h
    linear_combination h
  change PowerSeries.coeff n ((F - 1) ^ ell) = _
  rw [htree, mul_pow, PowerSeries.coeff_X_pow_mul', if_pos hle] ; rfl

/-- A power of the rescaled defect separates into the positive Fuss power
in `u` and the negative Fuss power in `v`.  The total inner degree is shifted
by the outer degree under `u↦vt`. -/
theorem cycleRescaledDefect_power_mixedCoeff (K n m ell : ℕ)
    (hle : ell ≤ n) :
    PowerSeries.coeff (m + n)
      (PowerSeries.coeff n (cycleRescaledDefect K ^ ell)) =
        PowerSeries.coeff n ((fussCatalanSeriesOver ℚ K - 1) ^ ell) *
          PowerSeries.coeff (m + ell) ((cycleFussSlope K)⁻¹ ^ ell) := by
  let A : PowerSeries ℚ := cycleFussSlope K
  let S : BivariateSeries ℚ := cycleRescaledSlope K
  let R : BivariateSeries ℚ := cycleRescaledDefect K
  have hS : PowerSeries.coeff (n - ell) (S ^ ell) =
      (PowerSeries.X : PowerSeries ℚ) ^ (n - ell) *
        PowerSeries.C (PowerSeries.coeff (n - ell) (A ^ ell)) := by
    have hpow : S ^ ell =
        PowerSeries.rescale (PowerSeries.X : PowerSeries ℚ)
          (bivariateUMap (A ^ ell)) := by
      change (PowerSeries.rescale (PowerSeries.X : PowerSeries ℚ)
        (bivariateUMap A)) ^ ell = _
      rw [← map_pow, ← map_pow]
    rw [hpow, PowerSeries.coeff_rescale]
    simp only [bivariateUMap, PowerSeries.coeff_map]
  have hR : PowerSeries.coeff n (R ^ ell) =
      (PowerSeries.X : PowerSeries ℚ) ^ (n - ell) *
        PowerSeries.C
          (PowerSeries.coeff n ((fussCatalanSeriesOver ℚ K - 1) ^ ell)) *
            (A⁻¹ ^ ell) := by
    have hpow : R ^ ell =
        (bivariateU : BivariateSeries ℚ) ^ ell *
          (PowerSeries.C ((A⁻¹) ^ ell) * S ^ ell) := by
      change (bivariateU * S * PowerSeries.C (A⁻¹)) ^ ell = _
      rw [mul_pow, mul_pow, map_pow]
      ring
    rw [hpow]
    change PowerSeries.coeff n
      ((PowerSeries.X : BivariateSeries ℚ) ^ ell *
        (PowerSeries.C ((A⁻¹) ^ ell) * S ^ ell)) = _
    rw [PowerSeries.coeff_X_pow_mul', if_pos hle,
      PowerSeries.coeff_C_mul, hS]
    rw [← cycleFussPower_shift K n ell hle]
    ring
  rw [hR]
  calc
    PowerSeries.coeff (m + n)
        ((PowerSeries.X : PowerSeries ℚ) ^ (n - ell) *
          PowerSeries.C
            (PowerSeries.coeff n ((fussCatalanSeriesOver ℚ K - 1) ^ ell)) *
              (A⁻¹ ^ ell)) =
        PowerSeries.coeff n ((fussCatalanSeriesOver ℚ K - 1) ^ ell) *
          PowerSeries.coeff (m + n)
            ((PowerSeries.X : PowerSeries ℚ) ^ (n - ell) *
              (A⁻¹ ^ ell)) := by
                rw [show (PowerSeries.X : PowerSeries ℚ) ^ (n - ell) *
                    PowerSeries.C
                      (PowerSeries.coeff n ((fussCatalanSeriesOver ℚ K - 1) ^ ell)) *
                      (A⁻¹ ^ ell) =
                    PowerSeries.C
                      (PowerSeries.coeff n ((fussCatalanSeriesOver ℚ K - 1) ^ ell)) *
                      ((PowerSeries.X : PowerSeries ℚ) ^ (n - ell) *
                        (A⁻¹ ^ ell)) by ring]
                rw [PowerSeries.coeff_C_mul]
    _ = _ := by
      rw [show m + n = (m + ell) + (n - ell) by omega,
        PowerSeries.coeff_X_pow_mul]

/-- Inverting the unit `F_K^(K+1)` agrees with taking the corresponding power
of the inverse of `F_K`. -/
theorem cycleFussSlope_inv_pow (K ell : ℕ) :
    (cycleFussSlope K)⁻¹ ^ ell =
      ((fussCatalanSeriesOver ℚ K)⁻¹) ^ ((K + 1) * ell) := by
  let F := fussCatalanSeriesOver ℚ K
  have hF : PowerSeries.constantCoeff F ≠ 0 := by
    simp [F]
  have hFp : PowerSeries.constantCoeff (F ^ (K + 1)) ≠ 0 := by
    simp [hF]
  have hFn : F ^ (K + 1) ≠ 0 := by
    intro hz
    apply hFp
    rw [hz, map_zero]
  have hinv : (F ^ (K + 1))⁻¹ = (F⁻¹) ^ (K + 1) := by
    apply mul_left_cancel₀ hFn
    rw [PowerSeries.mul_inv_cancel (F ^ (K + 1)) hFp,
      ← mul_pow, PowerSeries.mul_inv_cancel F hF, one_pow]
  change ((F ^ (K + 1))⁻¹) ^ ell = _
  rw [hinv, ← pow_mul]

private theorem cycleRescaled_pureLogCoeff_zero (n q : ℕ) (hq : 0 < q) :
    PowerSeries.coeff q
      (PowerSeries.coeff n
        (PowerSeries.logOf (1 - (bivariateU : BivariateSeries ℚ)))) = 0 := by
  have hsource : PowerSeries.constantCoeff
      (1 - (PowerSeries.X : PowerSeries ℚ)) = 1 := by simp
  have hpure : PowerSeries.logOf
      (1 - (bivariateU : BivariateSeries ℚ)) =
        bivariateUMap
          (PowerSeries.logOf (1 - (PowerSeries.X : PowerSeries ℚ))) := by
    have hmap : (1 - (bivariateU : BivariateSeries ℚ)) =
        bivariateUMap (1 - (PowerSeries.X : PowerSeries ℚ)) := by
      simp [bivariateUMap, bivariateU]
    rw [hmap]
    exact (GinibreProducts.Series.map_logOf_general
      (PowerSeries.C : ℚ →+* PowerSeries ℚ)
      (1 - (PowerSeries.X : PowerSeries ℚ)) hsource).symm
  rw [hpure]
  simpa [bivariateUMap, PowerSeries.coeff_map] using
    (PowerSeries.coeff_C_of_ne_zero (a :=
      PowerSeries.coeff n
        (PowerSeries.logOf (1 - (PowerSeries.X : PowerSeries ℚ))))
      (Nat.ne_of_gt hq))

/-- A finite coefficient expression for the logarithm of the normalized
divided difference.  No Laurent power is present: the formerly negative
`v` exponent is an ordinary coefficient of an invertible series. -/
theorem cycleNormalized_mixedLog_finite (K n m : ℕ) (hm : 0 < m) :
    bivariateCoeff n m (PowerSeries.logOf (cycleNormalizedDividedDifference K)) =
      -∑ ell ∈ Finset.Icc 1 n,
        (1 / (ell : ℚ)) *
          PowerSeries.coeff n ((fussCatalanSeriesOver ℚ K - 1) ^ ell) *
            PowerSeries.coeff (m + ell) ((cycleFussSlope K)⁻¹ ^ ell) := by
  let W : BivariateSeries ℚ := cycleRescaledDefect K
  have hpositive : 0 < m + n := by omega
  have hbase := cycleMixedCoeff_normalized_eq_rescaled K n m
  have hpure := cycleRescaled_pureLogCoeff_zero n (m + n) hpositive
  have hlog :
      PowerSeries.coeff (m + n)
        (PowerSeries.coeff n (PowerSeries.logOf (cycleRescaledNormalized K))) =
      PowerSeries.coeff (m + n)
        (PowerSeries.coeff n (PowerSeries.logOf (1 - W))) := by
    rw [cycleRescaled_log_identity]
    simp only [map_sub]
    simp [W, hpure]
  have hW : PowerSeries.constantCoeff W = 0 :=
    cycleRescaledDefect_outerConstant K
  have hseries := GinibreProducts.Series.neg_logOf_one_sub_eq_cycle_sum_general
    W hW
  have hfinite :
      -PowerSeries.coeff (m + n)
        (PowerSeries.coeff n (PowerSeries.logOf (1 - W))) =
      ∑ ell ∈ Finset.Icc 1 n,
        (1 / (ell : ℚ)) *
          PowerSeries.coeff n ((fussCatalanSeriesOver ℚ K - 1) ^ ell) *
            PowerSeries.coeff (m + ell) ((cycleFussSlope K)⁻¹ ^ ell) := by
    calc
      -PowerSeries.coeff (m + n)
          (PowerSeries.coeff n (PowerSeries.logOf (1 - W))) =
        PowerSeries.coeff (m + n)
          (PowerSeries.coeff n (-PowerSeries.logOf (1 - W))) := by simp
      _ = PowerSeries.coeff (m + n)
          (PowerSeries.coeff n
            (PowerSeries.mk (fun q =>
              ∑ ell ∈ Finset.Icc 1 q,
                algebraMap ℚ (PowerSeries ℚ) (1 / (ell : ℚ)) *
                  PowerSeries.coeff q (W ^ ell)))) := by rw [hseries]
      _ = ∑ ell ∈ Finset.Icc 1 n,
          PowerSeries.coeff (m + n)
            (algebraMap ℚ (PowerSeries ℚ) (1 / (ell : ℚ)) *
              PowerSeries.coeff n (W ^ ell)) := by simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro ell hell
        have hle : ell ≤ n := (Finset.mem_Icc.mp hell).2
        rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul,
          Algebra.algebraMap_self_apply,
          cycleRescaledDefect_power_mixedCoeff K n m ell hle]
        ring
  rw [hbase, hlog]
  linear_combination -hfinite

/-- A shifted inverse Fuss power follows from the same Lagrange identity as
the diagonal cycle, with the inverse power of `1 + X` as test series. -/
theorem coeff_fussCatalanSeriesOver_inv_pow_shift_closed
    (K n ell : ℕ) (hn : 0 < n) (hell : 0 < ell) :
    coeff (n + ell)
        ((fussCatalanSeriesOver ℚ K)⁻¹ ^ ((K + 1) * ell)) =
      -(ell : ℚ) / (n : ℚ) *
        (Nat.choose ((K + 1) * n) (n + ell) : ℚ) := by
  let F := cycleTreeSeries K
  let T := F - 1
  let A : PowerSeries ℚ := 1 + X
  let q := (K + 1) * ell
  let m := n + ell
  let d := (K + 1) * n - 1
  have hF : constantCoeff F = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [F, cycleTreeSeries]
  have hA : constantCoeff A ≠ 0 := by simp [A]
  have hs : HasSubst T := HasSubst.of_constantCoeff_zero' (by simp [T, hF])
  let φ := PowerSeries.substAlgHom (R := ℚ) hs
  have hφ : φ A = F := by
    change φ (1 + X) = F
    rw [map_add, map_one]
    change 1 + PowerSeries.substAlgHom (R := ℚ) hs X = F
    rw [PowerSeries.substAlgHom_X]
    simp [T]
  have hφinv : φ A⁻¹ = F⁻¹ := by
    apply (eq_inv_iff_mul_eq_one (hF.trans_ne one_ne_zero)).2
    rw [← hφ, ← map_mul, PowerSeries.inv_mul_cancel A hA, map_one]
  have hsub : (A⁻¹ ^ q).subst T = F⁻¹ ^ q := by
    rw [← PowerSeries.coe_substAlgHom (R := ℚ) hs]
    change φ (A⁻¹ ^ q) = _
    rw [map_pow, hφinv]
  have hK := Nat.succ_pos K
  have hm : 0 < m := by dsimp [m]; omega
  have hq : 0 < q := Nat.mul_pos hK hell
  have hnd : d + 1 = (K + 1) * n := by
    exact Nat.sub_add_cancel (Nat.mul_pos hK hn)
  have hpow : (K + 1) * m = (q + 1) + d := by
    dsimp [m, q]
    rw [Nat.mul_add]
    omega
  have hD : PowerSeries.derivative ℚ A = 1 := by simp [A]
  have hderiv : (PowerSeries.derivative ℚ (A⁻¹ ^ q)) * A ^ ((K + 1) * m) =
      PowerSeries.C (-(q : ℚ)) * A ^ d := by
    have hi : A⁻¹ ^ (q - 1) * A⁻¹ ^ 2 = A⁻¹ ^ (q + 1) := by
      rw [← pow_add, show q - 1 + 2 = q + 1 by omega]
    calc
      _ = C (-(q : ℚ)) * (A⁻¹ ^ (q - 1) * A⁻¹ ^ 2) *
          (A ^ (q + 1) * A ^ d) := by
        rw [PowerSeries.derivative_pow, PowerSeries.derivative_inv', hD, mul_one,
          hpow, pow_add]
        simp only [map_neg, map_natCast]
        ring
      _ = C (-(q : ℚ)) * ((A⁻¹ * A) ^ (q + 1)) * A ^ d := by
        rw [hi, mul_pow]
        ring
      _ = _ := by rw [PowerSeries.inv_mul_cancel A hA, one_pow, mul_one]
  have hbin : coeff (m - 1) (A ^ d) = (d.choose (m - 1) : ℚ) := by
    change coeff (m - 1) ((1 + X : PowerSeries ℚ) ^ d) = _
    rw [← PowerSeries.binomialSeries_nat (R := ℚ) (A := ℚ) d,
      PowerSeries.binomialSeries_coeff]
    simp [Ring.choose_natCast]
  have h := lagrange_cycleTreeSeries K m (A⁻¹ ^ q) hm
  change (m : ℚ) * coeff m ((A⁻¹ ^ q).subst T) = _ at h
  rw [hsub, hderiv, coeff_C_mul, hbin] at h
  have hm' : m - 1 + 1 = m := by omega
  have hchoose : (((K + 1) * n : ℕ) : ℚ) * (d.choose (m - 1) : ℚ) =
      (((K + 1) * n).choose m : ℚ) * (m : ℚ) := by
    exact_mod_cast (by simpa only [hnd, hm'] using
      Nat.add_one_mul_choose_eq d (m - 1))
  push_cast at hchoose
  have hnq : (n : ℚ) ≠ 0 := by positivity
  have hmq : (m : ℚ) ≠ 0 := by positivity
  change coeff m (F⁻¹ ^ q) = -(ell : ℚ) / (n : ℚ) *
      (((K + 1) * n).choose m : ℚ)
  calc
    _ = ((m : ℚ) * coeff m (F⁻¹ ^ q)) / (m : ℚ) := by field_simp
    _ = -(q : ℚ) * (d.choose (m - 1) : ℚ) / (m : ℚ) := by rw [h]
    _ = _ := by
      rw [div_mul_eq_mul_div]
      apply (div_eq_div_iff hmq hnq).2
      dsimp [q]
      push_cast
      linear_combination (-(ell : ℚ)) * hchoose


/-- The exact mixed coefficient of the negative chain-determinant logarithm.
The summation range `1..n` is finite and the second binomial coefficient
automatically vanishes beyond `K*m`. -/
theorem cycleDeterminant_mixedCoeff_binomial (K n m : ℕ)
    (hn : 0 < n) (hm : 0 < m) :
    bivariateCoeff n m (-PowerSeries.logOf (cycleBivariateDeterminant K)) =
      ∑ ell ∈ Finset.Icc 1 n,
        (ell : ℚ) / ((n : ℚ) * (m : ℚ)) *
          (Nat.choose ((K + 1) * n) (n - ell) : ℚ) *
            (Nat.choose ((K + 1) * m) (m + ell) : ℚ) := by
  rw [cycleMixedCoeff_negLogDeterminant_eq_normalized K n m hm,
    cycleNormalized_mixedLog_finite K n m hm,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro ell hell
  have hellpos : 0 < ell := (Finset.mem_Icc.mp hell).1
  have hellle : ell ≤ n := (Finset.mem_Icc.mp hell).2
  have hpos := cycleFussPositivePower_coeff K n ell hn hellpos hellle
  have hneg := coeff_fussCatalanSeriesOver_inv_pow_shift_closed
    K m ell hm hellpos
  rw [cycleFussSlope_inv_pow K ell, hpos, hneg]
  have hellq : (ell : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hellpos)
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  field_simp [hellq, hnq, hmq]

/-- Terms beyond the manuscript's explicit support cutoff vanish because
the second binomial coefficient has lower index above its upper index. -/
theorem cycleBinomial_sum_cutoff (K n m : ℕ) :
    (∑ ell ∈ Finset.Icc 1 n,
      (ell : ℚ) *
        (Nat.choose ((K + 1) * n) (n - ell) : ℚ) *
          (Nat.choose ((K + 1) * m) (m + ell) : ℚ)) =
      ∑ ell ∈ Finset.Icc 1 (min n (K * m)),
        (ell : ℚ) *
          (Nat.choose ((K + 1) * n) (n - ell) : ℚ) *
            (Nat.choose ((K + 1) * m) (m + ell) : ℚ) := by
  have hsubset : Finset.Icc 1 (min n (K * m)) ⊆ Finset.Icc 1 n :=
    Finset.Icc_subset_Icc_right (Nat.min_le_left n (K * m))
  symm
  apply Finset.sum_subset hsubset
  intro ell helllarge hellsmall
  have hupper : K * m < ell := by
    have hnot : ¬ ell ≤ min n (K * m) := by
      intro h
      exact hellsmall (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp helllarge).1, h⟩)
    have hn : ell ≤ n := (Finset.mem_Icc.mp helllarge).2
    omega
  have hchoose : (K + 1) * m < m + ell := by
    calc
      (K + 1) * m = m + K * m := by ring
      _ < m + ell := Nat.add_lt_add_left hupper m
  rw [Nat.choose_eq_zero_of_lt hchoose]
  ring

/-- The manuscript's exact two-face binomial sum is the mixed coefficient
of the genuine chain determinant with the prescribed normalization `2nm`.
The interpretation of the factor two as distinct literal Wick matchings is
a separate combinatorial obligation. -/
theorem twoFaceCycleCoefficient_eq_determinant_log (K n m : ℕ)
    (hn : 0 < n) (hm : 0 < m) :
    twoFaceCycleCoefficient K n m =
      2 * (n : ℚ) * (m : ℚ) *
        bivariateCoeff n m (-PowerSeries.logOf (cycleBivariateDeterminant K)) := by
  rw [cycleDeterminant_mixedCoeff_binomial K n m hn hm]
  unfold twoFaceCycleCoefficient
  have hcut := cycleBinomial_sum_cutoff K n m
  rw [← hcut]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ell hell
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  field_simp [hnq, hmq]

end

end GinibreProducts
