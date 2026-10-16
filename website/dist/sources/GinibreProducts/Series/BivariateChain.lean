import GinibreProducts.Series.ChainMatrix
import GinibreProducts.Series.FussCatalan
import GinibreProducts.Series.FussCoefficients
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic

/-!
# Independent variables and the positive chain split

The two-variable ring is an iterated formal power-series ring. The outer
variable is `u` and the inner variable is `v`. Divided differences are defined
by coefficients, so none of the constructions divides by `u-v`.
-/

namespace GinibreProducts

noncomputable section

abbrev BivariateSeries (R : Type*) [Semiring R] := PowerSeries (PowerSeries R)

variable {R : Type*}

def bivariateU [Semiring R] : BivariateSeries R := PowerSeries.X

def bivariateV [Semiring R] : BivariateSeries R := PowerSeries.C PowerSeries.X

def bivariateUMap [Semiring R] : PowerSeries R →+* BivariateSeries R :=
  PowerSeries.map (PowerSeries.C : R →+* PowerSeries R)

def bivariateVMap [Semiring R] : PowerSeries R →+* BivariateSeries R := PowerSeries.C

@[simp] theorem bivariateUMap_mul [Semiring R] (A B : PowerSeries R) :
    bivariateUMap (A * B) = bivariateUMap A * bivariateUMap B :=
  (bivariateUMap (R := R)).map_mul A B

@[simp] theorem bivariateVMap_mul [Semiring R] (A B : PowerSeries R) :
    bivariateVMap (A * B) = bivariateVMap A * bivariateVMap B :=
  (bivariateVMap (R := R)).map_mul A B

@[simp] theorem bivariateUMap_pow [Semiring R] (A : PowerSeries R) (n : ℕ) :
    bivariateUMap (A ^ n) = bivariateUMap A ^ n :=
  map_pow (bivariateUMap (R := R)) A n

@[simp] theorem bivariateVMap_pow [Semiring R] (A : PowerSeries R) (n : ℕ) :
    bivariateVMap (A ^ n) = bivariateVMap A ^ n :=
  map_pow (bivariateVMap (R := R)) A n

@[simp] theorem constantCoeff_bivariateUMap [Semiring R] (A : PowerSeries R) :
    PowerSeries.constantCoeff (bivariateUMap A) = PowerSeries.C (PowerSeries.constantCoeff A) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  change PowerSeries.coeff 0 (PowerSeries.map (PowerSeries.C : R →+* PowerSeries R) A) = _
  rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]

@[simp] theorem constantCoeff_map_C_bivariate [Semiring R] (A : PowerSeries R) :
    PowerSeries.constantCoeff (PowerSeries.map (PowerSeries.C : R →+* PowerSeries R) A) =
      PowerSeries.C (PowerSeries.constantCoeff A) := constantCoeff_bivariateUMap A

def bivariateCoeff [Semiring R] (i j : ℕ) (A : BivariateSeries R) : R :=
  PowerSeries.coeff j (PowerSeries.coeff i A)

/-- Coefficient definition of a divided difference: the `(i,j)` coefficient is
the coefficient of degree `i+j+1` of the original series. -/
def bivariateDividedDifference [Semiring R] (A : PowerSeries R) : BivariateSeries R :=
  PowerSeries.mk fun i => PowerSeries.mk fun j => PowerSeries.coeff (i + j + 1) A

@[simp] theorem bivariateCoeff_dividedDifference [Semiring R]
    (A : PowerSeries R) (i j : ℕ) :
    bivariateCoeff i j (bivariateDividedDifference A) = PowerSeries.coeff (i + j + 1) A := by
  simp [bivariateCoeff, bivariateDividedDifference]

@[simp] theorem bivariateUMap_X [Semiring R] :
    bivariateUMap (PowerSeries.X : PowerSeries R) = bivariateU := by
  simp [bivariateUMap, bivariateU]

@[simp] theorem bivariateVMap_X [Semiring R] :
    bivariateVMap (PowerSeries.X : PowerSeries R) = bivariateV := rfl

/-- Polynomial divided-difference identity, valid even over rings with zero
divisors. -/
theorem bivariateDividedDifference_identity [CommRing R] (A : PowerSeries R) :
    (bivariateU - bivariateV) * bivariateDividedDifference A =
      bivariateUMap A - bivariateVMap A := by
  apply PowerSeries.ext
  intro i
  apply PowerSeries.ext
  intro j
  cases i <;> cases j <;>
    simp [sub_mul, bivariateU, bivariateV, bivariateDividedDifference,
      bivariateUMap, bivariateVMap, PowerSeries.coeff_C,
      constantCoeff_map_C_bivariate,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem bivariateU_sub_V_ne_zero [CommRing R] [Nontrivial R] :
    (bivariateU (R := R) - bivariateV) ≠ 0 := by
  intro h
  have he := congrArg (bivariateCoeff 1 0) h
  simp [bivariateCoeff, bivariateU, bivariateV] at he

section Domain

variable [CommRing R] [IsDomain R]

/-- Multiplication by `z` separates the regular term of a divided difference. -/
theorem bivariateDividedDifference_X_mul (A : PowerSeries R) :
    bivariateDividedDifference (PowerSeries.X * A) =
      bivariateUMap A + bivariateV * bivariateDividedDifference A := by
  apply mul_left_cancel₀ (bivariateU_sub_V_ne_zero (R := R))
  rw [bivariateDividedDifference_identity]
  simp only [bivariateUMap_mul, bivariateVMap_mul, bivariateUMap_X, bivariateVMap_X]
  have h := bivariateDividedDifference_identity A
  linear_combination -bivariateV * h

/-- The finite power divided difference is the polynomial `thetaLower`. -/
theorem bivariateDividedDifference_pow (A : PowerSeries R) (r : ℕ) :
    bivariateDividedDifference (A ^ r) =
      thetaLower r (bivariateUMap A) (bivariateVMap A) * bivariateDividedDifference A := by
  apply mul_left_cancel₀ (bivariateU_sub_V_ne_zero (R := R))
  rw [bivariateDividedDifference_identity]
  simp only [bivariateUMap_pow, bivariateVMap_pow]
  have h := bivariateDividedDifference_identity A
  have ht := sub_mul_thetaLower (bivariateUMap A) (bivariateVMap A) r
  linear_combination -ht - thetaLower r (bivariateUMap A) (bivariateVMap A) * h

end Domain

/-- The canonical Fuss--Catalan series in the first variable. -/
def bivariateFussLeft [Semiring R] (K : ℕ) : BivariateSeries R :=
  bivariateUMap (fussCatalanSeriesOver R K)

/-- The canonical Fuss--Catalan series in the second variable. -/
def bivariateFussRight [Semiring R] (K : ℕ) : BivariateSeries R :=
  bivariateVMap (fussCatalanSeriesOver R K)

@[simp] theorem constantCoeff_bivariateU [Semiring R] :
    PowerSeries.constantCoeff (bivariateU (R := R)) = 0 := by
  simp [bivariateU]

theorem fussCatalanSeriesOver_tree [CommRing R] (K : ℕ) :
    PowerSeries.X * fussCatalanSeriesOver R K ^ (K + 1) = fussCatalanSeriesOver R K - 1 := by
  have h := fussCatalanSeriesOver_equation R K
  linear_combination -h

theorem bivariateFussLeft_tree [CommRing R] (K : ℕ) :
    bivariateU * bivariateFussLeft (R := R) K ^ (K + 1) = bivariateFussLeft K - 1 := by
  have h := congrArg (bivariateUMap (R := R)) (fussCatalanSeriesOver_tree (R := R) K)
  simpa only [map_mul, map_pow, map_sub, map_one, bivariateUMap_X, bivariateFussLeft] using h

theorem bivariateFussRight_tree [CommRing R] (K : ℕ) :
    bivariateV * bivariateFussRight (R := R) K ^ (K + 1) = bivariateFussRight K - 1 := by
  have h := congrArg (bivariateVMap (R := R)) (fussCatalanSeriesOver_tree (R := R) K)
  simpa only [map_mul, map_pow, map_sub, map_one, bivariateVMap_X, bivariateFussRight] using h

@[simp] theorem constantCoeff_fussCatalanSeriesOver [Semiring R] (K : ℕ) :
    PowerSeries.constantCoeff (fussCatalanSeriesOver R K) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_fussCatalanSeriesOver]
  simp

@[simp] theorem coeff_one_fussCatalanSeriesOver [CommRing R] (K : ℕ) :
    PowerSeries.coeff 1 (fussCatalanSeriesOver R K) = 1 := by
  have h := congrArg (PowerSeries.coeff 1) (fussCatalanSeriesOver_equation R K)
  simpa using h

@[simp] theorem fussCatalanCoefficient_degree_one (K : ℕ) : fussCatalanCoefficient K 1 = 1 := by
  rw [show 1 = 0 + 1 from rfl, fussCatalanCoefficient_succ]
  simp

theorem bivariateFuss_sub_ne_zero [CommRing R] [Nontrivial R] (K : ℕ) :
    bivariateFussLeft (R := R) K - bivariateFussRight K ≠ 0 := by
  intro h
  have he := congrArg (bivariateCoeff 1 0) h
  simp [bivariateCoeff, bivariateFussLeft, bivariateFussRight,
    bivariateUMap, bivariateVMap] at he

@[simp] theorem constantCoeff_bivariateFussLeft [Semiring R] (K : ℕ) :
    PowerSeries.constantCoeff (bivariateFussLeft (R := R) K) = 1 := by
  simp only [bivariateFussLeft, constantCoeff_bivariateUMap,
    constantCoeff_fussCatalanSeriesOver, map_one]

/-- The tail-continuant identity used to simplify the Green formula. -/
theorem chainContinuant_tail_difference {S : Type*} [CommRing S]
    (K r : ℕ) (f g u v : S) (hr : r ≤ K)
    (hf : u * f ^ (K + 1) = f - 1) (hg : v * g ^ (K + 1) = g - 1) :
    (f - g) * ((f * g) ^ r * chainContinuant (K - r) f g) =
      f ^ (K + 1) * g ^ (K + 1) * (u * f ^ r - v * g ^ r) := by
  have he : r + (K - r + 1) = K + 1 := by omega
  have hfp : f ^ r * f ^ (K - r + 1) = f ^ (K + 1) := by rw [← pow_add, he]
  have hgp : g ^ r * g ^ (K - r + 1) = g ^ (K + 1) := by rw [← pow_add, he]
  calc
    (f - g) * ((f * g) ^ r * chainContinuant (K - r) f g) =
        (f * g) ^ r * ((f - g) * chainContinuant (K - r) f g) := by ring
    _ = (f * g) ^ r *
        (f ^ (K - r + 1) * (1 - g) + g ^ (K - r + 1) * (f - 1)) := by
      rw [sub_mul_chainContinuant]
    _ = (f ^ r * f ^ (K - r + 1)) * g ^ r * (1 - g) +
        (g ^ r * g ^ (K - r + 1)) * f ^ r * (f - 1) := by rw [mul_pow]; ring
    _ = f ^ (K + 1) * g ^ r * (1 - g) +
        g ^ (K + 1) * f ^ r * (f - 1) := by rw [hfp, hgp]
    _ = _ := by
      linear_combination -(g ^ (K + 1) * f ^ r) * hf + (f ^ (K + 1) * g ^ r) * hg

section Domain

variable [CommRing R] [IsDomain R]

theorem bivariateFussDividedPower_continuant (K r : ℕ) (hr : r ≤ K) :
    chainContinuant K (bivariateFussLeft (R := R) K) (bivariateFussRight K) *
      bivariateDividedDifference (PowerSeries.X * fussCatalanSeriesOver R K ^ r) =
        (bivariateFussLeft K * bivariateFussRight K) ^ r *
          chainContinuant (K - r) (bivariateFussLeft K) (bivariateFussRight K) := by
  let f := bivariateFussLeft (R := R) K
  let g := bivariateFussRight (R := R) K
  let d := bivariateDividedDifference (PowerSeries.X * fussCatalanSeriesOver R K ^ r)
  have hf := bivariateFussLeft_tree (R := R) K
  have hg := bivariateFussRight_tree (R := R) K
  have hd : (bivariateU - bivariateV) * d = bivariateU * f ^ r - bivariateV * g ^ r := by
    have hu : bivariateUMap (PowerSeries.X * fussCatalanSeriesOver R K ^ r) =
        bivariateU * f ^ r := by
      calc
        _ = bivariateUMap (PowerSeries.X : PowerSeries R) *
            bivariateUMap (fussCatalanSeriesOver R K ^ r) :=
          (bivariateUMap (R := R)).map_mul _ _
        _ = _ := by
          rw [bivariateUMap_X, bivariateUMap_pow]
          rfl
    have hv : bivariateVMap (PowerSeries.X * fussCatalanSeriesOver R K ^ r) =
        bivariateV * g ^ r := by
      calc
        _ = bivariateVMap (PowerSeries.X : PowerSeries R) *
            bivariateVMap (fussCatalanSeriesOver R K ^ r) :=
          (bivariateVMap (R := R)).map_mul _ _
        _ = _ := by
          rw [bivariateVMap_X, bivariateVMap_pow]
          rfl
    exact (bivariateDividedDifference_identity
      (PowerSeries.X * fussCatalanSeriesOver R K ^ r)).trans (congrArg₂ (· - ·) hu hv)
  have hc := sub_mul_chainContinuant_of_tree_equation f g K bivariateU bivariateV hf hg
  have ht := chainContinuant_tail_difference K r f g bivariateU bivariateV hr hf hg
  apply mul_left_cancel₀ (bivariateFuss_sub_ne_zero (R := R) K)
  change (f - g) * (chainContinuant K f g * d) =
    (f - g) * ((f * g) ^ r * chainContinuant (K - r) f g)
  calc
    (f - g) * (chainContinuant K f g * d) =
        ((f - g) * chainContinuant K f g) * d := by ring
    _ = f ^ (K + 1) * g ^ (K + 1) * ((bivariateU - bivariateV) * d) := by rw [hc]; ring
    _ = f ^ (K + 1) * g ^ (K + 1) * (bivariateU * f ^ r - bivariateV * g ^ r) := by rw [hd]
    _ = _ := ht.symm

theorem bivariateFussDividedPower_cofactor (K r : ℕ) (hr : r ≤ K) :
    bivariateDividedDifference (PowerSeries.X * fussCatalanSeriesOver R K ^ r) =
      (bivariateFussLeft K * bivariateFussRight K) ^ r *
        chainContinuant (K - r) (bivariateFussLeft K) (bivariateFussRight K) *
          chainFormalContinuantInverse K (bivariateFussLeft K) (bivariateFussRight K) := by
  let C := chainContinuant K (bivariateFussLeft (R := R) K) (bivariateFussRight K)
  let I := chainFormalContinuantInverse K (bivariateFussLeft (R := R) K) (bivariateFussRight K)
  have hc : PowerSeries.constantCoeff C = 1 :=
    chainContinuant_map_eq_one_of_left (bivariateFussLeft (R := R) K)
      (bivariateFussRight (R := R) K) K
      (PowerSeries.constantCoeff : BivariateSeries R →+* PowerSeries R)
      (constantCoeff_bivariateFussLeft K)
  have hi : I * C = 1 := PowerSeries.invOfUnit_mul C (1 : (PowerSeries R)ˣ) hc
  have hd := bivariateFussDividedPower_continuant (R := R) K r hr
  calc
    bivariateDividedDifference (PowerSeries.X * fussCatalanSeriesOver R K ^ r) =
        I * (C * bivariateDividedDifference (PowerSeries.X * fussCatalanSeriesOver R K ^ r)) := by
      rw [← mul_assoc, hi, one_mul]
    _ = _ := by rw [hd]; ring

end Domain

/-- The canonical two-variable block chain. Its definition is the finite
coefficientwise geometric construction in `ChainMatrix`. -/
def bivariateFussChain [CommRing R] (K : ℕ) :
    Matrix (Fin K) (Fin K) (BivariateSeries R) :=
  chainFormalMatrix K (bivariateFussLeft K) (bivariateFussRight K) bivariateU bivariateV

theorem bivariateFussChain_cofactor [CommRing R] (K : ℕ) (a b : Fin K) :
    bivariateFussChain (R := R) K a b =
      (bivariateU * bivariateV) * (bivariateFussLeft K * bivariateFussRight K) ^
        (max a.val b.val + 1) *
        thetaLower (min a.val b.val + 1) (bivariateFussLeft K) (bivariateFussRight K) *
          chainContinuant (K - max a.val b.val - 1) (bivariateFussLeft K) (bivariateFussRight K) *
            chainFormalContinuantInverse K (bivariateFussLeft K) (bivariateFussRight K) := by
  exact chainFormalMatrix_entry (A := PowerSeries R) K
    (bivariateFussLeft (R := R) K) (bivariateFussRight (R := R) K)
    (bivariateU (R := R)) (bivariateV (R := R)) (constantCoeff_bivariateU (R := R))
    (bivariateFussLeft_tree (R := R) K) (bivariateFussRight_tree (R := R) K) a b

/-- The manuscript's chain entry formula, with its quotient replaced by the
coefficientwise divided difference that also defines the diagonal value. -/
theorem bivariateFussChain_entry [CommRing R] [IsDomain R] (K : ℕ) (a b : Fin K) :
    bivariateFussChain (R := R) K a b =
      (bivariateU * bivariateV) *
        thetaLower (min a.val b.val + 1) (bivariateFussLeft K) (bivariateFussRight K) *
          bivariateDividedDifference
            (PowerSeries.X * fussCatalanSeriesOver R K ^ (max a.val b.val + 1)) := by
  have hr : max a.val b.val + 1 ≤ K := by omega
  rw [bivariateFussChain_cofactor, bivariateFussDividedPower_cofactor K _ hr,
    show K - max a.val b.val - 1 = K - (max a.val b.val + 1) by omega]
  ring

@[simp] theorem bivariateFussChain_one [CommRing R] [IsDomain R] :
    bivariateFussChain (R := R) 1 0 0 = (bivariateU * bivariateV) *
      bivariateDividedDifference (PowerSeries.X * fussCatalanSeriesOver R 1) := by
  rw [bivariateFussChain_entry]
  simp

/-- The one-variable series whose coefficients form the singular chain scale. -/
def fussCatalanBSeries [Semiring R] (K : ℕ) : PowerSeries R :=
  PowerSeries.X * fussCatalanSeriesOver R K ^ K

def fussCatalanBCoefficient [Semiring R] (K m : ℕ) : R :=
  PowerSeries.coeff m (fussCatalanBSeries K)

@[simp] theorem fussCatalanBCoefficient_zero [Semiring R] (K : ℕ) :
    fussCatalanBCoefficient (R := R) K 0 = 0 := by
  simp [fussCatalanBCoefficient, fussCatalanBSeries, PowerSeries.coeff_zero_X_mul]

theorem fussCatalanBCoefficient_succ [Semiring R] (K m : ℕ) :
    fussCatalanBCoefficient (R := R) K (m + 1) =
      PowerSeries.coeff m (fussCatalanSeriesOver R K ^ K) := by
  simp [fussCatalanBCoefficient, fussCatalanBSeries]

/-- The exact singular coefficient formula used by the uniform coefficient
estimates. The subtraction in the denominator is natural-number subtraction. -/
theorem fussCatalanBCoefficient_closed [Field R] [CharZero R]
    (K m : ℕ) (hK : 0 < K) (hm : 0 < m) :
    fussCatalanBCoefficient (R := R) K m =
      (K : R) / (((K : R) + 1) * (((K + 1) * m - 1 : ℕ) : R)) *
        (Nat.choose ((K + 1) * m) m : R) := by
  cases m with
  | zero => omega
  | succ n =>
    have he : ((K + 1) * n + K) + 1 = (K + 1) * (n + 1) := by ring
    have hd : (K + 1) * (n + 1) - 1 = (K + 1) * n + K := by
      rw [← he, Nat.add_sub_cancel]
    have hchoose := Nat.choose_mul_right (m := K + 1) (n := n + 1) (by omega)
    rw [hd, Nat.add_sub_cancel] at hchoose
    have hc : (Nat.choose ((K + 1) * (n + 1)) (n + 1) : R) =
        ((K : R) + 1) * (Nat.choose ((K + 1) * n + K) n : R) := by
      exact_mod_cast hchoose
    have hdpos : 0 < (K + 1) * n + K := lt_of_lt_of_le hK (Nat.le_add_left _ _)
    have hd₀ : (((K + 1) * n + K : ℕ) : R) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdpos)
    have hk₀ : (K : R) + 1 ≠ 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K) : ((K + 1 : ℕ) : R) ≠ 0)
    rw [fussCatalanBCoefficient_succ,
      coeff_fussCatalanSeriesOver_pow_closed R K n K hK, hd, hc]
    field_simp [hd₀, hk₀]

/-- The singular divided difference is defined coefficientwise and has
nonnegative coefficients whenever the original Fuss series does. -/
def bivariateFussPsi [Semiring R] (K : ℕ) : BivariateSeries R :=
  bivariateV * bivariateDividedDifference (fussCatalanBSeries K)

theorem bivariateFussPsi_coeff [Semiring R] (K x y : ℕ) :
    bivariateCoeff x y (bivariateFussPsi (R := R) K) =
      if y = 0 then 0 else fussCatalanBCoefficient K (x + y) := by
  cases y with
  | zero => simp [bivariateCoeff, bivariateFussPsi, bivariateV]
  | succ y =>
    simp [bivariateCoeff, bivariateFussPsi, bivariateV, bivariateDividedDifference,
      fussCatalanBCoefficient, Nat.add_assoc]

section Domain

variable [CommRing R] [IsDomain R]

/-- Polynomial identity behind the positive split. The factor `fg` is never
inverted, and the divided difference is not treated as a quotient by a unit. -/
theorem bivariateFussPsi_factor (K : ℕ) :
    (bivariateFussLeft (R := R) K * bivariateFussRight K) * bivariateFussPsi K =
      bivariateV * bivariateDividedDifference (fussCatalanSeriesOver R K) := by
  let f := bivariateFussLeft (R := R) K
  let g := bivariateFussRight (R := R) K
  have hd : f * g * bivariateDividedDifference (fussCatalanBSeries K) =
      bivariateDividedDifference (fussCatalanSeriesOver R K) := by
    apply mul_left_cancel₀ (bivariateU_sub_V_ne_zero (R := R))
    have hB : (bivariateU - bivariateV) * bivariateDividedDifference (fussCatalanBSeries K) =
        bivariateU * f ^ K - bivariateV * g ^ K := by
      simpa only [fussCatalanBSeries, bivariateUMap_mul, bivariateVMap_mul,
        bivariateUMap_pow, bivariateVMap_pow, bivariateUMap_X, bivariateVMap_X,
        f, g, bivariateFussLeft, bivariateFussRight] using
        bivariateDividedDifference_identity (fussCatalanBSeries (R := R) K)
    have hF := bivariateDividedDifference_identity (fussCatalanSeriesOver R K)
    have hf := bivariateFussLeft_tree (R := R) K
    have hg := bivariateFussRight_tree (R := R) K
    change (bivariateU - bivariateV) * bivariateDividedDifference (fussCatalanSeriesOver R K) = f - g at hF
    change bivariateU * f ^ (K + 1) = f - 1 at hf
    change bivariateV * g ^ (K + 1) = g - 1 at hg
    rw [pow_succ] at hf hg
    linear_combination f * g * hB - hF + g * hf - f * hg
  change f * g * (bivariateV * bivariateDividedDifference (fussCatalanBSeries K)) = _
  calc
    f * g * (bivariateV * bivariateDividedDifference (fussCatalanBSeries K)) =
        bivariateV * (f * g * bivariateDividedDifference (fussCatalanBSeries K)) := by ring
    _ = _ := by rw [hd]

def bivariateFussRegular (K : ℕ) (a b : Fin K) : BivariateSeries R :=
  (bivariateU * bivariateV) * bivariateFussLeft K ^ (max a.val b.val + 1) *
    thetaLower (min a.val b.val + 1) (bivariateFussLeft K) (bivariateFussRight K)

def bivariateFussMultiplier (K : ℕ) (a b : Fin K) : BivariateSeries R :=
  (bivariateU * bivariateV) * (bivariateFussLeft K * bivariateFussRight K) *
    thetaLower (min a.val b.val + 1) (bivariateFussLeft K) (bivariateFussRight K) *
      thetaLower (max a.val b.val + 1) (bivariateFussLeft K) (bivariateFussRight K)

/-- The positive chain-kernel decomposition, for the actual coefficientwise
formal chain and the actual independent Fuss--Catalan variables. -/
theorem bivariateFussChain_split (K : ℕ) (a b : Fin K) :
    bivariateFussChain (R := R) K a b =
      bivariateFussRegular K a b + bivariateFussMultiplier K a b * bivariateFussPsi K := by
  rw [bivariateFussChain_entry, bivariateDividedDifference_X_mul,
    bivariateDividedDifference_pow]
  simp only [map_pow]
  change (bivariateU * bivariateV) *
      thetaLower (min a.val b.val + 1) (bivariateFussLeft K) (bivariateFussRight K) *
        (bivariateFussLeft K ^ (max a.val b.val + 1) + bivariateV *
          (thetaLower (max a.val b.val + 1) (bivariateFussLeft K) (bivariateFussRight K) *
            bivariateDividedDifference (fussCatalanSeriesOver R K))) = _
  unfold bivariateFussRegular bivariateFussMultiplier
  have h := bivariateFussPsi_factor (R := R) K
  linear_combination -((bivariateU * bivariateV) *
    thetaLower (min a.val b.val + 1) (bivariateFussLeft K) (bivariateFussRight K) *
      thetaLower (max a.val b.val + 1) (bivariateFussLeft K) (bivariateFussRight K)) * h

end Domain

section CriticalPolynomials

variable [CommRing R]

/-- The endpoint mass uses the manuscript's one-based color distance. -/
def chainEndpointMass (ρ τ : R) (a : ℕ) : R := ρ * (a : R) * τ ^ a

/-- Critical specialization of the finite singular multiplier. -/
theorem chainMultiplier_critical (ρ τ : R) (a b : ℕ) :
    ρ ^ 2 * τ ^ 2 * thetaLower (min a b + 1) τ τ * thetaLower (max a b + 1) τ τ =
      chainEndpointMass ρ τ (a + 1) * chainEndpointMass ρ τ (b + 1) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
    simp only [thetaLower_self, Nat.add_sub_cancel, chainEndpointMass, pow_succ]
    ring
  · rw [min_eq_right hba, max_eq_left hba]
    simp only [thetaLower_self, Nat.add_sub_cancel, chainEndpointMass, pow_succ]
    ring

/-- Critical specialization of the finite regular entry. -/
theorem chainRegular_critical (ρ τ : R) (a b : ℕ) :
    ρ ^ 2 * τ ^ (max a b + 1) * thetaLower (min a b + 1) τ τ =
      ρ ^ 2 * ((min a b + 1 : ℕ) : R) * τ ^ (a + b + 1) := by
  rw [thetaLower_self, Nat.add_sub_cancel]
  have he : (max a b + 1) + min a b = a + b + 1 := by omega
  calc
    ρ ^ 2 * τ ^ (max a b + 1) * (((min a b + 1 : ℕ) : R) * τ ^ min a b) =
        ρ ^ 2 * ((min a b + 1 : ℕ) : R) * (τ ^ (max a b + 1) * τ ^ min a b) := by ring
    _ = _ := by rw [← pow_add, he]

end CriticalPolynomials

section CriticalBounds

/-- Endpoint masses have the uniform bound used for finite color sums. -/
theorem chainEndpointMass_bounds (ρ τ : ℝ) (K a : ℕ)
    (hρ : 0 ≤ ρ) (hτ : 1 ≤ τ) (ha : a ≤ K)
    (hscale : ρ * τ ^ K = 1 / ((K : ℝ) + 1)) :
    0 ≤ chainEndpointMass ρ τ a ∧
      chainEndpointMass ρ τ a ≤ (a : ℝ) / ((K : ℝ) + 1) ∧
        chainEndpointMass ρ τ a ≤ 1 := by
  have hτ₀ : 0 ≤ τ := le_trans zero_le_one hτ
  have hD : 0 < (K : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have hp := pow_le_pow_right₀ hτ ha
  have hm : ρ * τ ^ a ≤ 1 / ((K : ℝ) + 1) :=
    (mul_le_mul_of_nonneg_left hp hρ).trans_eq hscale
  have he : chainEndpointMass ρ τ a ≤ (a : ℝ) / ((K : ℝ) + 1) := by
    calc
      chainEndpointMass ρ τ a = (a : ℝ) * (ρ * τ ^ a) := by unfold chainEndpointMass; ring
      _ ≤ (a : ℝ) * (1 / ((K : ℝ) + 1)) := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
      _ = _ := by ring
  have haD : (a : ℝ) ≤ (K : ℝ) + 1 :=
    (Nat.cast_le.mpr ha).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨mul_nonneg (mul_nonneg hρ (Nat.cast_nonneg _)) (pow_nonneg hτ₀ _), he, ?_⟩
  exact he.trans ((div_le_one hD).2 haD)

/-- The critical value of a regular entry in zero-based distance indices. -/
def chainRegularCriticalValue (ρ τ : ℝ) (a b : ℕ) : ℝ :=
  ρ ^ 2 * ((min a b + 1 : ℕ) : ℝ) * τ ^ (a + b + 1)

theorem chainRegularCriticalValue_bounds (ρ τ : ℝ) (K a b : ℕ)
    (hτ : 1 ≤ τ) (ha : a < K) (hb : b < K)
    (hscale : ρ * τ ^ K = 1 / ((K : ℝ) + 1)) :
    0 ≤ chainRegularCriticalValue ρ τ a b ∧
      chainRegularCriticalValue ρ τ a b ≤ 1 / ((K : ℝ) + 1) := by
  have hτ₀ : 0 ≤ τ := le_trans zero_le_one hτ
  have hD : 0 < (K : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have hm : min a b + 1 ≤ K := by omega
  have hmD : ((min a b + 1 : ℕ) : ℝ) ≤ (K : ℝ) + 1 :=
    (Nat.cast_le.mpr hm).trans (le_add_of_nonneg_right zero_le_one)
  have hp := pow_le_pow_right₀ hτ (show a + b + 1 ≤ K + K by omega)
  constructor
  · exact mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg hτ₀ _)
  · calc
      chainRegularCriticalValue ρ τ a b ≤
          ρ ^ 2 * ((min a b + 1 : ℕ) : ℝ) * τ ^ (K + K) :=
        mul_le_mul_of_nonneg_left hp (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      _ = ((min a b + 1 : ℕ) : ℝ) * (ρ * τ ^ K) ^ 2 := by rw [pow_add]; ring
      _ = ((min a b + 1 : ℕ) : ℝ) * (1 / ((K : ℝ) + 1)) ^ 2 := by rw [hscale]
      _ ≤ ((K : ℝ) + 1) * (1 / ((K : ℝ) + 1)) ^ 2 :=
        mul_le_mul_of_nonneg_right hmD (sq_nonneg _)
      _ = _ := by field_simp [ne_of_gt hD]

theorem chainRegularCriticalValue_row_bound (ρ τ : ℝ) (K : ℕ) (a : Fin K)
    (hτ : 1 ≤ τ) (hscale : ρ * τ ^ K = 1 / ((K : ℝ) + 1)) :
    (∑ b : Fin K, chainRegularCriticalValue ρ τ a.val b.val) ≤ 1 := by
  have hD : 0 < (K : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  calc
    (∑ b : Fin K, chainRegularCriticalValue ρ τ a.val b.val) ≤
        ∑ _b : Fin K, 1 / ((K : ℝ) + 1) :=
      Finset.sum_le_sum fun b hb => (chainRegularCriticalValue_bounds ρ τ K a.val b.val hτ a.isLt b.isLt hscale).2
    _ = (K : ℝ) / ((K : ℝ) + 1) := by simp [div_eq_mul_inv]
    _ ≤ 1 := (div_le_one hD).2 (le_add_of_nonneg_right zero_le_one)

theorem chainRegularCriticalValue_column_bound (ρ τ : ℝ) (K : ℕ) (b : Fin K)
    (hτ : 1 ≤ τ) (hscale : ρ * τ ^ K = 1 / ((K : ℝ) + 1)) :
    (∑ a : Fin K, chainRegularCriticalValue ρ τ a.val b.val) ≤ 1 := by
  have hD : 0 < (K : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  calc
    (∑ a : Fin K, chainRegularCriticalValue ρ τ a.val b.val) ≤
        ∑ _a : Fin K, 1 / ((K : ℝ) + 1) :=
      Finset.sum_le_sum fun a ha => (chainRegularCriticalValue_bounds ρ τ K a.val b.val hτ a.isLt b.isLt hscale).2
    _ = (K : ℝ) / ((K : ℝ) + 1) := by simp [div_eq_mul_inv]
    _ ≤ 1 := (div_le_one hD).2 (le_add_of_nonneg_right zero_le_one)

theorem chainRegularCriticalValue_total_bound (ρ τ : ℝ) (K : ℕ)
    (hτ : 1 ≤ τ) (hscale : ρ * τ ^ K = 1 / ((K : ℝ) + 1)) :
    (∑ a : Fin K, ∑ b : Fin K, chainRegularCriticalValue ρ τ a.val b.val) ≤ K := by
  calc
    (∑ a : Fin K, ∑ b : Fin K, chainRegularCriticalValue ρ τ a.val b.val) ≤
        ∑ _a : Fin K, (1 : ℝ) :=
      Finset.sum_le_sum fun a ha => chainRegularCriticalValue_row_bound ρ τ K a hτ hscale
    _ = _ := by simp

end CriticalBounds

section Ordered

variable [CommRing R] [PartialOrder R] [IsOrderedRing R]

def SeriesCoeffNonnegative (A : PowerSeries R) : Prop :=
  ∀ n, 0 ≤ PowerSeries.coeff n A

def BivariateCoeffNonnegative (A : BivariateSeries R) : Prop :=
  ∀ x y, 0 ≤ bivariateCoeff x y A

theorem SeriesCoeffNonnegative.one : SeriesCoeffNonnegative (1 : PowerSeries R) := by
  intro n
  by_cases hn : n = 0 <;> simp [hn]

theorem SeriesCoeffNonnegative.X : SeriesCoeffNonnegative (PowerSeries.X : PowerSeries R) := by
  intro n
  by_cases hn : n = 1 <;> simp [PowerSeries.coeff_X, hn]

theorem SeriesCoeffNonnegative.mul {A B : PowerSeries R}
    (hA : SeriesCoeffNonnegative A) (hB : SeriesCoeffNonnegative B) :
    SeriesCoeffNonnegative (A * B) := by
  intro n
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun p hp => mul_nonneg (hA p.1) (hB p.2)

theorem SeriesCoeffNonnegative.pow {A : PowerSeries R}
    (hA : SeriesCoeffNonnegative A) (n : ℕ) : SeriesCoeffNonnegative (A ^ n) := by
  induction n with
  | zero => simpa using (SeriesCoeffNonnegative.one (R := R))
  | succ n ih => simpa only [pow_succ] using ih.mul hA

theorem SeriesCoeffNonnegative.fuss (K : ℕ) :
    SeriesCoeffNonnegative (fussCatalanSeriesOver R K) := by
  intro n
  rw [coeff_fussCatalanSeriesOver]
  exact Nat.cast_nonneg _

omit [IsOrderedRing R] in
theorem SeriesCoeffNonnegative.uMap {A : PowerSeries R} (hA : SeriesCoeffNonnegative A) :
    BivariateCoeffNonnegative (bivariateUMap A) := by
  intro x y
  by_cases hy : y = 0
  · simpa [bivariateCoeff, bivariateUMap, hy] using hA x
  · simp [bivariateCoeff, bivariateUMap, PowerSeries.coeff_C, hy]

omit [IsOrderedRing R] in
theorem SeriesCoeffNonnegative.vMap {A : PowerSeries R} (hA : SeriesCoeffNonnegative A) :
    BivariateCoeffNonnegative (bivariateVMap A) := by
  intro x y
  by_cases hx : x = 0
  · simpa [bivariateCoeff, bivariateVMap, hx] using hA y
  · simp [bivariateCoeff, bivariateVMap, PowerSeries.coeff_C, hx]

omit [IsOrderedRing R] in
theorem SeriesCoeffNonnegative.dividedDifference {A : PowerSeries R}
    (hA : SeriesCoeffNonnegative A) : BivariateCoeffNonnegative (bivariateDividedDifference A) := by
  intro x y
  simpa only [bivariateCoeff_dividedDifference] using hA (x + y + 1)

theorem BivariateCoeffNonnegative.one : BivariateCoeffNonnegative (1 : BivariateSeries R) := by
  simpa only [map_one] using (SeriesCoeffNonnegative.one (R := R)).uMap

theorem BivariateCoeffNonnegative.u : BivariateCoeffNonnegative (bivariateU (R := R)) := by
  simpa only [bivariateUMap_X] using (SeriesCoeffNonnegative.X (R := R)).uMap

theorem BivariateCoeffNonnegative.v : BivariateCoeffNonnegative (bivariateV (R := R)) := by
  simpa only [bivariateVMap_X] using (SeriesCoeffNonnegative.X (R := R)).vMap

theorem BivariateCoeffNonnegative.mul {A B : BivariateSeries R}
    (hA : BivariateCoeffNonnegative A) (hB : BivariateCoeffNonnegative B) :
    BivariateCoeffNonnegative (A * B) := by
  intro x y
  simp only [bivariateCoeff, PowerSeries.coeff_mul, map_sum]
  apply Finset.sum_nonneg
  intro p hp
  apply Finset.sum_nonneg
  intro q hq
  exact mul_nonneg (hA p.1 q.1) (hB p.2 q.2)

theorem BivariateCoeffNonnegative.add {A B : BivariateSeries R}
    (hA : BivariateCoeffNonnegative A) (hB : BivariateCoeffNonnegative B) :
    BivariateCoeffNonnegative (A + B) := by
  intro x y
  simpa only [bivariateCoeff, map_add] using add_nonneg (hA x y) (hB x y)

theorem BivariateCoeffNonnegative.pow {A : BivariateSeries R}
    (hA : BivariateCoeffNonnegative A) (n : ℕ) : BivariateCoeffNonnegative (A ^ n) := by
  induction n with
  | zero => simpa using (BivariateCoeffNonnegative.one (R := R))
  | succ n ih => simpa only [pow_succ] using ih.mul hA

theorem BivariateCoeffNonnegative.theta {A B : BivariateSeries R}
    (hA : BivariateCoeffNonnegative A) (hB : BivariateCoeffNonnegative B) (n : ℕ) :
    BivariateCoeffNonnegative (thetaLower n A B) := by
  intro x y
  simp only [thetaLower, bivariateCoeff, map_sum]
  apply Finset.sum_nonneg
  intro j hj
  exact ((hA.pow _).mul (hB.pow _)) x y

theorem bivariateFussPsi_nonnegative (K : ℕ) :
    BivariateCoeffNonnegative (bivariateFussPsi (R := R) K) := by
  exact BivariateCoeffNonnegative.v.mul
    ((SeriesCoeffNonnegative.X.mul ((SeriesCoeffNonnegative.fuss K).pow K)).dividedDifference)

variable [IsDomain R]

omit [IsDomain R] in
theorem bivariateFussRegular_nonnegative (K : ℕ) (a b : Fin K) :
    BivariateCoeffNonnegative (bivariateFussRegular (R := R) K a b) := by
  have hf : BivariateCoeffNonnegative (bivariateFussLeft (R := R) K) :=
    (SeriesCoeffNonnegative.fuss K).uMap
  have hg : BivariateCoeffNonnegative (bivariateFussRight (R := R) K) :=
    (SeriesCoeffNonnegative.fuss K).vMap
  exact ((BivariateCoeffNonnegative.u.mul BivariateCoeffNonnegative.v).mul (hf.pow _)).mul
    (hf.theta hg _)

omit [IsDomain R] in
theorem bivariateFussMultiplier_nonnegative (K : ℕ) (a b : Fin K) :
    BivariateCoeffNonnegative (bivariateFussMultiplier (R := R) K a b) := by
  have hf : BivariateCoeffNonnegative (bivariateFussLeft (R := R) K) :=
    (SeriesCoeffNonnegative.fuss K).uMap
  have hg : BivariateCoeffNonnegative (bivariateFussRight (R := R) K) :=
    (SeriesCoeffNonnegative.fuss K).vMap
  exact (((BivariateCoeffNonnegative.u.mul BivariateCoeffNonnegative.v).mul (hf.mul hg)).mul
    (hf.theta hg _)).mul (hf.theta hg _)

omit [IsDomain R] in
theorem bivariateFussSingular_nonnegative (K : ℕ) (a b : Fin K) :
    BivariateCoeffNonnegative
      (bivariateFussMultiplier (R := R) K a b * bivariateFussPsi K) :=
  (bivariateFussMultiplier_nonnegative K a b).mul (bivariateFussPsi_nonnegative K)

theorem bivariateFussChain_nonnegative (K : ℕ) (a b : Fin K) :
    BivariateCoeffNonnegative (bivariateFussChain (R := R) K a b) := by
  rw [bivariateFussChain_split]
  exact (bivariateFussRegular_nonnegative K a b).add (bivariateFussSingular_nonnegative K a b)

end Ordered

end

end GinibreProducts
