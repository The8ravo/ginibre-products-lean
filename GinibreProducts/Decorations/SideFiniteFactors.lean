import GinibreProducts.Decorations.GraphWeights
import GinibreProducts.Estimates.FussBounds

/-!
# Literal finite factors assigned to one side

The finite end data retain their actual upper color `K - t.val`.  The
corners of each end are the lists in `CornerFactors`, so their exponents
and their critical weights are computed from the same occurrences.

A `SideFiniteData` has two such ends, exactly one retained corner, and one
side of a summand in the genuine finite regular or multiplier expansion.
This is local algebraic data.  A reconstruction theorem must still supply
the assignment, including a bijection between retained corners and sides;
no global ownership statement is asserted here.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations

noncomputable section

open Ribbon.CornerFactors

/-- The literal corner occurrences of an end.  In the increasing case the
actual upper color is `K - t.val`, as in `endChainWeight`. -/
def endChainCorners {K c : ℕ} : EndChainData K c → List Corner
  | .inl i => decreasingEndCorners c i.val
  | .inr x => increasingEndCorners c (K - x.1.val) x.2.val

/-- Terminal lower color of the same end data. -/
def endChainTerminalColor {K c : ℕ} : EndChainData K c → ℕ
  | .inl i => i.val
  | .inr x => x.2.val

@[simp] theorem endChainCorners_decreasing {K c : ℕ} (i : Fin c) :
    endChainCorners (K := K) (.inl i) = decreasingEndCorners c i.val := rfl

@[simp] theorem endChainCorners_increasing {K c : ℕ} (x : IncreasingEndData K c) :
    endChainCorners (.inr x) = increasingEndCorners c (K - x.1.val) x.2.val := rfl

theorem endChainTerminalColor_lt {K c : ℕ} (hc : c ≤ K)
    (e : EndChainData K c) : endChainTerminalColor e < K := by
  cases e with
  | inl i => exact lt_of_lt_of_le i.isLt hc
  | inr x =>
      exact lt_of_lt_of_le x.2.isLt (increasingEndData_upper_bounds x).2

theorem endChainCorners_admissible {K c : ℕ} (hc : c ≤ K)
    (e : EndChainData K c) :
    ∀ q ∈ endChainCorners e, Admissible K q := by
  cases e with
  | inl i => exact decreasingEndCorners_admissible i.isLt hc
  | inr x =>
      exact increasingEndCorners_admissible
        (increasingEndData_upper_bounds x).1 x.2.isLt
        (increasingEndData_upper_bounds x).2

theorem endChain_exposedCount_le {K c : ℕ} (hc : c ≤ K)
    (e : EndChainData K c) :
    exposedCount K (endChainCorners e) ≤ 2 * K := by
  cases e with
  | inl i =>
      rw [endChainCorners_decreasing, decreasingEnd_exposedCount i.isLt]
      omega
  | inr x =>
      have hj := increasingEndData_upper_bounds x
      rw [endChainCorners_increasing,
        increasingEnd_exposedCount hj.1 x.2.isLt hj.2]
      omega

theorem endChain_upperCount_le {K c : ℕ} (e : EndChainData K c) :
    upperCount (endChainCorners e) ≤ 1 := by
  cases e <;> simp [endChainCorners]

/-- The critical end weight is the actual two-side corner product followed
by its genuine endpoint mass.  The endpoint is not another corner. -/
theorem endChainWeight_eq_corner_product {K c : ℕ} (e : EndChainData K c) :
    endChainWeight K c e =
      pieceFactor K (rho K) (rho K) (tau K) (tau K) (endChainCorners e) *
        terminalLowerMass K (endChainTerminalColor e) := by
  cases e <;> rfl

/-- Separating the two sides preserves exactly the factors used by
`EndChainMass`; it does not discard the terminal endpoint multiplier. -/
theorem endChainWeight_eq_side_products {K c : ℕ} (e : EndChainData K c) :
    endChainWeight K c e =
      (sidePieceFactor K (rho K) (tau K) (endChainCorners e) *
        sidePieceFactor K (rho K) (tau K) (endChainCorners e)) *
          terminalLowerMass K (endChainTerminalColor e) := by
  rw [endChainWeight_eq_corner_product, pieceFactor_eq_sidePieceFactors]

theorem retainedCorner_exposed_le {K c : ℕ} (hc : c ≤ K) (a b : Bool) :
    exposed K (retainedCorner c a b) ≤ K + 1 := by
  cases a <;> cases b
  · change c + 1 ≤ K + 1
    omega
  · change 1 ≤ K + 1
    omega
  · change 1 ≤ K + 1
    omega
  · change K - c + 1 ≤ K + 1
    omega

theorem retainedCorner_upperIndicator_le (c : ℕ) (a b : Bool) :
    upperIndicator (retainedCorner c a b) ≤ 1 := by
  cases a <;> cases b <;> simp [retainedCorner, upperIndicator]

/-- A term of the actual finite separated chain expansions.  The finite
indices are precisely the ranges in `bivariateFussRegular_expansion` and
`bivariateFussMultiplier_expansion`, rather than arbitrary exponents. -/
inductive FiniteChainTerm (K : ℕ) where
  | regular (a b : Fin K) (j : Fin (min a.val b.val + 1))
  | multiplier (a b : Fin K)
      (i : Fin (min a.val b.val + 1)) (j : Fin (max a.val b.val + 1))

def finiteChainLeftExponent {K : ℕ} : FiniteChainTerm K → ℕ
  | .regular a b j => (max a.val b.val + 1) + (min a.val b.val - j.val)
  | .multiplier a b i j => 1 + (min a.val b.val - i.val) + (max a.val b.val - j.val)

def finiteChainRightExponent {K : ℕ} : FiniteChainTerm K → ℕ
  | .regular _ _ j => j.val
  | .multiplier _ _ i j => 1 + i.val + j.val

/-- `true` selects the first formal variable and `false` the second. -/
def finiteChainExponent {K : ℕ} (q : FiniteChainTerm K) (side : Bool) : ℕ :=
  if side then finiteChainLeftExponent q else finiteChainRightExponent q

/-- Each actual separated summand has one explicit root mark on each side. -/
def finiteChainKernelShift {K : ℕ} (_q : FiniteChainTerm K) : ℕ := 1

theorem finiteChainKernelShift_le {K : ℕ} (q : FiniteChainTerm K) :
    finiteChainKernelShift q ≤ 1 := le_refl 1

theorem finiteChainLeftExponent_le {K : ℕ} (q : FiniteChainTerm K) :
    finiteChainLeftExponent q ≤ 2 * (K + 1) := by
  cases q with
  | regular a b j =>
      have ha := a.isLt
      have hb := b.isLt
      have hm : min a.val b.val < K := lt_of_le_of_lt (min_le_left _ _) ha
      have hM : max a.val b.val < K := max_lt ha hb
      simp only [finiteChainLeftExponent]
      omega
  | multiplier a b i j =>
      have ha := a.isLt
      have hb := b.isLt
      have hm : min a.val b.val < K := lt_of_le_of_lt (min_le_left _ _) ha
      have hM : max a.val b.val < K := max_lt ha hb
      simp only [finiteChainLeftExponent]
      omega

theorem finiteChainRightExponent_le {K : ℕ} (q : FiniteChainTerm K) :
    finiteChainRightExponent q ≤ 2 * (K + 1) := by
  cases q with
  | regular a b j =>
      have ha := a.isLt
      have hj := j.isLt
      have hm : min a.val b.val < K := lt_of_le_of_lt (min_le_left _ _) ha
      simp only [finiteChainRightExponent]
      omega
  | multiplier a b i j =>
      have ha := a.isLt
      have hb := b.isLt
      have hi := i.isLt
      have hj := j.isLt
      have hm : min a.val b.val < K := lt_of_le_of_lt (min_le_left _ _) ha
      have hM : max a.val b.val < K := max_lt ha hb
      simp only [finiteChainRightExponent]
      omega

theorem finiteChainExponent_le {K : ℕ} (q : FiniteChainTerm K) (side : Bool) :
    finiteChainExponent q side ≤ 2 * (K + 1) := by
  cases side
  · exact finiteChainRightExponent_le q
  · exact finiteChainLeftExponent_le q

def finiteChainSideFactor {R : Type*} [CommMonoid R] {K : ℕ}
    (q : FiniteChainTerm K) (side : Bool) (z f : R) : R :=
  z ^ finiteChainKernelShift q * f ^ finiteChainExponent q side

def finiteChainTermSeries {K : ℕ} (q : FiniteChainTerm K) : BivariateSeries ℝ :=
  separatedFussSummand K (finiteChainLeftExponent q) (finiteChainRightExponent q)

/-- The two formal side factors are the actual separated summand. -/
theorem finiteChainTermSeries_eq_side_factors {K : ℕ} (q : FiniteChainTerm K) :
    finiteChainTermSeries q =
      bivariateUMap (finiteChainSideFactor q true PowerSeries.X
        (fussCatalanSeriesOver ℝ K)) *
      bivariateVMap (finiteChainSideFactor q false PowerSeries.X
        (fussCatalanSeriesOver ℝ K)) := by
  simp [finiteChainTermSeries, separatedFussSummand,
    finiteChainSideFactor, finiteChainKernelShift, finiteChainExponent]

theorem bivariateFussRegular_eq_finiteChainTerms (K : ℕ) (a b : Fin K) :
    bivariateFussRegular (R := ℝ) K a b =
      ∑ j : Fin (min a.val b.val + 1),
        finiteChainTermSeries (FiniteChainTerm.regular a b j) := by
  simp only [finiteChainTermSeries, finiteChainLeftExponent, finiteChainRightExponent]
  exact (bivariateFussRegular_expansion K a b).trans
    (Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      separatedFussSummand K ((max a.val b.val + 1) + (min a.val b.val - j)) j)
        (min a.val b.val + 1)).symm

theorem bivariateFussMultiplier_eq_finiteChainTerms (K : ℕ) (a b : Fin K) :
    bivariateFussMultiplier (R := ℝ) K a b =
      ∑ i : Fin (min a.val b.val + 1), ∑ j : Fin (max a.val b.val + 1),
        finiteChainTermSeries (FiniteChainTerm.multiplier a b i j) := by
  simp only [finiteChainTermSeries, finiteChainLeftExponent, finiteChainRightExponent]
  rw [bivariateFussMultiplier_expansion]
  symm
  calc
    _ = ∑ i ∈ Finset.range (min a.val b.val + 1),
        ∑ j : Fin (max a.val b.val + 1),
          separatedFussSummand K
            (1 + (min a.val b.val - i) + (max a.val b.val - j.val)) (1 + i + j.val) :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ =>
        ∑ j : Fin (max a.val b.val + 1),
          separatedFussSummand K
            (1 + (min a.val b.val - i) + (max a.val b.val - j.val)) (1 + i + j.val))
              (min a.val b.val + 1)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Fin.sum_univ_eq_sum_range (fun j : ℕ =>
        separatedFussSummand K
          (1 + (min a.val b.val - i) + (max a.val b.val - j)) (1 + i + j))
            (max a.val b.val + 1)

/-- Local finite data with exactly two end lists and one retained corner.
The retained signs are separate fields: their incidence interpretation and
the one-corner-per-side bijection belong to a graph reconstruction theorem.
That theorem also matches the kernel's distance indices to the terminal
lower colors of the two ends. -/
structure SideFiniteData (K : ℕ) where
  leftColor : Fin (K + 1)
  rightColor : Fin (K + 1)
  leftEnd : EndChainData K leftColor.val
  rightEnd : EndChainData K rightColor.val
  retainedColor : Fin (K + 1)
  retainedFirst : Bool
  retainedSecond : Bool
  kernel : FiniteChainTerm K
  kernelSide : Bool

def sideFiniteRetainedCorner {K : ℕ} (d : SideFiniteData K) : Corner :=
  retainedCorner d.retainedColor.val d.retainedFirst d.retainedSecond

/-- The singleton in this definition is the one retained-corner occurrence. -/
def sideFiniteCorners {K : ℕ} (d : SideFiniteData K) : List Corner :=
  (endChainCorners d.leftEnd ++ endChainCorners d.rightEnd) ++
    [sideFiniteRetainedCorner d]

def sideFiniteExposed {K : ℕ} (d : SideFiniteData K) : ℕ :=
  exposedCount K (sideFiniteCorners d) + finiteChainExponent d.kernel d.kernelSide

def sideFiniteShift {K : ℕ} (d : SideFiniteData K) : ℕ :=
  upperCount (sideFiniteCorners d) + finiteChainKernelShift d.kernel

theorem sideFiniteExposed_le {K : ℕ} (d : SideFiniteData K) :
    sideFiniteExposed d ≤ 8 * (K + 1) := by
  have hl := endChain_exposedCount_le (Nat.le_of_lt_succ d.leftColor.isLt) d.leftEnd
  have hr := endChain_exposedCount_le (Nat.le_of_lt_succ d.rightColor.isLt) d.rightEnd
  have hc := retainedCorner_exposed_le (Nat.le_of_lt_succ d.retainedColor.isLt)
    d.retainedFirst d.retainedSecond
  have hk := finiteChainExponent_le d.kernel d.kernelSide
  simp only [sideFiniteExposed, sideFiniteCorners, exposedCount_append,
    exposedCount_cons, exposedCount_nil, Nat.add_zero, sideFiniteRetainedCorner]
  omega

theorem sideFiniteShift_le {K : ℕ} (d : SideFiniteData K) :
    sideFiniteShift d ≤ 4 := by
  have hl := endChain_upperCount_le d.leftEnd
  have hr := endChain_upperCount_le d.rightEnd
  have hc := retainedCorner_upperIndicator_le d.retainedColor.val
    d.retainedFirst d.retainedSecond
  have hk := finiteChainKernelShift_le d.kernel
  simp only [sideFiniteShift, sideFiniteCorners, upperCount_append,
    upperCount_cons, upperCount_nil, Nat.add_zero, sideFiniteRetainedCorner]
  omega

/-- The actual product of the two end factors, the one retained-corner
factor, and the selected finite chain side factor. -/
def sideFiniteFactor {R : Type*} [CommMonoid R] {K : ℕ}
    (d : SideFiniteData K) (z f : R) : R :=
  ((sidePieceFactor K z f (endChainCorners d.leftEnd) *
    sidePieceFactor K z f (endChainCorners d.rightEnd)) *
      sideFactor K z f (sideFiniteRetainedCorner d)) *
        finiteChainSideFactor d.kernel d.kernelSide z f

/-- Exponents of the genuine product, obtained by multiplying its listed
factors.  In particular the exponent bound is not an input certificate. -/
theorem sideFiniteFactor_eq_monomial {R : Type*} [CommMonoid R] {K : ℕ}
    (d : SideFiniteData K) (z f : R) :
    sideFiniteFactor d z f = z ^ sideFiniteShift d * f ^ sideFiniteExposed d := by
  simp only [sideFiniteFactor, sidePieceFactor_eq_counts, sideFactor,
    finiteChainSideFactor, sideFiniteShift, sideFiniteExposed, sideFiniteCorners,
    upperCount_append, upperCount_cons, upperCount_nil, exposedCount_append,
    exposedCount_cons, exposedCount_nil, Nat.add_zero, pow_add]
  ac_rfl

def sideFiniteSeries {K : ℕ} (d : SideFiniteData K) : PowerSeries ℝ :=
  sideFiniteFactor d PowerSeries.X (fussCatalanSeriesOver ℝ K)

def sideFiniteCriticalMass {K : ℕ} (d : SideFiniteData K) : ℝ :=
  sideFiniteFactor d (rho K) (tau K)

theorem sideFiniteSeries_eq_monomial {K : ℕ} (d : SideFiniteData K) :
    sideFiniteSeries d = PowerSeries.X ^ sideFiniteShift d *
      fussCatalanSeriesOver ℝ K ^ sideFiniteExposed d :=
  sideFiniteFactor_eq_monomial d _ _

theorem sideFiniteCriticalMass_eq {K : ℕ} (d : SideFiniteData K) :
    sideFiniteCriticalMass d = rho K ^ sideFiniteShift d * tau K ^ sideFiniteExposed d :=
  sideFiniteFactor_eq_monomial d _ _

theorem sideFiniteCriticalMass_nonneg {K : ℕ} (hK : 0 < K) (d : SideFiniteData K) :
    0 ≤ sideFiniteCriticalMass d := by
  rw [sideFiniteCriticalMass_eq]
  exact mul_nonneg (pow_nonneg (rho_pos hK).le _) (pow_nonneg (tau_pos hK).le _)

/-- The one retained factor in the critical product is literally the
retained-corner factor of `GraphWeights`. -/
theorem sideFiniteCriticalMass_eq_products {K : ℕ} (d : SideFiniteData K) :
    sideFiniteCriticalMass d =
      ((sidePieceFactor K (rho K) (tau K) (endChainCorners d.leftEnd) *
        sidePieceFactor K (rho K) (tau K) (endChainCorners d.rightEnd)) *
          retainedCornerFactor K d.retainedColor.val d.retainedFirst d.retainedSecond) *
            finiteChainSideFactor d.kernel d.kernelSide (rho K) (tau K) := rfl

private theorem sideFinite_summable_X_pow_mul (r : ℝ) (A : PowerSeries ℝ)
    (hA : Summable (scalarWeightedTerm r A)) (t : ℕ) :
    Summable (scalarWeightedTerm r (PowerSeries.X ^ t * A)) := by
  induction t with
  | zero => simpa only [pow_zero, one_mul] using hA
  | succ t ih =>
      have he : PowerSeries.X ^ (t + 1) * A =
          PowerSeries.X * (PowerSeries.X ^ t * A) := by
        rw [pow_succ]
        ac_rfl
      rw [he]
      exact summable_scalarWeightedTerm_X_mul r _ ih

private theorem sideFinite_mass_X_pow_mul (r : ℝ) (A : PowerSeries ℝ)
    (hA : Summable (scalarWeightedTerm r A)) (t : ℕ) :
    scalarWeightedMass r (PowerSeries.X ^ t * A) = r ^ t * scalarWeightedMass r A := by
  induction t with
  | zero => simp only [pow_zero, one_mul]
  | succ t ih =>
      have he : PowerSeries.X ^ (t + 1) * A =
          PowerSeries.X * (PowerSeries.X ^ t * A) := by
        rw [pow_succ]
        ac_rfl
      rw [he, scalarWeightedMass_X_mul r _ (sideFinite_summable_X_pow_mul r A hA t),
        ih, pow_succ]
      ring

theorem shiftedFussPower_criticalMass {K : ℕ} (hK : 0 < K) (t ν : ℕ) :
    scalarWeightedMass (rho K)
      (PowerSeries.X ^ t * fussCatalanSeriesOver ℝ K ^ ν) = rho K ^ t * tau K ^ ν := by
  rw [sideFinite_mass_X_pow_mul _ _ (summable_scalarWeightedTerm_fuss_pow hK ν),
    scalarWeightedMass_fuss_pow hK]

theorem summable_shiftedFussPower_weightedTerm {K : ℕ} (hK : 0 < K) (t ν : ℕ) :
    Summable (scalarWeightedTerm (rho K)
      (PowerSeries.X ^ t * fussCatalanSeriesOver ℝ K ^ ν)) :=
  sideFinite_summable_X_pow_mul _ _ (summable_scalarWeightedTerm_fuss_pow hK ν) t

/-- The displayed critical product is the convergent critical coefficient
sum of the actual side series. -/
theorem scalarWeightedMass_sideFiniteSeries {K : ℕ} (hK : 0 < K)
    (d : SideFiniteData K) :
    scalarWeightedMass (rho K) (sideFiniteSeries d) = sideFiniteCriticalMass d := by
  rw [sideFiniteSeries_eq_monomial, sideFiniteCriticalMass_eq,
    shiftedFussPower_criticalMass hK]

theorem summable_scalarWeightedTerm_sideFiniteSeries {K : ℕ} (hK : 0 < K)
    (d : SideFiniteData K) :
    Summable (scalarWeightedTerm (rho K) (sideFiniteSeries d)) := by
  rw [sideFiniteSeries_eq_monomial]
  exact sideFinite_summable_X_pow_mul _ _
    (summable_scalarWeightedTerm_fuss_pow hK (sideFiniteExposed d)) _

/-- At the shifted index, normalization by the genuine critical monomial
mass leaves exactly the already established normalized Fuss coefficient. -/
theorem shiftedFussPower_weightedCoefficient_exact {K : ℕ} (hK : 0 < K)
    (t ν m : ℕ) :
    scalarWeightedTerm (rho K)
      (PowerSeries.X ^ t * fussCatalanSeriesOver ℝ K ^ ν) (m + t) =
        (rho K ^ t * tau K ^ ν) * normalizedFussPowerCoefficient K ν m := by
  have hτ : tau K ^ ν ≠ 0 := pow_ne_zero _ (tau_pos hK).ne'
  simp only [scalarWeightedTerm, PowerSeries.coeff_X_pow_mul,
    normalizedFussPowerCoefficient, pow_add]
  field_simp [hτ]

private theorem sideFinite_sideWeight_shift (m t : ℕ) :
    sideWeight m ≤ (4 : ℝ) ^ t * sideWeight (m + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hs : sideWeight (m + t) ≤ 4 * sideWeight (m + t + 1) :=
        sideWeight_le_four_mul (by omega)
      calc
        _ ≤ (4 : ℝ) ^ t * sideWeight (m + t) := ih
        _ ≤ (4 : ℝ) ^ t * (4 * sideWeight (m + t + 1)) :=
          mul_le_mul_of_nonneg_left hs (pow_nonneg (by norm_num) _)
        _ = (4 : ℝ) ^ (t + 1) * sideWeight (m + (t + 1)) := by
          rw [pow_succ, Nat.add_assoc]
          ring

/-- One absolute constant for every literal side, including all four
possible explicit marks. -/
def sideFiniteCoefficientConstant : ℝ := (4 : ℝ) ^ 4 * fussPowerBoundConstant 8

theorem sideFiniteCoefficientConstant_pos : 0 < sideFiniteCoefficientConstant :=
  mul_pos (by norm_num) (fussPowerBoundConstant_pos 8)

/-- The finite shift is paid in the absolute constant, while the amplitude
is the actual critical monomial mass. -/
theorem shiftedFussPower_weightedCoefficient_bound {K t ν : ℕ}
    (hK : 0 < K) (ht : t ≤ 4) (hν : ν ≤ 8 * (K + 1)) (m : ℕ) :
    scalarWeightedTerm (rho K)
      (PowerSeries.X ^ t * fussCatalanSeriesOver ℝ K ^ ν) m ≤
        sideFiniteCoefficientConstant * (rho K ^ t * tau K ^ ν) * sideWeight m := by
  have hνR : (ν : ℝ) ≤ 8 * ((K : ℝ) + 1) := by exact_mod_cast hν
  have hmass : 0 ≤ rho K ^ t * tau K ^ ν :=
    mul_nonneg (pow_nonneg (rho_pos hK).le _) (pow_nonneg (tau_pos hK).le _)
  by_cases htm : t ≤ m
  · have hw : sideWeight (m - t) ≤ (4 : ℝ) ^ 4 * sideWeight m := by
      calc
        _ ≤ (4 : ℝ) ^ t * sideWeight ((m - t) + t) := sideFinite_sideWeight_shift _ _
        _ ≤ (4 : ℝ) ^ 4 * sideWeight ((m - t) + t) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht)
            (sideWeight_nonneg _)
        _ = _ := by rw [Nat.sub_add_cancel htm]
    calc
      _ = (rho K ^ t * tau K ^ ν) * normalizedFussPowerCoefficient K ν (m - t) := by
        simpa only [Nat.sub_add_cancel htm] using
          shiftedFussPower_weightedCoefficient_exact hK t ν (m - t)
      _ ≤ (rho K ^ t * tau K ^ ν) * (fussPowerBoundConstant 8 * sideWeight (m - t)) :=
        mul_le_mul_of_nonneg_left (normalizedFussPowerCoefficient_bound 8 hK hνR) hmass
      _ ≤ (rho K ^ t * tau K ^ ν) *
          (fussPowerBoundConstant 8 * ((4 : ℝ) ^ 4 * sideWeight m)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hw (fussPowerBoundConstant_pos 8).le) hmass
      _ = _ := by unfold sideFiniteCoefficientConstant; ring
  · have hz : PowerSeries.coeff m
        (PowerSeries.X ^ t * fussCatalanSeriesOver ℝ K ^ ν) = 0 := by
      rw [PowerSeries.coeff_X_pow_mul', if_neg htm]
    rw [scalarWeightedTerm, hz, zero_mul]
    exact mul_nonneg (mul_nonneg sideFiniteCoefficientConstant_pos.le hmass)
      (sideWeight_nonneg m)

theorem shiftedFussPower_coefficient_le_mass {K t ν : ℕ}
    (hK : 0 < K) (ht : t ≤ 4) (hν : ν ≤ 8 * (K + 1)) (m : ℕ) :
    scalarWeightedTerm (rho K)
      (PowerSeries.X ^ t * fussCatalanSeriesOver ℝ K ^ ν) m ≤
        sideFiniteCoefficientConstant * scalarWeightedMass (rho K)
          (PowerSeries.X ^ t * fussCatalanSeriesOver ℝ K ^ ν) * sideWeight m := by
  rw [shiftedFussPower_criticalMass hK]
  exact shiftedFussPower_weightedCoefficient_bound hK ht hν m

/-- Uniform coefficient control of the actual product, with its actual
convergent critical mass.  All combinatorial bounds are derived above. -/
theorem sideFiniteSeries_weightedCoefficient_bound {K : ℕ} (hK : 0 < K)
    (d : SideFiniteData K) (m : ℕ) :
    scalarWeightedTerm (rho K) (sideFiniteSeries d) m ≤
      sideFiniteCoefficientConstant *
        scalarWeightedMass (rho K) (sideFiniteSeries d) * sideWeight m := by
  rw [scalarWeightedMass_sideFiniteSeries hK d, sideFiniteSeries_eq_monomial,
    sideFiniteCriticalMass_eq]
  exact shiftedFussPower_weightedCoefficient_bound hK
    (sideFiniteShift_le d) (sideFiniteExposed_le d) m

end

end GinibreProducts.Decorations
