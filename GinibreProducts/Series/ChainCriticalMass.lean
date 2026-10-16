import GinibreProducts.Series.CriticalMass
import GinibreProducts.Series.BivariateChain
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.AtTopBot.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Genuine critical masses of finite chain factors

The regular and singular multiplier series remain in two independent formal
variables. Their joint weighted coefficient sums converge at the critical
radius. Finite separable expansions compute these actual sums from the
critical Fuss--Catalan evaluation. Positive masses satisfy the finite matrix
bounds, and the summable coefficient tails vanish under square truncation.
-/

set_option autoImplicit false
open scoped BigOperators Topology

namespace GinibreProducts

noncomputable section


/-- A separated product has a separated coefficient, preserving factor order. -/
theorem bivariateCoeff_uMap_mul_vMap {R : Type*} [Semiring R]
    (A B : PowerSeries R) (x y : ℕ) :
    bivariateCoeff x y (bivariateUMap A * bivariateVMap B) =
      PowerSeries.coeff x A * PowerSeries.coeff y B := by
  simp only [bivariateCoeff, bivariateUMap, bivariateVMap,
    PowerSeries.coeff_mul_C, PowerSeries.coeff_map, PowerSeries.coeff_C_mul]

def scalarWeightedTerm (r : ℝ) (A : PowerSeries ℝ) (n : ℕ) : ℝ :=
  PowerSeries.coeff n A * r ^ n

def scalarWeightedMass (r : ℝ) (A : PowerSeries ℝ) : ℝ :=
  ∑' n, scalarWeightedTerm r A n

def bivariateWeightedTerm (r : ℝ) (A : BivariateSeries ℝ) (p : ℕ × ℕ) : ℝ :=
  bivariateCoeff p.1 p.2 A * r ^ (p.1 + p.2)

def bivariateWeightedMass (r : ℝ) (A : BivariateSeries ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, bivariateWeightedTerm r A p

def iteratedBivariateWeightedMass (r : ℝ) (A : BivariateSeries ℝ) : ℝ :=
  ∑' x : ℕ, ∑' y : ℕ, bivariateWeightedTerm r A (x, y)

theorem bivariateWeightedTerm_uMap_mul_vMap (r : ℝ)
    (A B : PowerSeries ℝ) (p : ℕ × ℕ) :
    bivariateWeightedTerm r (bivariateUMap A * bivariateVMap B) p =
      scalarWeightedTerm r A p.1 * scalarWeightedTerm r B p.2 := by
  simp only [bivariateWeightedTerm, bivariateCoeff_uMap_mul_vMap,
    scalarWeightedTerm, pow_add]
  ring

/-- Scalar summability gives absolute summability on the pair of indices. -/
theorem summable_bivariateWeightedTerm_uMap_mul_vMap (r : ℝ)
    (A B : PowerSeries ℝ)
    (hA : Summable (scalarWeightedTerm r A))
    (hB : Summable (scalarWeightedTerm r B)) :
    Summable (bivariateWeightedTerm r (bivariateUMap A * bivariateVMap B)) := by
  have hAn : Summable (fun n => ‖scalarWeightedTerm r A n‖) := by
    simpa only [Real.norm_eq_abs] using hA.abs
  have hBn : Summable (fun n => ‖scalarWeightedTerm r B n‖) := by
    simpa only [Real.norm_eq_abs] using hB.abs
  have hp := summable_mul_of_summable_norm hAn hBn
  exact hp.congr fun p => (bivariateWeightedTerm_uMap_mul_vMap r A B p).symm

/-- The iterated sum factors using only the two one-variable convergence facts. -/
theorem iteratedBivariateWeightedMass_uMap_mul_vMap (r : ℝ)
    (A B : PowerSeries ℝ)
    (hA : Summable (scalarWeightedTerm r A))
    (hB : Summable (scalarWeightedTerm r B)) :
    iteratedBivariateWeightedMass r (bivariateUMap A * bivariateVMap B) =
      scalarWeightedMass r A * scalarWeightedMass r B := by
  unfold iteratedBivariateWeightedMass scalarWeightedMass
  simp_rw [bivariateWeightedTerm_uMap_mul_vMap]
  calc
    (∑' x : ℕ, ∑' y : ℕ, scalarWeightedTerm r A x * scalarWeightedTerm r B y) =
        ∑' x : ℕ, scalarWeightedTerm r A x * ∑' y : ℕ, scalarWeightedTerm r B y := by
      apply tsum_congr
      intro x
      exact hB.tsum_mul_left (scalarWeightedTerm r A x)
    _ = _ := hA.tsum_mul_right _

/-- Pair-indexed and iterated evaluation agree by the established summability. -/
theorem bivariateWeightedMass_uMap_mul_vMap (r : ℝ)
    (A B : PowerSeries ℝ)
    (hA : Summable (scalarWeightedTerm r A))
    (hB : Summable (scalarWeightedTerm r B)) :
    bivariateWeightedMass r (bivariateUMap A * bivariateVMap B) =
      scalarWeightedMass r A * scalarWeightedMass r B := by
  have hp := summable_bivariateWeightedTerm_uMap_mul_vMap r A B hA hB
  calc
    bivariateWeightedMass r (bivariateUMap A * bivariateVMap B) =
        iteratedBivariateWeightedMass r (bivariateUMap A * bivariateVMap B) := hp.tsum_prod
    _ = _ := iteratedBivariateWeightedMass_uMap_mul_vMap r A B hA hB

theorem bivariateWeightedTerm_finset_sum {ι : Type*} [DecidableEq ι]
    (r : ℝ) (s : Finset ι) (A : ι → BivariateSeries ℝ) (p : ℕ × ℕ) :
    bivariateWeightedTerm r (∑ i ∈ s, A i) p =
      ∑ i ∈ s, bivariateWeightedTerm r (A i) p := by
  simp only [bivariateWeightedTerm, bivariateCoeff, map_sum, Finset.sum_mul]

theorem summable_bivariateWeightedTerm_finset_sum {ι : Type*} [DecidableEq ι]
    (r : ℝ) (s : Finset ι) (A : ι → BivariateSeries ℝ)
    (hA : ∀ i ∈ s, Summable (bivariateWeightedTerm r (A i))) :
    Summable (bivariateWeightedTerm r (∑ i ∈ s, A i)) := by
  have hs := summable_sum hA
  exact hs.congr fun p => (bivariateWeightedTerm_finset_sum r s A p).symm

theorem bivariateWeightedMass_finset_sum {ι : Type*} [DecidableEq ι]
    (r : ℝ) (s : Finset ι) (A : ι → BivariateSeries ℝ)
    (hA : ∀ i ∈ s, Summable (bivariateWeightedTerm r (A i))) :
    bivariateWeightedMass r (∑ i ∈ s, A i) =
      ∑ i ∈ s, bivariateWeightedMass r (A i) := by
  unfold bivariateWeightedMass
  simp_rw [bivariateWeightedTerm_finset_sum]
  exact Summable.tsum_finsetSum hA

@[simp] theorem scalarWeightedTerm_X_mul_zero (r : ℝ) (A : PowerSeries ℝ) :
    scalarWeightedTerm r (PowerSeries.X * A) 0 = 0 := by
  simp [scalarWeightedTerm]

theorem scalarWeightedTerm_X_mul_succ (r : ℝ) (A : PowerSeries ℝ) (n : ℕ) :
    scalarWeightedTerm r (PowerSeries.X * A) (n + 1) =
      r * scalarWeightedTerm r A n := by
  simp only [scalarWeightedTerm, PowerSeries.coeff_succ_X_mul, pow_succ]
  ring

theorem summable_scalarWeightedTerm_X_mul (r : ℝ) (A : PowerSeries ℝ)
    (hA : Summable (scalarWeightedTerm r A)) :
    Summable (scalarWeightedTerm r (PowerSeries.X * A)) := by
  have hs : Summable (fun n => scalarWeightedTerm r (PowerSeries.X * A) (n + 1)) := by
    exact (hA.mul_left r).congr fun n => (scalarWeightedTerm_X_mul_succ r A n).symm
  exact hs.comp_nat_add

theorem scalarWeightedMass_X_mul (r : ℝ) (A : PowerSeries ℝ)
    (hA : Summable (scalarWeightedTerm r A)) :
    scalarWeightedMass r (PowerSeries.X * A) = r * scalarWeightedMass r A := by
  have hs := summable_scalarWeightedTerm_X_mul r A hA
  unfold scalarWeightedMass
  rw [hs.tsum_eq_zero_add, scalarWeightedTerm_X_mul_zero, zero_add]
  simp_rw [scalarWeightedTerm_X_mul_succ]
  exact hA.tsum_mul_left r

theorem summable_scalarWeightedTerm_fuss_pow {K : ℕ} (hK : 0 < K) (ν : ℕ) :
    Summable (scalarWeightedTerm (rho K) (fussCatalanSeriesOver ℝ K ^ ν)) := by
  apply (summable_criticalPowerTerm hK ν).congr
  intro n
  simp only [criticalPowerTerm, scalarWeightedTerm, coeff_fussCatalanSeriesOver_pow]

theorem scalarWeightedMass_fuss_pow {K : ℕ} (hK : 0 < K) (ν : ℕ) :
    scalarWeightedMass (rho K) (fussCatalanSeriesOver ℝ K ^ ν) = tau K ^ ν := by
  exact tsum_fussCatalanSeriesOver_pow_critical hK ν

theorem summable_scalarWeightedTerm_shifted_fuss_pow {K : ℕ}
    (hK : 0 < K) (ν : ℕ) :
    Summable (scalarWeightedTerm (rho K)
      (PowerSeries.X * fussCatalanSeriesOver ℝ K ^ ν)) :=
  summable_scalarWeightedTerm_X_mul _ _ (summable_scalarWeightedTerm_fuss_pow hK ν)

theorem scalarWeightedMass_shifted_fuss_pow {K : ℕ} (hK : 0 < K) (ν : ℕ) :
    scalarWeightedMass (rho K) (PowerSeries.X * fussCatalanSeriesOver ℝ K ^ ν) =
      rho K * tau K ^ ν := by
  rw [scalarWeightedMass_X_mul _ _ (summable_scalarWeightedTerm_fuss_pow hK ν),
    scalarWeightedMass_fuss_pow hK ν]

/-- Each separated theta summand therefore has its genuine critical mass. -/
theorem bivariateWeightedMass_shifted_fuss_powers {K : ℕ}
    (hK : 0 < K) (α β : ℕ) :
    bivariateWeightedMass (rho K)
      (bivariateUMap (PowerSeries.X * fussCatalanSeriesOver ℝ K ^ α) *
        bivariateVMap (PowerSeries.X * fussCatalanSeriesOver ℝ K ^ β)) =
      (rho K) ^ 2 * (tau K) ^ (α + β) := by
  rw [bivariateWeightedMass_uMap_mul_vMap _ _ _
    (summable_scalarWeightedTerm_shifted_fuss_pow hK α)
    (summable_scalarWeightedTerm_shifted_fuss_pow hK β),
    scalarWeightedMass_shifted_fuss_pow hK α,
    scalarWeightedMass_shifted_fuss_pow hK β, pow_add]
  ring

def separatedFussSummand (K α β : ℕ) : BivariateSeries ℝ :=
  bivariateUMap (PowerSeries.X * fussCatalanSeriesOver ℝ K ^ α) *
    bivariateVMap (PowerSeries.X * fussCatalanSeriesOver ℝ K ^ β)

theorem separatedFussSummand_eq (K α β : ℕ) :
    separatedFussSummand K α β =
      (bivariateU * bivariateV) * bivariateFussLeft K ^ α * bivariateFussRight K ^ β := by
  simp only [separatedFussSummand, map_mul, map_pow, bivariateUMap_X,
    bivariateVMap_X, bivariateFussLeft, bivariateFussRight]
  ring

theorem summable_separatedFussSummand {K : ℕ} (hK : 0 < K) (α β : ℕ) :
    Summable (bivariateWeightedTerm (rho K) (separatedFussSummand K α β)) :=
  summable_bivariateWeightedTerm_uMap_mul_vMap _ _ _
    (summable_scalarWeightedTerm_shifted_fuss_pow hK α)
    (summable_scalarWeightedTerm_shifted_fuss_pow hK β)

theorem bivariateWeightedMass_separatedFussSummand {K : ℕ}
    (hK : 0 < K) (α β : ℕ) :
    bivariateWeightedMass (rho K) (separatedFussSummand K α β) =
      (rho K) ^ 2 * (tau K) ^ (α + β) :=
  bivariateWeightedMass_shifted_fuss_powers hK α β

/-- Expansion into finitely many genuinely separable series. -/
theorem bivariateFussRegular_expansion (K : ℕ) (a b : Fin K) :
    bivariateFussRegular (R := ℝ) K a b =
      ∑ j ∈ Finset.range (min a.val b.val + 1),
        separatedFussSummand K ((max a.val b.val + 1) + (min a.val b.val - j)) j := by
  unfold bivariateFussRegular
  simp_rw [separatedFussSummand_eq]
  simp only [thetaLower, Nat.add_sub_cancel]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [pow_add]
  ring

/-- The finite multiplier has a double finite separated expansion. -/
theorem bivariateFussMultiplier_expansion (K : ℕ) (a b : Fin K) :
    bivariateFussMultiplier (R := ℝ) K a b =
      ∑ i ∈ Finset.range (min a.val b.val + 1),
        ∑ j ∈ Finset.range (max a.val b.val + 1),
          separatedFussSummand K
            (1 + (min a.val b.val - i) + (max a.val b.val - j)) (1 + i + j) := by
  unfold bivariateFussMultiplier
  simp_rw [separatedFussSummand_eq]
  simp only [thetaLower, Nat.add_sub_cancel]
  rw [mul_assoc, Finset.sum_mul_sum]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp only [pow_add, pow_one]
  ring

/-- Joint summability, suitable for complement-tail estimates. -/
theorem summable_bivariateFussRegular {K : ℕ} (hK : 0 < K) (a b : Fin K) :
    Summable (bivariateWeightedTerm (rho K) (bivariateFussRegular K a b)) := by
  rw [bivariateFussRegular_expansion]
  apply summable_bivariateWeightedTerm_finset_sum
  intro j hj
  exact summable_separatedFussSummand hK _ _

theorem summable_bivariateFussMultiplier {K : ℕ} (hK : 0 < K) (a b : Fin K) :
    Summable (bivariateWeightedTerm (rho K) (bivariateFussMultiplier K a b)) := by
  rw [bivariateFussMultiplier_expansion]
  apply summable_bivariateWeightedTerm_finset_sum
  intro i hi
  apply summable_bivariateWeightedTerm_finset_sum
  intro j hj
  exact summable_separatedFussSummand hK _ _

/-- The actual joint coefficient sum is the regular critical polynomial. -/
theorem bivariateWeightedMass_bivariateFussRegular {K : ℕ}
    (hK : 0 < K) (a b : Fin K) :
    bivariateWeightedMass (rho K) (bivariateFussRegular K a b) =
      chainRegularCriticalValue (rho K) (tau K) a.val b.val := by
  rw [bivariateFussRegular_expansion, bivariateWeightedMass_finset_sum _ _ _
    (fun j hj => summable_separatedFussSummand hK _ _)]
  calc
    _ = ∑ _j ∈ Finset.range (min a.val b.val + 1),
        (rho K) ^ 2 * (tau K) ^ (a.val + b.val + 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [bivariateWeightedMass_separatedFussSummand hK]
      have hj' := Finset.mem_range.mp hj
      have he : (max a.val b.val + 1) + (min a.val b.val - j) + j =
          a.val + b.val + 1 := by omega
      rw [he]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        chainRegularCriticalValue]
      ring

/-- The actual joint coefficient sum is the endpoint product. -/
theorem bivariateWeightedMass_bivariateFussMultiplier {K : ℕ}
    (hK : 0 < K) (a b : Fin K) :
    bivariateWeightedMass (rho K) (bivariateFussMultiplier K a b) =
      chainEndpointMass (rho K) (tau K) (a.val + 1) *
        chainEndpointMass (rho K) (tau K) (b.val + 1) := by
  have hs (i : ℕ) : Summable (bivariateWeightedTerm (rho K)
      (∑ j ∈ Finset.range (max a.val b.val + 1),
        separatedFussSummand K
          (1 + (min a.val b.val - i) + (max a.val b.val - j)) (1 + i + j))) := by
    apply summable_bivariateWeightedTerm_finset_sum
    intro j hj
    exact summable_separatedFussSummand hK _ _
  rw [bivariateFussMultiplier_expansion,
    bivariateWeightedMass_finset_sum _ _ _ (fun i hi => hs i)]
  calc
    _ = ∑ i ∈ Finset.range (min a.val b.val + 1),
        ∑ j ∈ Finset.range (max a.val b.val + 1),
          (rho K) ^ 2 * (tau K) ^ (min a.val b.val + max a.val b.val + 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [bivariateWeightedMass_finset_sum _ _ _
        (fun j hj => summable_separatedFussSummand hK _ _)]
      apply Finset.sum_congr rfl
      intro j hj
      rw [bivariateWeightedMass_separatedFussSummand hK]
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      have he : (1 + (min a.val b.val - i) + (max a.val b.val - j)) +
          (1 + i + j) = min a.val b.val + max a.val b.val + 2 := by omega
      rw [he]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rcases le_total a.val b.val with hab | hba
      · simp only [min_eq_left hab, max_eq_right hab, chainEndpointMass,
          pow_add, pow_succ]
        ring
      · simp only [min_eq_right hba, max_eq_left hba, chainEndpointMass,
          pow_add, pow_succ]
        ring



/-- The critical tree value is at least one for positive product length. -/
theorem one_le_tau {K : ℕ} (hK : 0 < K) : 1 ≤ tau K := by
  have hk : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  unfold tau
  exact (one_le_div hk).mpr (le_add_of_nonneg_right zero_le_one)

/-- Endpoint mass in zero-based color indices. -/
def endpointMass (K : ℕ) (a : Fin K) : ℝ :=
  chainEndpointMass (rho K) (tau K) (a.val + 1)

/-- The finite singular multiplier at the actual critical parameters. -/
def multiplierMassMatrix (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  fun a b => endpointMass K a * endpointMass K b

/-- The finite regular polynomial at the actual critical parameters. -/
def regularMassMatrix (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  fun a b => chainRegularCriticalValue (rho K) (tau K) a.val b.val

theorem multiplierMassMatrix_polynomial (K : ℕ) (a b : Fin K) :
    (rho K) ^ 2 * (tau K) ^ 2 *
      thetaLower (min a.val b.val + 1) (tau K) (tau K) *
        thetaLower (max a.val b.val + 1) (tau K) (tau K) =
      multiplierMassMatrix K a b := by
  simpa only [multiplierMassMatrix, endpointMass] using
    chainMultiplier_critical (rho K) (tau K) a.val b.val

theorem regularMassMatrix_polynomial (K : ℕ) (a b : Fin K) :
    (rho K) ^ 2 * (tau K) ^ (max a.val b.val + 1) *
      thetaLower (min a.val b.val + 1) (tau K) (tau K) =
      regularMassMatrix K a b := by
  simpa only [regularMassMatrix, chainRegularCriticalValue] using
    chainRegular_critical (rho K) (tau K) a.val b.val

theorem endpointMass_bounds {K : ℕ} (hK : 0 < K) (a : Fin K) :
    0 ≤ endpointMass K a ∧
      endpointMass K a ≤ ((a.val + 1 : ℕ) : ℝ) / ((K : ℝ) + 1) ∧
        endpointMass K a ≤ 1 := by
  simpa only [endpointMass] using
    chainEndpointMass_bounds (rho K) (tau K) K (a.val + 1)
      (rho_pos hK).le (one_le_tau hK) (Nat.succ_le_of_lt a.isLt)
      (rho_mul_tau_pow_K hK)

theorem multiplierMassMatrix_bounds {K : ℕ} (hK : 0 < K) (a b : Fin K) :
    0 ≤ multiplierMassMatrix K a b ∧ multiplierMassMatrix K a b ≤ 1 := by
  have ha := endpointMass_bounds hK a
  have hb := endpointMass_bounds hK b
  constructor
  · exact mul_nonneg ha.1 hb.1
  · calc
      multiplierMassMatrix K a b ≤ (1 : ℝ) * 1 :=
        mul_le_mul ha.2.2 hb.2.2 hb.1 zero_le_one
      _ = 1 := one_mul 1

theorem regularMassMatrix_bounds {K : ℕ} (hK : 0 < K) (a b : Fin K) :
    0 ≤ regularMassMatrix K a b ∧
      regularMassMatrix K a b ≤ 1 / ((K : ℝ) + 1) := by
  exact chainRegularCriticalValue_bounds (rho K) (tau K) K a.val b.val
    (one_le_tau hK) a.isLt b.isLt (rho_mul_tau_pow_K hK)

theorem regularMassMatrix_row_bound {K : ℕ} (hK : 0 < K) (a : Fin K) :
    (∑ b : Fin K, regularMassMatrix K a b) ≤ 1 := by
  simpa only [regularMassMatrix] using
    chainRegularCriticalValue_row_bound (rho K) (tau K) K a
      (one_le_tau hK) (rho_mul_tau_pow_K hK)

theorem regularMassMatrix_column_bound {K : ℕ} (hK : 0 < K) (b : Fin K) :
    (∑ a : Fin K, regularMassMatrix K a b) ≤ 1 := by
  simpa only [regularMassMatrix] using
    chainRegularCriticalValue_column_bound (rho K) (tau K) K b
      (one_le_tau hK) (rho_mul_tau_pow_K hK)

theorem regularMassMatrix_total_bounds {K : ℕ} (hK : 0 < K) :
    0 ≤ (∑ a : Fin K, ∑ b : Fin K, regularMassMatrix K a b) ∧
      (∑ a : Fin K, ∑ b : Fin K, regularMassMatrix K a b) ≤ (K : ℝ) := by
  constructor
  · exact Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => (regularMassMatrix_bounds hK a b).1
  · simpa only [regularMassMatrix] using
      chainRegularCriticalValue_total_bound (rho K) (tau K) K
        (one_le_tau hK) (rho_mul_tau_pow_K hK)

theorem regularMassMatrix_total_le_succ {K : ℕ} (hK : 0 < K) :
    (∑ a : Fin K, ∑ b : Fin K, regularMassMatrix K a b) ≤ (K : ℝ) + 1 :=
  (regularMassMatrix_total_bounds hK).2.trans
    (le_add_of_nonneg_right zero_le_one)



/-- Square truncations cover every pair of nonnegative exponents. -/
theorem chainSquareTruncation_tendsto :
    Filter.Tendsto
      (fun n : ℕ => (Finset.range n).product (Finset.range n))
      Filter.atTop Filter.atTop := by
  have hp : Filter.Tendsto
      (fun n : ℕ => (Finset.range n, Finset.range n))
      Filter.atTop Filter.atTop := by
    rw [← Filter.prod_atTop_atTop_eq]
    exact Filter.tendsto_finset_range.prodMk Filter.tendsto_finset_range
  exact Filter.tendsto_finsetProd_atTop.comp hp

/-- Mass outside a finite set of exponent pairs. -/
def bivariateWeightedTail (r : ℝ) (A : BivariateSeries ℝ)
    (s : Finset (ℕ × ℕ)) : ℝ :=
  ∑' p : {p : ℕ × ℕ // p ∉ s}, bivariateWeightedTerm r A p.val

theorem summable_bivariateWeightedTail (r : ℝ) (A : BivariateSeries ℝ)
    (hA : Summable (bivariateWeightedTerm r A)) (s : Finset (ℕ × ℕ)) :
    Summable (fun p : {p : ℕ × ℕ // p ∉ s} => bivariateWeightedTerm r A p.val) :=
  hA.subtype _

theorem bivariateWeightedTail_nonneg {r : ℝ} (hr : 0 ≤ r)
    {A : BivariateSeries ℝ} (hA : BivariateCoeffNonnegative A)
    (s : Finset (ℕ × ℕ)) : 0 ≤ bivariateWeightedTail r A s := by
  apply tsum_nonneg
  intro p
  exact mul_nonneg (hA _ _) (pow_nonneg hr _)

theorem bivariateWeightedMass_eq_sum_add_tail (r : ℝ)
    (A : BivariateSeries ℝ) (hA : Summable (bivariateWeightedTerm r A))
    (s : Finset (ℕ × ℕ)) :
    bivariateWeightedMass r A =
      (∑ p ∈ s, bivariateWeightedTerm r A p) + bivariateWeightedTail r A s := by
  exact (hA.sum_add_tsum_subtype_compl s).symm

theorem bivariateWeightedTail_le_mass {r : ℝ} (hr : 0 ≤ r)
    {A : BivariateSeries ℝ} (hA : BivariateCoeffNonnegative A)
    (hs : Summable (bivariateWeightedTerm r A)) (s : Finset (ℕ × ℕ)) :
    bivariateWeightedTail r A s ≤ bivariateWeightedMass r A := by
  rw [bivariateWeightedMass_eq_sum_add_tail r A hs s]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun p _ =>
    mul_nonneg (hA _ _) (pow_nonneg hr _))

/-- Infinite tails vanish for the genuine joint coefficient sum. -/
theorem bivariateWeightedTail_tendsto (r : ℝ) (A : BivariateSeries ℝ)
    (_hA : Summable (bivariateWeightedTerm r A)) :
    Filter.Tendsto (bivariateWeightedTail r A) Filter.atTop (𝓝 0) :=
  tendsto_tsum_compl_atTop_zero (bivariateWeightedTerm r A)

theorem bivariateWeightedSquareTail_tendsto (r : ℝ) (A : BivariateSeries ℝ)
    (hA : Summable (bivariateWeightedTerm r A)) :
    Filter.Tendsto
      (fun n : ℕ => bivariateWeightedTail r A
        ((Finset.range n).product (Finset.range n)))
      Filter.atTop (𝓝 0) :=
  (bivariateWeightedTail_tendsto r A hA).comp chainSquareTruncation_tendsto

/-- Square partial sums converge to the joint weighted mass when summable. -/
theorem bivariateWeightedSquareSum_tendsto (r : ℝ) (A : BivariateSeries ℝ)
    (hA : Summable (bivariateWeightedTerm r A)) :
    Filter.Tendsto
      (fun n : ℕ => ∑ p ∈ (Finset.range n).product (Finset.range n),
        bivariateWeightedTerm r A p)
      Filter.atTop (𝓝 (bivariateWeightedMass r A)) :=
  hA.hasSum.comp chainSquareTruncation_tendsto

/-- The two displayed coefficient sums are evaluations, with joint
summability established before using the iterated-sum equality. -/
theorem tsum_bivariateFussRegular_critical {K : ℕ} (hK : 0 < K)
    (a b : Fin K) :
    (∑' x : ℕ, ∑' y : ℕ,
      bivariateCoeff x y (bivariateFussRegular K a b) * rho K ^ (x + y)) =
      regularMassMatrix K a b := by
  calc
    _ = bivariateWeightedMass (rho K) (bivariateFussRegular K a b) :=
      (summable_bivariateFussRegular hK a b).tsum_prod.symm
    _ = regularMassMatrix K a b :=
      bivariateWeightedMass_bivariateFussRegular hK a b

theorem tsum_bivariateFussMultiplier_critical {K : ℕ} (hK : 0 < K)
    (a b : Fin K) :
    (∑' x : ℕ, ∑' y : ℕ,
      bivariateCoeff x y (bivariateFussMultiplier K a b) * rho K ^ (x + y)) =
      multiplierMassMatrix K a b := by
  calc
    _ = bivariateWeightedMass (rho K) (bivariateFussMultiplier K a b) :=
      (summable_bivariateFussMultiplier hK a b).tsum_prod.symm
    _ = multiplierMassMatrix K a b :=
      bivariateWeightedMass_bivariateFussMultiplier hK a b

theorem bivariateFussRegular_critical_mass_bounds {K : ℕ} (hK : 0 < K)
    (a b : Fin K) :
    0 ≤ bivariateWeightedMass (rho K) (bivariateFussRegular K a b) ∧
      bivariateWeightedMass (rho K) (bivariateFussRegular K a b) ≤
        1 / ((K : ℝ) + 1) := by
  rw [bivariateWeightedMass_bivariateFussRegular hK]
  exact regularMassMatrix_bounds hK a b

theorem bivariateFussMultiplier_critical_mass_bounds {K : ℕ} (hK : 0 < K)
    (a b : Fin K) :
    0 ≤ bivariateWeightedMass (rho K) (bivariateFussMultiplier K a b) ∧
      bivariateWeightedMass (rho K) (bivariateFussMultiplier K a b) ≤ 1 := by
  rw [bivariateWeightedMass_bivariateFussMultiplier hK]
  exact multiplierMassMatrix_bounds hK a b

theorem bivariateFussRegular_critical_row_bound {K : ℕ} (hK : 0 < K)
    (a : Fin K) :
    (∑ b : Fin K, bivariateWeightedMass (rho K) (bivariateFussRegular K a b)) ≤ 1 := by
  simp_rw [bivariateWeightedMass_bivariateFussRegular hK]
  exact regularMassMatrix_row_bound hK a

theorem bivariateFussRegular_critical_column_bound {K : ℕ} (hK : 0 < K)
    (b : Fin K) :
    (∑ a : Fin K, bivariateWeightedMass (rho K) (bivariateFussRegular K a b)) ≤ 1 := by
  simp_rw [bivariateWeightedMass_bivariateFussRegular hK]
  exact regularMassMatrix_column_bound hK b

theorem bivariateFussRegular_critical_total_bound {K : ℕ} (hK : 0 < K) :
    (∑ a : Fin K, ∑ b : Fin K,
      bivariateWeightedMass (rho K) (bivariateFussRegular K a b)) ≤ (K : ℝ) := by
  simp_rw [bivariateWeightedMass_bivariateFussRegular hK]
  exact (regularMassMatrix_total_bounds hK).2

theorem bivariateFussRegular_squareTail_tendsto {K : ℕ} (hK : 0 < K)
    (a b : Fin K) :
    Filter.Tendsto
      (fun n : ℕ => bivariateWeightedTail (rho K) (bivariateFussRegular K a b)
        ((Finset.range n).product (Finset.range n)))
      Filter.atTop (𝓝 0) :=
  bivariateWeightedSquareTail_tendsto _ _ (summable_bivariateFussRegular hK a b)

theorem bivariateFussMultiplier_squareTail_tendsto {K : ℕ} (hK : 0 < K)
    (a b : Fin K) :
    Filter.Tendsto
      (fun n : ℕ => bivariateWeightedTail (rho K) (bivariateFussMultiplier K a b)
        ((Finset.range n).product (Finset.range n)))
      Filter.atTop (𝓝 0) :=
  bivariateWeightedSquareTail_tendsto _ _ (summable_bivariateFussMultiplier hK a b)

theorem bivariateFussRegular_squareSum_tendsto {K : ℕ} (hK : 0 < K)
    (a b : Fin K) :
    Filter.Tendsto
      (fun n : ℕ => ∑ p ∈ (Finset.range n).product (Finset.range n),
        bivariateWeightedTerm (rho K) (bivariateFussRegular K a b) p)
      Filter.atTop (𝓝 (regularMassMatrix K a b)) := by
  simpa only [bivariateWeightedMass_bivariateFussRegular hK, regularMassMatrix] using
    bivariateWeightedSquareSum_tendsto _ _ (summable_bivariateFussRegular hK a b)

theorem bivariateFussMultiplier_squareSum_tendsto {K : ℕ} (hK : 0 < K)
    (a b : Fin K) :
    Filter.Tendsto
      (fun n : ℕ => ∑ p ∈ (Finset.range n).product (Finset.range n),
        bivariateWeightedTerm (rho K) (bivariateFussMultiplier K a b) p)
      Filter.atTop (𝓝 (multiplierMassMatrix K a b)) := by
  simpa only [bivariateWeightedMass_bivariateFussMultiplier hK,
    multiplierMassMatrix, endpointMass] using
    bivariateWeightedSquareSum_tendsto _ _ (summable_bivariateFussMultiplier hK a b)


end

end GinibreProducts
