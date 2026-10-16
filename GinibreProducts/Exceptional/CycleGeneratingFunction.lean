import GinibreProducts.Exceptional.CycleCoefficients
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Inverse
import Lean.Elab.Tactic.Omega

/-!
# The exact one-face cycle generating function

The finite binomial sum defining `oneFaceCycleCoefficient` is the coefficient
of a product of a binomial power series and a formal geometric series.  All
identities here are in `ℚ⟦X⟧`; no analytic convergence is involved.
-/

namespace GinibreProducts

noncomputable section

open PowerSeries

/-- The formal series with coefficient `K^j` at degree `j`. -/
def cycleGeometricSeries (K : ℕ) : PowerSeries ℚ :=
  PowerSeries.rescale (K : ℚ) (PowerSeries.mk 1)

@[simp] theorem coeff_cycleGeometricSeries (K j : ℕ) :
    PowerSeries.coeff j (cycleGeometricSeries K) = (K : ℚ) ^ j := by
  simp [cycleGeometricSeries]

/-- The geometric series is exactly the inverse of `1-KX`. -/
theorem cycleGeometricSeries_eq_inv (K : ℕ) :
    cycleGeometricSeries K =
      (1 - PowerSeries.C (K : ℚ) * PowerSeries.X : PowerSeries ℚ)⁻¹ := by
  have h := congrArg (PowerSeries.rescale (K : ℚ))
    (PowerSeries.mk_one_mul_one_sub_eq_one ℚ)
  simp only [map_mul, map_sub, map_one, PowerSeries.rescale_X] at h
  exact (PowerSeries.eq_inv_iff_mul_eq_one (by simp :
    PowerSeries.constantCoeff
      (1 - PowerSeries.C (K : ℚ) * PowerSeries.X : PowerSeries ℚ) ≠ 0)).2
    (by simpa [cycleGeometricSeries] using h)

private theorem coeff_one_add_X_pow (a j : ℕ) :
    PowerSeries.coeff j ((1 + PowerSeries.X : PowerSeries ℚ) ^ a) =
      (Nat.choose a j : ℚ) := by
  have h := PowerSeries.binomialSeries_nat (R := ℚ) (A := ℚ) a
  rw [← h, PowerSeries.binomialSeries_coeff]
  simp [Ring.choose_natCast]

/-- The Cauchy product gives the finite coefficient sum used in the cycle
formula. -/
theorem coeff_cycle_binomial_mul_geometric (K a m : ℕ) :
    PowerSeries.coeff m
      (((1 + PowerSeries.X : PowerSeries ℚ) ^ a) * cycleGeometricSeries K) =
      ∑ j ∈ Finset.range (m + 1),
        (K : ℚ) ^ j * (Nat.choose a (m - j) : ℚ) := by
  let P : PowerSeries ℚ := (1 + PowerSeries.X) ^ a
  let G : PowerSeries ℚ := cycleGeometricSeries K
  change PowerSeries.coeff m (P * G) = _
  rw [PowerSeries.coeff_mul]
  have hswap :
      (∑ p ∈ Finset.antidiagonal m,
        PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 G) =
      ∑ p ∈ Finset.antidiagonal m,
        PowerSeries.coeff p.2 P * PowerSeries.coeff p.1 G := by
    exact (Finset.Nat.sum_antidiagonal_swap
      (f := fun p : ℕ × ℕ =>
        PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 G)).symm
  rw [hswap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [P, G, coeff_cycleGeometricSeries, coeff_one_add_X_pow]
  ring

/-- Exact formal-series version of the exceptional one-face cycle coefficient.
The degree is `n-2`, so this formula is stated only for `n≥2`. -/
theorem oneFaceCycleCoefficient_eq_generatingFunction
    (K n : ℕ) (hn : 2 ≤ n) :
    oneFaceCycleCoefficient K n =
      (K : ℚ) * (K + 1 : ℚ) / 2 *
        PowerSeries.coeff (n - 2)
          (((1 + PowerSeries.X : PowerSeries ℚ) ^ ((K + 1) * n - 1)) *
            (1 - PowerSeries.C (K : ℚ) * PowerSeries.X : PowerSeries ℚ)⁻¹) := by
  have hrange : n - 1 = (n - 2) + 1 := by omega
  rw [← cycleGeometricSeries_eq_inv,
    coeff_cycle_binomial_mul_geometric, oneFaceCycleCoefficient, hrange]

end

end GinibreProducts
