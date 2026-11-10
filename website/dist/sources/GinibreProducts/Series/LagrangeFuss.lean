import GinibreProducts.Series.FussCoefficients

import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.LinearCombination

/-!
# Lagrange coefficients for the constructed Fuss--Catalan tree series

This proof uses the established coefficients of every power of the actual
tree series.  Substitution is expanded into a finite sum at each degree; the
monomial identity then follows by cancelling the positive integer `K + 1` in
the denominator-free Fuss coefficient formula.
-/

set_option autoImplicit false

namespace GinibreProducts
noncomputable section
open PowerSeries

/-- The constructed tree series over rational coefficients. -/
def cycleTreeSeries (K : ℕ) : PowerSeries ℚ :=
  fussCatalanSeriesOver ℚ K

theorem cycleTreeSeries_equation (K : ℕ) :
    cycleTreeSeries K =
      1 + PowerSeries.X * cycleTreeSeries K ^ (K + 1) := by
  exact fussCatalanSeriesOver_equation ℚ K

private lemma cycleTreeSeries_sub_one (K : ℕ) :
    cycleTreeSeries K - 1 =
      PowerSeries.X * cycleTreeSeries K ^ (K + 1) := by
  have h := cycleTreeSeries_equation K
  linear_combination h

private lemma cycleTreeSeries_sub_one_constantCoeff (K : ℕ) :
    PowerSeries.constantCoeff (cycleTreeSeries K - 1) = 0 := by
  rw [cycleTreeSeries_sub_one]
  simp

private lemma coeff_cycleTreeSeries_sub_one_pow (K m j : ℕ) :
    coeff (m + j) ((cycleTreeSeries K - 1) ^ j) =
      coeff m (cycleTreeSeries K ^ ((K + 1) * j)) := by
  rw [cycleTreeSeries_sub_one, mul_pow, ← pow_mul]
  simpa only [Nat.add_comm] using
    (PowerSeries.coeff_X_pow_mul (cycleTreeSeries K ^ ((K + 1) * j)) j m)

private lemma cycleTreeSeries_monomial_lagrange (K m j : ℕ) :
    ((m + j : ℕ) : ℚ) * coeff (m + j) ((cycleTreeSeries K - 1) ^ j) =
      (j : ℚ) * (Nat.choose ((K + 1) * (m + j)) m : ℚ) := by
  rw [coeff_cycleTreeSeries_sub_one_pow]
  have hw := coeff_fussCatalanSeriesOver_pow_weighted ℚ K m ((K + 1) * j)
  change (((K + 1) * m + (K + 1) * j : ℕ) : ℚ) *
      coeff m (cycleTreeSeries K ^ ((K + 1) * j)) =
      (((K + 1) * j : ℕ) : ℚ) *
        (Nat.choose ((K + 1) * m + (K + 1) * j) m : ℚ) at hw
  have hi : (K + 1) * m + (K + 1) * j = (K + 1) * (m + j) := by ring
  rw [hi] at hw
  have hq : ((K + 1 : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero K)
  apply mul_left_cancel₀ hq
  calc
    ((K + 1 : ℕ) : ℚ) *
        (((m + j : ℕ) : ℚ) *
          coeff m (cycleTreeSeries K ^ ((K + 1) * j))) =
      (((K + 1) * (m + j) : ℕ) : ℚ) *
        coeff m (cycleTreeSeries K ^ ((K + 1) * j)) := by
          push_cast
          ring
    _ = (((K + 1) * j : ℕ) : ℚ) *
        (Nat.choose ((K + 1) * (m + j)) m : ℚ) := hw
    _ = ((K + 1 : ℕ) : ℚ) *
        ((j : ℚ) * (Nat.choose ((K + 1) * (m + j)) m : ℚ)) := by
          push_cast
          ring

private lemma coeff_one_add_X_pow (d m : ℕ) :
    coeff m ((1 + PowerSeries.X : PowerSeries ℚ) ^ d) =
      (Nat.choose d m : ℚ) := by
  have hp := PowerSeries.binomialSeries_nat (R := ℚ) (A := ℚ) d
  rw [← hp, PowerSeries.binomialSeries_coeff]
  simp [Ring.choose_natCast]

private lemma coeff_subst_cycleTreeSeries_range (K n : ℕ) (H : PowerSeries ℚ) :
    coeff n (H.subst (cycleTreeSeries K - 1)) =
      ∑ j ∈ Finset.range (n + 1),
        coeff j H * coeff n ((cycleTreeSeries K - 1) ^ j) := by
  let T := cycleTreeSeries K - 1
  have hzero : constantCoeff T = 0 := cycleTreeSeries_sub_one_constantCoeff K
  have hsubst : HasSubst T := HasSubst.of_constantCoeff_zero' hzero
  change coeff n (H.subst T) = _
  rw [PowerSeries.coeff_subst' hsubst H n]
  have hsupp :
      Function.support (fun j : ℕ => coeff j H • coeff n (T ^ j)) ⊆
        (Finset.range (n + 1) : Set ℕ) := by
    intro j hj
    by_contra hnot
    have hlt : n < j := by
      have hnotlt : ¬ j < n + 1 := by
        intro hjlt
        exact hnot (Finset.mem_range.mpr hjlt)
      omega
    have hz : coeff n (T ^ j) = 0 := by
      change coeff n ((cycleTreeSeries K - 1) ^ j) = 0
      rw [cycleTreeSeries_sub_one, mul_pow, ← pow_mul,
        PowerSeries.coeff_X_pow_mul']
      simp [not_le.mpr hlt]
    simp [hz] at hj
  rw [finsum_eq_finsetSum_of_support_subset _ hsupp]
  simp only [smul_eq_mul, T]

/-- Lagrange's coefficient identity for substitution at the *constructed*
Fuss--Catalan tree series.  The coefficient on the right is a polynomial
coefficient, so the formula also applies to nonpolynomial `H` degree by
degree. -/
theorem lagrange_cycleTreeSeries (K n : ℕ) (H : PowerSeries ℚ) (hn : 0 < n) :
    (n : ℚ) * coeff n (H.subst (cycleTreeSeries K - 1)) =
      coeff (n - 1)
        ((PowerSeries.derivative ℚ H) *
          (1 + PowerSeries.X) ^ ((K + 1) * n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [coeff_subst_cycleTreeSeries_range]
  have hleft :
      ((m + 1 : ℕ) : ℚ) *
          (∑ j ∈ Finset.range (m + 1 + 1),
            coeff j H * coeff (m + 1) ((cycleTreeSeries K - 1) ^ j)) =
        ∑ i ∈ Finset.range (m + 1),
          coeff (i + 1) H *
            ((i + 1 : ℕ) : ℚ) *
              (Nat.choose ((K + 1) * (m + 1)) (m - i) : ℚ) := by
    rw [Finset.sum_range_succ']
    have hzero : coeff (m + 1) ((cycleTreeSeries K - 1) ^ 0) = 0 := by
      simp
    rw [hzero]
    simp only [mul_zero, add_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have heq : (m - i) + (i + 1) = m + 1 := by omega
    have hm := cycleTreeSeries_monomial_lagrange K (m - i) (i + 1)
    rw [heq] at hm
    calc
      ((m + 1 : ℕ) : ℚ) *
          (coeff (i + 1) H * coeff (m + 1) ((cycleTreeSeries K - 1) ^ (i + 1))) =
        coeff (i + 1) H *
          (((m + 1 : ℕ) : ℚ) *
            coeff (m + 1) ((cycleTreeSeries K - 1) ^ (i + 1))) := by ring
      _ = _ := by rw [hm]; ring
  rw [hleft, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  rw [PowerSeries.coeff_derivative, coeff_one_add_X_pow]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]

end
end GinibreProducts
