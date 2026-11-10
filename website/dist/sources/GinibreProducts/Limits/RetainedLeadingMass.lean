import GinibreProducts.Main.TrivalentScaling
import GinibreProducts.Estimates.MarkedCornerAsymptotic

/-! Normalization of the all-singular term on a typical retained diagram. -/

set_option autoImplicit false

namespace GinibreProducts.Limits

noncomputable section

/-- The common scalar in the leading coefficient of a pointed corner. -/
def markedCornerPrefactor (K : ℕ) : ℝ :=
  (Real.sqrt (2 * Real.pi * (K : ℝ) * ((K : ℝ) + 1)))⁻¹

theorem markedCornerPrefactor_pos {K : ℕ} (hK : 0 < K) :
    0 < markedCornerPrefactor K := by
  have hk : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  unfold markedCornerPrefactor
  positivity

private theorem markedCornerPrefactor_sq {K : ℕ} (hK : 0 < K) :
    markedCornerPrefactor K ^ 2 = (2 * Real.pi * (K : ℝ) * ((K : ℝ) + 1))⁻¹ := by
  unfold markedCornerPrefactor
  rw [inv_pow, Real.sq_sqrt (by positivity)]

private theorem marked_factor_cancellation {K : ℕ} (hK : 0 < K) :
    bCoefficientPrefactor K * markedCornerPrefactor K * (((K : ℝ) + 1) ^ 2 / 2) =
      (4 * Real.pi)⁻¹ := by
  have hleft : 0 ≤ bCoefficientPrefactor K * markedCornerPrefactor K *
      (((K : ℝ) + 1) ^ 2 / 2) := by
    exact mul_nonneg (mul_nonneg (bCoefficientPrefactor_pos hK).le
      (markedCornerPrefactor_pos hK).le) (by positivity)
  apply (sq_eq_sq₀ hleft (by positivity)).mp
  rw [mul_pow, mul_pow, bCoefficientPrefactor_sq hK, markedCornerPrefactor_sq hK]
  have hk : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hk1 : (K : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk, hk1, Real.pi_ne_zero]
  ring

/-- The leading scalar after the endpoint and corner colors have been summed.
There is one factor per edge, marked corner, and vertex, respectively. -/
def retainedLeadingMass (K E s V : ℕ) : ℝ :=
  bCoefficientPrefactor K ^ E * markedCornerPrefactor K ^ s *
    (((K : ℝ) + 1) ^ 2 / 2) ^ V

theorem retainedLeadingMass_nonneg {K : ℕ} (hK : 0 < K) (E s V : ℕ) :
    0 ≤ retainedLeadingMass K E s V := by
  unfold retainedLeadingMass
  exact mul_nonneg (mul_nonneg (pow_nonneg (bCoefficientPrefactor_pos hK).le _)
    (pow_nonneg (markedCornerPrefactor_pos hK).le _)) (by positivity)

private theorem retainedLeadingMass_eq {K : ℕ} (hK : 0 < K) (h s : ℕ) :
    retainedLeadingMass K (3 * h + s) s (2 * h + s) =
      (4 * Real.pi) ^ (-(s : ℝ)) *
        (bCoefficientPrefactor K ^ (3 * h) * (((K : ℝ) + 1) ^ 2 / 2) ^ (2 * h)) := by
  calc
    _ = (bCoefficientPrefactor K * markedCornerPrefactor K *
          (((K : ℝ) + 1) ^ 2 / 2)) ^ s *
        (bCoefficientPrefactor K ^ (3 * h) * (((K : ℝ) + 1) ^ 2 / 2) ^ (2 * h)) := by
      simp only [retainedLeadingMass, pow_add, mul_pow]
      ring
    _ = _ := by
      rw [marked_factor_cancellation hK, Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]

/-- The coefficient constant for the typical retained graph, before dividing
by the matrix dimension. -/
theorem retained_leading_cancellation {K : ℕ} (hK : 0 < K) (h s : ℕ) :
    alpha K ^ (3 * (h : ℝ) / 2) * retainedLeadingMass K (3 * h + s) s (2 * h + s) =
      (4 * Real.pi) ^ (-(s : ℝ)) * (8 * Real.pi ^ (3 / 2 : ℝ)) ^ (-(h : ℝ)) := by
  rw [retainedLeadingMass_eq hK]
  calc
    _ = (4 * Real.pi) ^ (-(s : ℝ)) *
        (bCoefficientPrefactor K ^ (3 * h) * (((K : ℝ) + 1) ^ 2 / 2) ^ (2 * h) *
          alpha K ^ (3 * (h : ℝ) / 2)) := by ring
    _ = _ := by rw [trivalent_cancellation_rpow hK]

/-- The complete dimension and edge-scale normalization of the typical term. -/
theorem retained_leading_dimensional_cancellation {N K E s V h : ℕ}
    (hN : 0 < N) (hK : 0 < K) (hE : E = 3 * h + s) (hV : V = 2 * h + s) :
    (N : ℝ) ^ (-(h : ℝ)) * edgeScale N K ^ (((E : ℝ) - s) / 2) *
        retainedLeadingMass K E s V =
      (4 * Real.pi) ^ (-(s : ℝ)) * (8 * Real.pi ^ (3 / 2 : ℝ)) ^ (-(h : ℝ)) := by
  subst E
  subst V
  have hexp : (((3 * h + s : ℕ) : ℝ) - s) / 2 = 3 * (h : ℝ) / 2 := by
    push_cast
    ring
  rw [hexp, retainedLeadingMass_eq hK]
  calc
    _ = (4 * Real.pi) ^ (-(s : ℝ)) *
        ((N : ℝ) ^ (-(h : ℝ)) * edgeScale N K ^ (3 * (h : ℝ) / 2) *
          bCoefficientPrefactor K ^ (3 * h) * (((K : ℝ) + 1) ^ 2 / 2) ^ (2 * h)) := by ring
    _ = _ := by rw [trivalent_dimensional_cancellation_rpow hN hK]

private theorem marked_corner_factor_eq {K d n : ℕ} (hK : 0 < K) (hn : 0 < n) :
    (d : ℝ) / ((K : ℝ) + 1) *
        Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * (n : ℝ))) =
      (d : ℝ) * markedCornerPrefactor K * (n : ℝ) ^ (-1 / 2 : ℝ) := by
  have hk : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hleft : 0 ≤ (d : ℝ) / ((K : ℝ) + 1) *
      Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * (n : ℝ))) := by positivity
  have hright : 0 ≤ (d : ℝ) * markedCornerPrefactor K * (n : ℝ) ^ (-1 / 2 : ℝ) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (markedCornerPrefactor_pos hK).le)
      (Real.rpow_nonneg hn'.le _)
  apply (sq_eq_sq₀ hleft hright).mp
  have hnPow : ((n : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 = (n : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
    norm_num [Real.rpow_neg_one]
  rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow,
    markedCornerPrefactor_sq hK, hnPow]
  have hk1 : (K : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk.ne', hn'.ne', hk1, Real.pi_ne_zero]

open PowerSeries
open Ribbon.CornerFactors

/-- Marked corner coefficient with the scalar and slot multiplicity separated,
as used in the fixed-diagram color sum. -/
theorem marked_sideFactor_prefactor_relative_error {K : ℕ} (hK : 0 < K)
    (c : Ribbon.CornerFactors.Corner) (hc : Ribbon.CornerFactors.Admissible K c)
    (n : ℕ) (hn : 2 ≤ n) :
    |(rho K ^ n * coeff n
        (X * derivative ℝ
          (Ribbon.CornerFactors.sideFactor K X (fussCatalanSeriesOver ℝ K) c))) /
        (Ribbon.CornerFactors.sideFactor K (rho K) (tau K) c *
          ((Ribbon.CornerFactors.exposed K c : ℝ) * markedCornerPrefactor K *
            (n : ℝ) ^ (-1 / 2 : ℝ))) - 1| ≤
      40 / (n : ℝ) := by
  simpa only [marked_corner_factor_eq hK (show 0 < n by omega)] using
    marked_sideFactor_coefficient_relative_error hK c hc n hn

/-- The same relative estimate with the regularized marked lattice weight. -/
theorem marked_sideFactor_prefactor_regularized_relative_error {K : ℕ} (hK : 0 < K)
    (c : Corner) (hc : Admissible K c) (n : ℕ) (hn : 2 ≤ n) :
    |(rho K ^ n * coeff n
        (X * derivative ℝ (sideFactor K X (fussCatalanSeriesOver ℝ K) c))) /
        (sideFactor K (rho K) (tau K) c *
          ((exposed K c : ℝ) * markedCornerPrefactor K *
            ((n : ℝ) + 1) ^ (-1 / 2 : ℝ))) - 1| ≤ 81 / (n : ℝ) := by
  let x : ℝ := (n : ℝ)
  let r := Real.sqrt (1 + 1 / x)
  have hx : 0 < x := Nat.cast_pos.mpr (by omega)
  have hx1 : 1 ≤ x := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n by omega)
  have hy : 0 < x + 1 := by positivity
  have hr1 : 1 ≤ r := by
    have h : 1 ≤ 1 + 1 / x := le_add_of_nonneg_right (by positivity)
    simpa only [r, Real.sqrt_one] using Real.sqrt_le_sqrt h
  have hr_le : r ≤ 1 + 1 / x := by
    have hz : 0 ≤ 1 / x := by positivity
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith, by nlinarith only [hz, sq_nonneg (1 / x)]⟩
  have hr2 : r ≤ 2 := by linarith [div_le_one hx |>.2 hx1]
  have hroot : r * Real.sqrt x = Real.sqrt (x + 1) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 1 + 1 / x)]
    congr 1
    calc
      (1 + 1 / x) * x = x + x / x := by ring
      _ = _ := by rw [div_self hx.ne']
  have hweight : x ^ (-1 / 2 : ℝ) = r * (x + 1) ^ (-1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hx.le, Real.rpow_neg hy.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← hroot]
    field_simp [(lt_of_lt_of_le zero_lt_one hr1).ne', (Real.sqrt_pos.2 hx).ne']
  let A := rho K ^ n * coeff n
    (X * derivative ℝ (sideFactor K X (fussCatalanSeriesOver ℝ K) c))
  let M := sideFactor K (rho K) (tau K) c * ((exposed K c : ℝ) * markedCornerPrefactor K)
  let B := M * (x + 1) ^ (-1 / 2 : ℝ)
  let Q := A / (M * x ^ (-1 / 2 : ℝ))
  have hQ : |Q - 1| ≤ 40 / x := by
    simpa only [Q, A, M, x, mul_assoc] using
      marked_sideFactor_prefactor_relative_error hK c hc n hn
  have hratio : A / B = r * Q := by
    have hdenom : M * x ^ (-1 / 2 : ℝ) = B * r := by dsimp [B]; rw [hweight]; ring
    have hQ' : Q = A / B / r := by
      dsimp [Q]
      rw [hdenom, div_div]
    rw [hQ', mul_comm r, div_mul_cancel₀ _ (lt_of_lt_of_le zero_lt_one hr1).ne']
  have hrerr : |r - 1| ≤ 1 / x := by rw [abs_of_nonneg (sub_nonneg.mpr hr1)]; linarith
  have h := calc
    |A / B - 1| = |r * (Q - 1) + (r - 1)| := by rw [hratio]; congr 1; ring
    _ ≤ |r * (Q - 1)| + |r - 1| := abs_add_le _ _
    _ = r * |Q - 1| + |r - 1| := by rw [abs_mul, abs_of_nonneg (by linarith)]
    _ ≤ 2 * (40 / x) + 1 / x :=
      add_le_add (mul_le_mul hr2 hQ (abs_nonneg _) (by norm_num)) hrerr
    _ = 81 / x := by ring
  simpa only [A, B, M, x, mul_assoc] using h

/-- The uniform marked bound retains the inverse color count in the
monotone passage case. -/
theorem marked_sideFactor_uniform_bound {K : ℕ} (hK : 0 < K)
    (c : Corner) (hc : Admissible K c) (n : ℕ) :
    rho K ^ n * coeff n (X * derivative ℝ (sideFactor K X (fussCatalanSeriesOver ℝ K) c)) ≤
      (24 * fussPowerBoundConstant 1) * sideFactor K (rho K) (tau K) c *
        (if c.passage = .monotone then ((K : ℝ) + 1)⁻¹ else 1) *
          ((n : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
  let C := fussPowerBoundConstant 1
  let W := ((n : ℝ) + 1) ^ (-(1 : ℝ) / 2)
  let critical := sideFactor K (rho K) (tau K) c
  have hC : 0 ≤ C := (fussPowerBoundConstant_pos 1).le
  have hW : 0 ≤ W := Real.rpow_nonneg (by positivity) _
  have hcritical : 0 ≤ critical := by
    exact mul_nonneg (pow_nonneg (rho_pos hK).le _) (pow_nonneg (tau_pos hK).le _)
  have hbound := marked_sideFactor_coefficient_atom_bound hK c n
  change _ ≤ (24 * C) * critical * _ * W
  by_cases hm : c.passage = .monotone
  · have ht : upperIndicator c = 0 := by simp [upperIndicator, hm]
    have hd : exposed K c = 1 := by simp [exposed, hm]
    calc
      _ ≤ (8 * C) * critical * (((K : ℝ) + 1)⁻¹ * W) := by
        simpa only [ht, Nat.cast_zero, ite_self, zero_add, hd, Nat.cast_one, one_div] using hbound
      _ ≤ _ := by
        rw [if_pos hm, mul_assoc ((24 : ℝ) * C * critical)]
        gcongr
        norm_num
  · have hslots : exposed K c ≤ K + 1 := by
      cases c with
      | mk i p => cases p <;> simp only [Admissible, exposed] at * <;> omega
    have hslotRatio : (exposed K c : ℝ) / ((K : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by exact_mod_cast hslots)
    have hturn : upperIndicator c ≤ 1 := by
      cases c with
      | mk i p => cases p <;> simp [upperIndicator]
    have hatom : (if n = 1 then (upperIndicator c : ℝ) else 0) ≤ 2 * W := by
      by_cases hn : n = 1
      · subst n
        simp only [W, Nat.cast_one, one_add_one_eq_two]
        rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring,
          Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
        exact (show (upperIndicator c : ℝ) ≤ 1 by exact_mod_cast hturn).trans
          ((one_le_div (by positivity)).2 ((Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩))
      · rw [if_neg hn]
        exact mul_nonneg (by norm_num) hW
    calc
      _ ≤ (8 * C) * critical *
          ((if n = 1 then (upperIndicator c : ℝ) else 0) +
            (exposed K c : ℝ) / ((K : ℝ) + 1) * W) := hbound
      _ ≤ (8 * C) * critical * (2 * W + 1 * W) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hatom (mul_le_mul_of_nonneg_right hslotRatio hW)) (by positivity)
      _ = _ := by rw [if_neg hm]; ring

end
end GinibreProducts.Limits
