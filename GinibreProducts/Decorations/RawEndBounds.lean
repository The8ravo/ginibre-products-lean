import GinibreProducts.Decorations.SideFiniteFactors
import GinibreProducts.Decorations.CriticalTreeBounds

/-!
# Uniform raw end-chain color masses

The weights below are the literal two-side corner products.  They exclude
the singular endpoint mass, so the bounds also apply to regular chain
entries.  Every increasing end has one upper turn; its two critical root
marks pay for its finite upper- and lower-color choices.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations

noncomputable section

open Ribbon.CornerFactors

/-- The actual finite end-chain product before inserting an endpoint mass. -/
def rawEndWeight (K c : ℕ) (e : EndChainData K c) : ℝ :=
  pieceFactor K (rho K) (rho K) (tau K) (tau K) (endChainCorners e)

def rawDecreasingEndMass (K c : ℕ) : ℝ :=
  ∑ i : Fin c, rawEndWeight K c (.inl i)

def rawIncreasingEndMass (K c : ℕ) : ℝ :=
  ∑ x : IncreasingEndData K c, rawEndWeight K c (.inr x)

/-- The first-step convention agrees with `endChainIsDecreasing`. -/
def rawEndDirectionMass (K c : ℕ) (a : Bool) : ℝ :=
  if a then rawDecreasingEndMass K c else rawIncreasingEndMass K c

@[simp] theorem rawEndDirectionMass_true (K c : ℕ) :
    rawEndDirectionMass K c true = rawDecreasingEndMass K c := rfl

@[simp] theorem rawEndDirectionMass_false (K c : ℕ) :
    rawEndDirectionMass K c false = rawIncreasingEndMass K c := rfl

/-- The direction mass is the sum over the actual end-data fiber of that
direction, including every upper and terminal color choice. -/
theorem rawEndDirectionMass_eq_sum_subtype (K c : ℕ) (a : Bool) :
    rawEndDirectionMass K c a =
      ∑ e : {e : EndChainData K c // endChainIsDecreasing e = a},
        rawEndWeight K c e.val := by
  classical
  have hsub : (∑ e : {e : EndChainData K c // endChainIsDecreasing e = a},
      rawEndWeight K c e.val) =
      ∑ e : EndChainData K c,
        if endChainIsDecreasing e = a then rawEndWeight K c e else 0 := by
    calc
      _ = ∑ e ∈ Finset.univ.filter (fun e => endChainIsDecreasing e = a),
          rawEndWeight K c e :=
        (Finset.sum_subtype _ (fun _ => by simp) _).symm
      _ = _ := by rw [Finset.sum_filter]
  rw [hsub, Fintype.sum_sum_type]
  cases a <;> simp [rawEndDirectionMass, rawDecreasingEndMass,
    rawIncreasingEndMass, endChainIsDecreasing]

/-- The raw and endpoint factors multiply to the previously defined
genuine singular end weight. -/
theorem endChainWeight_eq_rawEndWeight {K c : ℕ} (e : EndChainData K c) :
    endChainWeight K c e = rawEndWeight K c e *
      terminalLowerMass K (endChainTerminalColor e) :=
  endChainWeight_eq_corner_product e

theorem rawEndWeight_eq_monomial {K c : ℕ} (e : EndChainData K c) :
    rawEndWeight K c e = rho K ^ (2 * upperCount (endChainCorners e)) *
      tau K ^ (2 * exposedCount K (endChainCorners e)) := by
  unfold rawEndWeight
  rw [pieceFactor_eq_counts, ← pow_two (rho K), ← pow_mul,
    ← pow_two (tau K), ← pow_mul]

theorem rawEndWeight_nonneg {K c : ℕ} (hK : 0 < K) (e : EndChainData K c) :
    0 ≤ rawEndWeight K c e := by
  rw [rawEndWeight_eq_monomial]
  exact mul_nonneg (pow_nonneg (rho_pos hK).le _) (pow_nonneg (tau_pos hK).le _)

/-- Literal end lists have at most `2K` exposed slots, on each side. -/
theorem rawEndWeight_le_upper_mass {K c : ℕ} (hK : 0 < K) (hc : c ≤ K)
    (e : EndChainData K c) :
    rawEndWeight K c e ≤
      rho K ^ (2 * upperCount (endChainCorners e)) * Real.exp 8 := by
  have he := endChain_exposedCount_le hc e
  have hν : 2 * exposedCount K (endChainCorners e) ≤ 4 * (K + 1) := by omega
  have hτ := tau_pow_le_exp_two_mul (C := 4) hK hν
  have hτ' : tau K ^ (2 * exposedCount K (endChainCorners e)) ≤ Real.exp 8 := by
    convert hτ using 1 <;> norm_num
  rw [rawEndWeight_eq_monomial]
  exact mul_le_mul_of_nonneg_left hτ' (pow_nonneg (rho_pos hK).le _)

theorem rawDecreasingEndWeight_bound {K c : ℕ} (hK : 0 < K) (hc : c ≤ K)
    (i : Fin c) : rawEndWeight K c (.inl i) ≤ Real.exp 8 := by
  simpa only [endChainCorners, decreasingEnd_upperCount, Nat.mul_zero,
    pow_zero, one_mul] using rawEndWeight_le_upper_mass hK hc (.inl i)

theorem rawIncreasingEndWeight_bound {K c : ℕ} (hK : 0 < K) (hc : c ≤ K)
    (x : IncreasingEndData K c) :
    rawEndWeight K c (.inr x) ≤ rho K ^ 2 * Real.exp 8 := by
  simpa only [endChainCorners, increasingEnd_upperCount, Nat.mul_one]
    using rawEndWeight_le_upper_mass hK hc (.inr x)

/-- Upper-color/lower-color pairs form an actual finite sigma type. -/
theorem card_increasingEndData_le (K c : ℕ) :
    Fintype.card (IncreasingEndData K c) ≤ (K + 1) ^ 2 := by
  classical
  calc
    Fintype.card (IncreasingEndData K c) =
        ∑ t : Fin (K - c), (K - t.val) := by
      simp only [IncreasingEndData, Fintype.card_sigma, Fintype.card_fin]
    _ ≤ ∑ _t : Fin (K - c), K :=
      Finset.sum_le_sum fun t _ => Nat.sub_le K t.val
    _ = (K - c) * K := by simp
    _ ≤ (K + 1) * (K + 1) := Nat.mul_le_mul (by omega) (by omega)
    _ = (K + 1) ^ 2 := (pow_two _).symm

theorem card_increasingEndData_real_le (K c : ℕ) :
    (Fintype.card (IncreasingEndData K c) : ℝ) ≤ ((K : ℝ) + 1) ^ 2 := by
  have hcard : (Fintype.card (IncreasingEndData K c) : ℝ) ≤
      (((K + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr (card_increasingEndData_le K c)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hcard

/-- A decreasing end has `c` terminal lower-color choices and no upper
turn; all its tree factors cost an absolute constant. -/
theorem rawDecreasingEndMass_bound {K c : ℕ} (hK : 0 < K) (hc : c ≤ K) :
    rawDecreasingEndMass K c ≤ Real.exp 8 * ((K : ℝ) + 1) := by
  calc
    rawDecreasingEndMass K c ≤ ∑ _i : Fin c, Real.exp 8 :=
      Finset.sum_le_sum fun i _ => rawDecreasingEndWeight_bound hK hc i
    _ = Real.exp 8 * (c : ℝ) := by simp [mul_comm]
    _ ≤ Real.exp 8 * ((K : ℝ) + 1) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact (Nat.cast_le.mpr hc).trans (le_add_of_nonneg_right zero_le_one)

/-- The two root marks of an increasing end pay for its at most
`(K+1)^2` actual upper/lower-color choices. -/
theorem rawIncreasingEndMass_bound {K c : ℕ} (hK : 0 < K) (hc : c ≤ K) :
    rawIncreasingEndMass K c ≤ Real.exp 8 := by
  have hM : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hρ : ((K : ℝ) + 1) * rho K ≤ 1 := by
    have h := (le_div_iff₀ hM).mp (rho_le_inverse_colorCount hK)
    simpa only [mul_comm] using h
  have hs : ((K : ℝ) + 1) ^ 2 * rho K ^ 2 ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg hM.le (rho_pos hK).le) hρ
  calc
    rawIncreasingEndMass K c ≤
        ∑ _x : IncreasingEndData K c, rho K ^ 2 * Real.exp 8 :=
      Finset.sum_le_sum fun x _ => rawIncreasingEndWeight_bound hK hc x
    _ = (Fintype.card (IncreasingEndData K c) : ℝ) * rho K ^ 2 * Real.exp 8 := by
      simp [mul_assoc]
    _ ≤ ((K : ℝ) + 1) ^ 2 * rho K ^ 2 * Real.exp 8 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (card_increasingEndData_real_le K c) (sq_nonneg _))
        (Real.exp_pos _).le
    _ ≤ 1 * Real.exp 8 := mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
    _ = Real.exp 8 := one_mul _

theorem rawEndDirectionMass_nonneg {K c : ℕ} (hK : 0 < K) (a : Bool) :
    0 ≤ rawEndDirectionMass K c a := by
  cases a with
  | false =>
      change 0 ≤ ∑ e : IncreasingEndData K c, rawEndWeight K c (.inr e)
      exact Finset.sum_nonneg fun e _ => rawEndWeight_nonneg hK (.inr e)
  | true =>
      change 0 ≤ ∑ i : Fin c, rawEndWeight K c (.inl i)
      exact Finset.sum_nonneg fun i _ => rawEndWeight_nonneg hK (.inl i)

/-- One uniform bound in the actual first-step convention. -/
theorem rawEndDirectionMass_bound {K c : ℕ} (hK : 0 < K) (hc : c ≤ K) (a : Bool) :
    rawEndDirectionMass K c a ≤ Real.exp 8 * (if a then ((K : ℝ) + 1) else 1) := by
  cases a
  · simpa [rawEndDirectionMass] using rawIncreasingEndMass_bound hK hc
  · simpa [rawEndDirectionMass] using rawDecreasingEndMass_bound hK hc

/-- Functions of the direction split over the actual two finite end-data
types; no singular endpoint mass is inserted in this identity. -/
theorem rawEndWeight_direction_sum (K c : ℕ) (f : Bool → ℝ) :
    (∑ e : EndChainData K c, rawEndWeight K c e * f (endChainIsDecreasing e)) =
      rawDecreasingEndMass K c * f true + rawIncreasingEndMass K c * f false := by
  rw [Fintype.sum_sum_type]
  change (∑ i : Fin c, rawEndWeight K c (.inl i) * f true) +
      (∑ x : IncreasingEndData K c, rawEndWeight K c (.inr x) * f false) = _
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  rfl

end

end GinibreProducts.Decorations
