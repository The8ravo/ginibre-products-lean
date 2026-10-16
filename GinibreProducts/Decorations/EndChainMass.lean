import GinibreProducts.Ribbon.CornerFactors
import GinibreProducts.Series.ChainCriticalMass
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Exact critical masses of the literal end-chain corner lists

Terminal lower colors are summed with the endpoint mass of the actual chain
kernel.  Increasing upper colors are enumerated in reverse order: `t` denotes
the upper color `K-t`.  This lists each admissible upper color exactly once.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations

noncomputable section

open Ribbon.CornerFactors

/-- Increasing upper color `K-t`, followed by a lower color below it. -/
abbrev IncreasingEndData (K c : ℕ) := Σ t : Fin (K - c), Fin (K - t.val)

/-- The actual finite choices of first direction and end-chain colors. -/
abbrev EndChainData (K c : ℕ) := (Fin c) ⊕ IncreasingEndData K c

/-- `true` is a decreasing first step, and `false` is an increasing one. -/
def endChainIsDecreasing {K c : ℕ} : EndChainData K c → Bool
  | .inl _ => true
  | .inr _ => false

theorem endChain_decreasing_color_pos {K c : ℕ} (e : EndChainData K c)
    (he : endChainIsDecreasing e = true) : 0 < c := by
  cases e with
  | inl i => exact lt_of_le_of_lt (Nat.zero_le _) i.isLt
  | inr x => simp [endChainIsDecreasing] at he

theorem endChain_increasing_color_lt {K c : ℕ} (e : EndChainData K c)
    (he : endChainIsDecreasing e = false) : c < K := by
  cases e with
  | inl i => simp [endChainIsDecreasing] at he
  | inr x => have hx := x.1.isLt; omega

theorem increasingEndData_upper_bounds {K c : ℕ} (x : IncreasingEndData K c) :
    c < K - x.1.val ∧ K - x.1.val ≤ K := by
  have hx := x.1.isLt
  omega

/-- One-based distance `K-i` of a terminal lower color `i`. -/
def terminalLowerMass (K i : ℕ) : ℝ :=
  chainEndpointMass (rho K) (tau K) (K - i)

/-- The terminal factor is the endpoint mass already used by the actual
singular chain multiplier. -/
theorem terminalLowerMass_eq_endpointMass {K i : ℕ} (hi : i < K) :
    terminalLowerMass K i = endpointMass K ⟨K - i - 1, by omega⟩ := by
  unfold terminalLowerMass endpointMass
  change chainEndpointMass (rho K) (tau K) (K - i) =
    chainEndpointMass (rho K) (tau K) ((K - i - 1) + 1)
  have he : K - i = (K - i - 1) + 1 := by omega
  exact congrArg (chainEndpointMass (rho K) (tau K)) he

/-- Critical product over the literal decreasing end-chain corner list,
including the genuine singular endpoint factor. -/
def decreasingEndWeight (K c i : ℕ) : ℝ :=
  pieceFactor K (rho K) (rho K) (tau K) (tau K) (decreasingEndCorners c i) *
    terminalLowerMass K i

/-- Critical product over the literal increasing end-chain corner list. -/
def increasingEndWeight (K c j i : ℕ) : ℝ :=
  pieceFactor K (rho K) (rho K) (tau K) (tau K) (increasingEndCorners c j i) *
    terminalLowerMass K i

def endChainWeight (K c : ℕ) : EndChainData K c → ℝ
  | .inl i => decreasingEndWeight K c i.val
  | .inr x => increasingEndWeight K c (K - x.1.val) x.2.val

def decreasingEndMass (K c : ℕ) : ℝ :=
  ∑ i : Fin c, decreasingEndWeight K c i.val

def increasingEndMass (K c : ℕ) : ℝ :=
  ∑ x : IncreasingEndData K c, increasingEndWeight K c (K - x.1.val) x.2.val

theorem endChainWeight_sum (K c : ℕ) :
    (∑ e : EndChainData K c, endChainWeight K c e) =
      decreasingEndMass K c + increasingEndMass K c := by
  rw [Fintype.sum_sum_type]
  rfl

/-- Sum an arbitrary function of the actual first direction while retaining
the complete finite end-chain weights. -/
theorem endChainWeight_direction_sum (K c : ℕ) (f : Bool → ℝ) :
    (∑ e : EndChainData K c, endChainWeight K c e * f (endChainIsDecreasing e)) =
      decreasingEndMass K c * f true + increasingEndMass K c * f false := by
  rw [Fintype.sum_sum_type]
  change (∑ i : Fin c, decreasingEndWeight K c i.val * f true) +
      (∑ x : IncreasingEndData K c,
        increasingEndWeight K c (K - x.1.val) x.2.val * f false) = _
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  rfl

theorem endChainWeight_nonneg {K c : ℕ} (hK : 0 < K) (e : EndChainData K c) :
    0 ≤ endChainWeight K c e := by
  have hρ := (rho_pos hK).le
  have hτ := (tau_pos hK).le
  have hpiece (cs : List Corner) :
      0 ≤ pieceFactor K (rho K) (rho K) (tau K) (tau K) cs := by
    rw [pieceFactor_eq_counts]
    exact mul_nonneg (pow_nonneg (mul_nonneg hρ hρ) _)
      (pow_nonneg (mul_nonneg hτ hτ) _)
  have hterminal (i : ℕ) : 0 ≤ terminalLowerMass K i := by
    unfold terminalLowerMass chainEndpointMass
    exact mul_nonneg (mul_nonneg hρ (Nat.cast_nonneg _)) (pow_nonneg hτ _)
  cases e with
  | inl i => exact mul_nonneg (hpiece _) (hterminal _)
  | inr x => exact mul_nonneg (hpiece _) (hterminal _)

/-- The finite arithmetico-geometric sum used in both end directions. -/
theorem terminal_color_power_sum {K c : ℕ} (hK : 0 < K) (hc : c ≤ K) :
    (∑ i ∈ Finset.range c, ((K - i : ℕ) : ℝ) * tau K ^ (K - i)) =
      (K : ℝ) * (c : ℝ) * tau K ^ (K - c + 1) := by
  have hk : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  have hτ : (K : ℝ) * tau K = (K : ℝ) + 1 := by
    unfold tau
    field_simp [hk] <;> ring
  revert hc
  induction c with
  | zero => intro _; simp
  | succ c ih =>
      intro hs
      have hc : c ≤ K := by omega
      have hnext : K - (c + 1) + 1 = K - c := by omega
      rw [Finset.sum_range_succ, ih hc]
      rw [hnext, pow_succ, Nat.cast_sub hc, Nat.cast_add, Nat.cast_one]
      calc
        _ = (((K : ℝ) * tau K) * (c : ℝ) + ((K : ℝ) - c)) *
            tau K ^ (K - c) := by ring
        _ = _ := by rw [hτ]; ring

theorem decreasingEndWeight_eq {K c i : ℕ} (hi : i < c) :
    decreasingEndWeight K c i =
      tau K ^ (2 * c) * rho K * ((K - i : ℕ) : ℝ) * tau K ^ (K - i) := by
  unfold decreasingEndWeight terminalLowerMass chainEndpointMass
  rw [decreasingEnd_factor hi, ← pow_two, ← pow_mul]
  ring

/-- Exact decreasing-end sum, derived from the literal corner list. -/
theorem decreasingEndMass_eq {K c : ℕ} (hK : 0 < K) (hc : c ≤ K) :
    decreasingEndMass K c = (c : ℝ) * tau K ^ c := by
  have hk : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  have he : 2 * c + (K - c + 1) = (K + 1) + c := by omega
  calc
    decreasingEndMass K c = (tau K ^ (2 * c) * rho K) *
        (∑ i ∈ Finset.range c, ((K - i : ℕ) : ℝ) * tau K ^ (K - i)) := by
      unfold decreasingEndMass
      rw [Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [decreasingEndWeight_eq (Finset.mem_range.mp hi)]
      ring
    _ = (tau K ^ (2 * c) * rho K) *
        ((K : ℝ) * (c : ℝ) * tau K ^ (K - c + 1)) := by
      rw [terminal_color_power_sum hK hc]
    _ = (c : ℝ) * (K : ℝ) * rho K *
        (tau K ^ (2 * c) * tau K ^ (K - c + 1)) := by ring
    _ = (c : ℝ) * ((K : ℝ) * (rho K * tau K ^ (K + 1))) * tau K ^ c := by
      rw [← pow_add, he, pow_add]
      ring
    _ = _ := by rw [rho_mul_tau_pow hK]; field_simp [hk]

/-- Once the upper color is fixed, the increasing list has a common factor
times the decreasing list started at that upper color. -/
theorem increasingEndWeight_eq_factor {K c j i : ℕ}
    (hc : c < j) (hi : i < j) (hj : j ≤ K) :
    increasingEndWeight K c j i =
      (rho K ^ 2 * tau K ^ (2 * (K - c))) * decreasingEndWeight K j i := by
  have he : K + j - c = (K - c) + j := by omega
  unfold increasingEndWeight decreasingEndWeight
  rw [increasingEnd_factor hc hi hj, decreasingEnd_factor hi, he, pow_add]
  rw [← pow_two (tau K), ← pow_mul]
  ring

/-- The nested finite upper- and lower-color sum before its last critical
normalization. -/
theorem increasingEndMass_eq_factor {K c : ℕ} (hK : 0 < K) (hc : c ≤ K) :
    increasingEndMass K c = (rho K ^ 2 * tau K ^ (2 * (K - c))) *
      ((K : ℝ) * ((K - c : ℕ) : ℝ) * tau K ^ (c + 1)) := by
  have he : K - (K - c) + 1 = c + 1 := by omega
  calc
    increasingEndMass K c = (rho K ^ 2 * tau K ^ (2 * (K - c))) *
        (∑ t : Fin (K - c), decreasingEndMass K (K - t.val)) := by
      unfold increasingEndMass
      rw [Fintype.sum_sigma, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      rw [decreasingEndMass, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply increasingEndWeight_eq_factor _ i.isLt (Nat.sub_le _ _)
      have ht' := t.isLt
      omega
    _ = (rho K ^ 2 * tau K ^ (2 * (K - c))) *
        (∑ t : Fin (K - c), ((K - t.val : ℕ) : ℝ) * tau K ^ (K - t.val)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      exact decreasingEndMass_eq hK (Nat.sub_le _ _)
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range
        (fun t : ℕ => ((K - t : ℕ) : ℝ) * tau K ^ (K - t)),
        terminal_color_power_sum hK (Nat.sub_le _ _), he]

/-- Exact increasing-end sum, including both finite color choices and the
actual endpoint mass.  The inverse is the manuscript's negative power. -/
theorem increasingEndMass_eq {K c : ℕ} (hK : 0 < K) (hc : c ≤ K) :
    increasingEndMass K c =
      (((K : ℝ) - c) / (K : ℝ)) * (tau K ^ (c + 1))⁻¹ := by
  have hk : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  have ht : tau K ^ (c + 1) ≠ 0 := pow_ne_zero _ (tau_pos hK).ne'
  have he : (2 * (K - c) + (c + 1)) + (c + 1) = (K + 1) * 2 := by omega
  change increasingEndMass K c = (((K : ℝ) - c) / (K : ℝ)) / tau K ^ (c + 1)
  apply (eq_div_iff ht).2
  rw [increasingEndMass_eq_factor hK hc]
  calc
    _ = rho K ^ 2 * (K : ℝ) * ((K - c : ℕ) : ℝ) *
        ((tau K ^ (2 * (K - c)) * tau K ^ (c + 1)) * tau K ^ (c + 1)) := by ring
    _ = (rho K * tau K ^ (K + 1)) ^ 2 * (K : ℝ) * ((K - c : ℕ) : ℝ) := by
      rw [← pow_add, ← pow_add, he, pow_mul, mul_pow]
      ring
    _ = _ := by
      rw [rho_mul_tau_pow hK, Nat.cast_sub hc]
      field_simp [hk]

end

end GinibreProducts.Decorations
