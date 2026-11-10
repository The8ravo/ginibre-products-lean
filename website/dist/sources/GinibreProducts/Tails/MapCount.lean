import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.Logic.Relation

/-!
# Counting finite real ribbon-map descriptions

The manuscript's map count starts with `2 E` labeled side occurrences.  This
module records the exact factorial estimate at the end of that argument and
the rigidity that justifies removal of labels for a connected marked map.
The construction and enumeration of vertex-cycle and edge-pairing descriptions
are separate tasks; the bounds here do not assume their cardinalities.
-/

set_option autoImplicit false

namespace GinibreProducts.Tails

/-- An exponential bound for permutations with a prescribed number of cycles.
It holds without a minimum-cycle-length hypothesis, so also bounds the
vertex permutations of reduced maps. This follows from the unsigned Stirling
recurrence and supplies the `4 ^ E` in the manuscript's count. -/
theorem stirlingFirst_mul_factorial_le_two_pow_factorial (n k : ℕ) :
    Nat.stirlingFirst n k * k.factorial ≤ 2 ^ n * n.factorial := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hsecond : (k + 1) * (Nat.stirlingFirst n k * k.factorial) ≤
          (n + 1) * (2 ^ n * n.factorial) := by
        by_cases hk : k ≤ n
        · exact Nat.mul_le_mul (Nat.succ_le_succ hk) (ih k)
        · simp [Nat.stirlingFirst_eq_zero_of_lt (lt_of_not_ge hk)]
      rw [Nat.stirlingFirst_succ_succ]
      calc
        _ = n * (Nat.stirlingFirst n (k + 1) * (k + 1).factorial) +
            (k + 1) * (Nat.stirlingFirst n k * k.factorial) := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.factorial_succ k]
          ac_rfl
        _ ≤ (n + 1) * (2 ^ n * n.factorial) + (n + 1) * (2 ^ n * n.factorial) :=
          add_le_add (Nat.mul_le_mul (Nat.le_succ n) (ih (k + 1))) hsecond
        _ = _ := by rw [pow_succ, Nat.factorial_succ]; ring

/-- At `2 E` labels the universal Stirling bound has the exact exponential
form needed for real vertex-cycle descriptions. -/
theorem stirlingFirst_two_mul_bound (E V : ℕ) :
    Nat.stirlingFirst (2 * E) V * V.factorial ≤
      4 ^ E * (2 * E).factorial := by
  convert stirlingFirst_mul_factorial_le_two_pow_factorial (2 * E) V using 1
  rw [show (4 : ℕ) = 2 ^ 2 by decide, pow_mul]

/-- The last `h` factors in `E!` are bounded by `E ^ h` when `V+h=E`. -/
theorem factorial_ratio_le_pow {E V h : ℕ} (hEV : V + h = E) :
    E.factorial ≤ V.factorial * E ^ h := by
  calc
    E.factorial = V.factorial * (V + 1).ascFactorial h := by
      rw [← hEV, Nat.factorial_mul_ascFactorial]
    _ ≤ V.factorial * (V + h) ^ h :=
      Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add V h)
    _ = V.factorial * E ^ h := by rw [hEV]

/-- The factorial ratio in the real map count, without natural-number division.
This denominator-cleared form is valid even at `E=0`. -/
theorem factorial_map_count_bound {E V h : ℕ} (hEV : V + h = E) :
    (2 * E).factorial ≤
      4 ^ E * E.factorial * V.factorial * E ^ h := by
  have hchoose : (E + E).choose E ≤ 4 ^ E := by
    calc
      (E + E).choose E ≤ 2 ^ (E + E) := Nat.choose_le_two_pow _ _
      _ = 4 ^ E := by
        rw [← two_mul, show (4 : ℕ) = 2 ^ 2 by decide, pow_mul]
  have hratio := factorial_ratio_le_pow hEV
  calc
    (2 * E).factorial = (E + E).choose E * E.factorial * E.factorial := by
      rw [two_mul]
      exact (Nat.add_choose_mul_factorial_mul_factorial E E).symm
    _ ≤ 4 ^ E * E.factorial * E.factorial := by
      gcongr
    _ ≤ 4 ^ E * E.factorial * (V.factorial * E ^ h) := by
      gcongr
    _ = 4 ^ E * E.factorial * V.factorial * E ^ h := by ring

/-- The cancellation step in the map count. `R` counts vertex rotations,
`P` edge matchings, `T` choices of twists and marked oriented flags, and `O`
unlabeled marked maps. The hypotheses are finite cardinal estimates; no
symmetry factor is silently inserted. -/
theorem orbit_count_transfer
    {A B C U T H R P O : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hrotation : R * C ≤ U * A)
    (hpairing : P * B ≤ A)
    (hlabeled : A * O ≤ R * P * T)
    (hfactorial : A ≤ U * B * C * H) :
    O ≤ U ^ 2 * H * T := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos hA (Nat.mul_pos hB hC))
  calc
    A * (B * C) * O = (A * O) * (B * C) := by ac_rfl
    _ ≤ (R * P * T) * (B * C) := Nat.mul_le_mul_right _ hlabeled
    _ = (R * C) * (P * B) * T := by ac_rfl
    _ ≤ (U * A) * A * T := Nat.mul_le_mul_right _ (Nat.mul_le_mul hrotation hpairing)
    _ ≤ (U * A) * (U * B * C * H) * T := by gcongr
    _ = A * (B * C) * (U ^ 2 * H * T) := by ring

end GinibreProducts.Tails
