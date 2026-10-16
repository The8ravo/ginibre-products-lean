import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import GinibreProducts.Ribbon.FlagOrbits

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
  | zero =>
      cases k with
      | zero => simp [Nat.stirlingFirst_zero]
      | succ k => simp [Nat.stirlingFirst_zero_succ]
  | succ n ih =>
      cases k with
      | zero => simp [Nat.stirlingFirst_succ_zero]
      | succ k =>
          by_cases hk : k ≤ n
          · have hfirst := ih (k + 1)
            have hsecond := ih k
            rw [Nat.stirlingFirst_succ_succ]
            calc
              (n * Nat.stirlingFirst n (k + 1) + Nat.stirlingFirst n k) *
                  (k + 1).factorial =
                  n * (Nat.stirlingFirst n (k + 1) * (k + 1).factorial) +
                  (k + 1) * (Nat.stirlingFirst n k * k.factorial) := by
                    rw [Nat.factorial_succ]
                    ring
              _ ≤ n * (2 ^ n * n.factorial) +
                    (k + 1) * (2 ^ n * n.factorial) :=
                  Nat.add_le_add (Nat.mul_le_mul_left n hfirst)
                    (Nat.mul_le_mul_left (k + 1) hsecond)
              _ = (n + (k + 1)) * (2 ^ n * n.factorial) := by ring
              _ ≤ (2 * (n + 1)) * (2 ^ n * n.factorial) :=
                  Nat.mul_le_mul_right _ (by omega)
              _ = 2 ^ (n + 1) * (n + 1).factorial := by
                    rw [pow_succ, Nat.factorial_succ]
                    ring
          · have hzero : Nat.stirlingFirst n (k + 1) = 0 :=
              Nat.stirlingFirst_eq_zero_of_lt (by omega)
            have hzero' : Nat.stirlingFirst n k = 0 :=
              Nat.stirlingFirst_eq_zero_of_lt (by omega)
            simp [Nat.stirlingFirst_succ_succ, hzero, hzero']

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
  have hprod : A * (O * (B * C)) ≤ A * (U * A * T) := by
    calc
      A * (O * (B * C)) = (A * O) * (B * C) := by ring
      _ ≤ (R * P * T) * (B * C) := Nat.mul_le_mul_right _ hlabeled
      _ = (R * C) * (P * B) * T := by ring
      _ ≤ (U * A) * A * T := by
        exact Nat.mul_le_mul_right T (Nat.mul_le_mul hrotation hpairing)
      _ = A * (U * A * T) := by ring
  have hcancelA : O * (B * C) ≤ U * A * T :=
    Nat.le_of_mul_le_mul_left hprod hA
  have hfinal : O * (B * C) ≤ (U ^ 2 * H * T) * (B * C) := by
    calc
      O * (B * C) ≤ U * A * T := hcancelA
      _ ≤ U * (U * B * C * H) * T :=
        Nat.mul_le_mul_right T (Nat.mul_le_mul_left U hfactorial)
      _ = (U ^ 2 * H * T) * (B * C) := by ring
  have hBC : 0 < B * C := Nat.mul_pos hB hC
  exact Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_comm] using hfinal) hBC

/-- Every generator-preserving relabeling of a connected flagged map which
fixes a marked flag is the identity. This is the symmetry input for dividing
the count of *labeled* marked descriptions by `(2E)!`. -/
theorem rooted_flag_relabeling_rigid
    {Index Flag : Type*} (S : Ribbon.PermutationSystem Index Flag)
    (hS : S.IsConnected) (relabel : Equiv.Perm Flag)
    (hcommute : ∀ i x, relabel (S.generator i x) =
      S.generator i (relabel x))
    (root : Flag) (hroot : relabel root = root) :
    relabel = Equiv.refl Flag :=
  S.automorphism_eq_refl_of_fixed hS relabel hcommute root hroot

end GinibreProducts.Tails
