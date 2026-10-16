import GinibreProducts.Tails.MapCount

/-!
The finite arithmetic that turns the independently proved counts of vertex
rotations, edge matchings, twists and face marks into the `C_s^E E^(h+s)`
bound. This module leaves the genuinely combinatorial cardinal estimates as
explicit hypotheses; no map enumeration is postulated here.
-/

set_option autoImplicit false

namespace GinibreProducts.Tails

private theorem four_cube_pow (E : ℕ) :
    (4 ^ E) ^ 2 * 4 ^ E = 64 ^ E := by
  calc
    (4 ^ E) ^ 2 * 4 ^ E = (4 ^ E) ^ 3 := by ring
    _ = (4 ^ 3) ^ E := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm E 3]
    _ = 64 ^ E := by norm_num

/-- Denominator-cleared enumeration input implies the paper's coarse map
bound with an explicit constant. The three cardinal hypotheses are exactly
the vertex-cycle count, matching count, and free-label orbit count. -/
theorem map_count_of_description_bounds
    {E V h s R P O : ℕ} (hEV : V + h = E)
    (hrotation : R * V.factorial ≤ 4 ^ E * (2 * E).factorial)
    (hpairing : P * E.factorial ≤ (2 * E).factorial)
    (hdescriptions : (2 * E).factorial * O ≤
      R * P * (4 ^ E * (4 * E) ^ s)) :
    O ≤ 64 ^ E * 4 ^ s * E ^ (h + s) := by
  have hbase : O ≤ (4 ^ E) ^ 2 * E ^ h * (4 ^ E * (4 * E) ^ s) :=
    orbit_count_transfer
      (Nat.factorial_pos _) (Nat.factorial_pos _) (Nat.factorial_pos _)
      hrotation hpairing hdescriptions (factorial_map_count_bound hEV)
  calc
    O ≤ (4 ^ E) ^ 2 * E ^ h * (4 ^ E * (4 * E) ^ s) := hbase
    _ = ((4 ^ E) ^ 2 * 4 ^ E) * (E ^ h * (4 * E) ^ s) := by ring
    _ = 64 ^ E * (E ^ h * (4 ^ s * E ^ s)) := by
      rw [four_cube_pow, mul_pow]
    _ = 64 ^ E * 4 ^ s * E ^ (h + s) := by
      rw [pow_add]
      ring

/-- For every positive edge count, the fixed-face factor is absorbed into
the exponential constant, as in the stated bound for real ribbon maps. -/
theorem map_count_C_pow
    {E V h s R P O : ℕ} (hE : 0 < E) (hEV : V + h = E)
    (hrotation : R * V.factorial ≤ 4 ^ E * (2 * E).factorial)
    (hpairing : P * E.factorial ≤ (2 * E).factorial)
    (hdescriptions : (2 * E).factorial * O ≤
      R * P * (4 ^ E * (4 * E) ^ s)) :
    O ≤ (64 * 4 ^ s) ^ E * E ^ (h + s) := by
  have hfixed : 4 ^ s ≤ (4 ^ s) ^ E := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (pow_pos (by decide : 0 < (4 : ℕ)) s) hE
  calc
    O ≤ 64 ^ E * 4 ^ s * E ^ (h + s) :=
      map_count_of_description_bounds hEV hrotation hpairing hdescriptions
    _ ≤ 64 ^ E * (4 ^ s) ^ E * E ^ (h + s) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hfixed)
    _ = (64 * 4 ^ s) ^ E * E ^ (h + s) := by rw [mul_pow]

end GinibreProducts.Tails
