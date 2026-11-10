import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The elementary color mass at a trivalent vertex

These identities formalize the polynomial calculation following
`critical-level-sum` in the manuscript.  The passage from actual ribbon-graph
end chains and corner factors to this polynomial is a separate obligation.
-/

namespace GinibreProducts.Decorations

open scoped BigOperators

/-- Sum of the first `n` natural numbers, viewed in the reals. -/
theorem sum_range_cast (n : ℕ) :
    (∑ c ∈ Finset.range n, (c : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- The polynomial convolution that enters the color sum. -/
theorem sum_color_product (K : ℕ) :
    (∑ c ∈ Finset.range (K + 1), (c : ℝ) * ((K : ℝ) - c)) =
      (K : ℝ) * ((K : ℝ) - 1) * ((K : ℝ) + 1) / 6 := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ]
      simp only [sub_self, mul_zero, add_zero, Nat.cast_succ]
      have step (c : ℕ) :
          (c : ℝ) * ((K : ℝ) + 1 - c) = (c : ℝ) * ((K : ℝ) - c) + c := by
        ring
      simp_rw [step]
      rw [Finset.sum_add_distrib, ih, sum_range_cast]
      push_cast
      ring

/-- The summed local weight after the eight first-step sign cases are combined. -/
noncomputable def cubicVertexColorWeight (K c : ℕ) : ℝ :=
  1 + 3 * (c : ℝ) * ((K : ℝ) - c) / (K : ℝ)

/-- Exact one-vertex color mass for every positive number of factors. -/
theorem cubic_vertex_color_mass (K : ℕ) (hK : 0 < K) :
    (∑ c ∈ Finset.range (K + 1), cubicVertexColorWeight K c) =
      ((K : ℝ) + 1) ^ 2 / 2 := by
  have hk : (K : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hK)
  calc
    _ = ((K : ℝ) + 1) + 3 / (K : ℝ) *
        (∑ c ∈ Finset.range (K + 1), (c : ℝ) * ((K : ℝ) - c)) := by
      simp only [cubicVertexColorWeight, Finset.sum_add_distrib]
      rw [Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Nat.cast_add, Nat.cast_one]
      congr 1
      apply Finset.sum_congr rfl
      intro c hc
      ring
    _ = _ := by
      rw [sum_color_product]
      field_simp
      ring

/-- The same local identity with the colors represented by a finite type. -/
theorem cubic_vertex_color_mass_fin (K : ℕ) (hK : 0 < K) :
    (∑ c : Fin (K + 1), cubicVertexColorWeight K c.val) =
      ((K : ℝ) + 1) ^ 2 / 2 := by
  simpa only [Fin.sum_univ_eq_sum_range] using cubic_vertex_color_mass K hK

/-- Independent local color choices multiply the one-vertex mass.

This is the algebraic factorization step of `critical-level-sum`. It does not
assert that a graph decoration is equivalent to an independent color choice.
-/
theorem cubic_color_mass {V : Type*} [Fintype V] [DecidableEq V]
    (K : ℕ) (hK : 0 < K) :
    (∑ colors : V → Fin (K + 1),
      ∏ v : V, cubicVertexColorWeight K (colors v).val) =
      (((K : ℝ) + 1) ^ 2 / 2) ^ Fintype.card V := by
  calc
    _ = ∏ _v : V, ∑ c : Fin (K + 1), cubicVertexColorWeight K c.val := by
      exact (Fintype.prod_sum (fun (_v : V) (c : Fin (K + 1)) =>
        cubicVertexColorWeight K c.val)).symm
    _ = _ := by
      simp_rw [cubic_vertex_color_mass_fin K hK]
      simp only [Finset.prod_const, Finset.card_univ]

end GinibreProducts.Decorations




