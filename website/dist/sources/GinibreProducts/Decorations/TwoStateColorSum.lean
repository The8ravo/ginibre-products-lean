import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The two-state vertex matrix and its exact color-and-sign sum. -/

set_option autoImplicit false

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
  simp_rw [cubicVertexColorWeight, show ∀ c : ℕ,
    3 * (c : ℝ) * ((K : ℝ) - c) / (K : ℝ) =
      (3 / (K : ℝ)) * ((c : ℝ) * ((K : ℝ) - c)) by intro; ring]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_color_product]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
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
  rw [← Fintype.prod_sum (fun (_v : V) (c : Fin (K + 1)) => cubicVertexColorWeight K c.val)]
  simp only [cubic_vertex_color_mass_fin K hK, Finset.prod_const, Finset.card_univ]

/-- The critical corner weight, with half of each adjacent endpoint weight. -/
noncomputable def criticalVertexMatrix (K c : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let b := Real.sqrt (((K : ℝ) + 1) * c * ((K : ℝ) - c))
  !![(c : ℝ) / K, b / K; b / K, ((K : ℝ) - c) / K]

/-- Entrywise multipliers for pointing a corner, in the same sign order. -/
def cornerSlotMatrix (K c : ℕ) : Matrix (Fin 2) (Fin 2) ℕ :=
  !![K - c + 1, 1; 1, c + 1]

private theorem offDiag_mul_self (K c : ℕ) (hc : c ≤ K) :
    (Real.sqrt (((K : ℝ) + 1) * c * ((K : ℝ) - c)) / (K : ℝ)) *
      (Real.sqrt (((K : ℝ) + 1) * c * ((K : ℝ) - c)) / (K : ℝ)) =
      (((K : ℝ) + 1) * c * ((K : ℝ) - c)) / (K : ℝ) ^ 2 := by
  have hkc : (c : ℝ) ≤ K := Nat.cast_le.mpr hc
  rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity), pow_two]

/-- A marked corner replaces its critical matrix by its square. -/
theorem criticalVertexMatrix_sq {K c : ℕ} (hK : 0 < K) (hc : c ≤ K)
    (i j : Fin 2) :
    (criticalVertexMatrix K c ^ 2) i j =
      (cornerSlotMatrix K c i j : ℝ) * criticalVertexMatrix K c i j := by
  have hk : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  fin_cases i <;> fin_cases j <;>
    simp [criticalVertexMatrix, cornerSlotMatrix, pow_two, Matrix.mul_apply, Fin.sum_univ_two,
      Nat.cast_sub hc, offDiag_mul_self K c hc] <;> field_simp <;> ring

/-- Both types of typical vertices have the same cubic trace weight. -/
theorem criticalVertexMatrix_trace_cube {K c : ℕ} (hK : 0 < K) (hc : c ≤ K) :
    Matrix.trace (criticalVertexMatrix K c ^ 3) = cubicVertexColorWeight K c := by
  have hk : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, criticalVertexMatrix_sq hK hc]
  simp [criticalVertexMatrix, cornerSlotMatrix, Nat.cast_sub hc, offDiag_mul_self K c hc,
    cubicVertexColorWeight]
  field_simp
  ring

/-- Summing the critical matrix trace over all vertex colors. -/
theorem criticalVertexMatrix_trace_sum {K : ℕ} (hK : 0 < K) :
    (∑ c : Fin (K + 1), Matrix.trace (criticalVertexMatrix K c.val ^ 3)) =
      ((K : ℝ) + 1) ^ 2 / 2 := by
  have h (c : Fin (K + 1)) :=
    criticalVertexMatrix_trace_cube hK (Nat.le_of_lt_succ c.isLt)
  simpa only [h] using cubic_vertex_color_mass_fin K hK

/-- The sum over outward signs at one typical vertex. Its unique mark, if
present, belongs to the first corner in the cyclic order. -/
noncomputable def criticalVertexSignSum (K c : ℕ) (marked : Bool) : ℝ :=
  let B := criticalVertexMatrix K c
  if marked then
    ∑ i : Fin 2, ∑ j : Fin 2, (cornerSlotMatrix K c i j : ℝ) * B i j * B j i
  else
    ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, B i j * B j k * B k i

theorem criticalVertexSignSum_eq_trace {K c : ℕ} (hK : 0 < K) (hc : c ≤ K)
    (marked : Bool) :
    criticalVertexSignSum K c marked = Matrix.trace (criticalVertexMatrix K c ^ 3) := by
  let B := criticalVertexMatrix K c
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ]
  change criticalVertexSignSum K c marked = Matrix.trace (B ^ 2 * B)
  cases marked
  · simp only [criticalVertexSignSum, Bool.false_eq_true, if_false, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  · simp only [criticalVertexSignSum, if_true, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      show ∀ i j : Fin 2, (B ^ 2) i j = (cornerSlotMatrix K c i j : ℝ) * B i j
        from criticalVertexMatrix_sq hK hc]
    rfl

/-- The color-and-sign sum for a family of typical vertices. Edges have
already contributed their factored endpoint weights to the corner matrices. -/
theorem criticalGraphColorSum {V : Type*} [Fintype V] [DecidableEq V]
    {K : ℕ} (hK : 0 < K) (marked : V → Bool) :
    (∑ colors : V → Fin (K + 1),
      ∏ v, criticalVertexSignSum K (colors v).val (marked v)) =
        (((K : ℝ) + 1) ^ 2 / 2) ^ Fintype.card V := by
  have h (c : Fin (K + 1)) (b : Bool) :
      criticalVertexSignSum K c.val b = cubicVertexColorWeight K c.val :=
    (criticalVertexSignSum_eq_trace hK (Nat.le_of_lt_succ c.isLt) b).trans
      (criticalVertexMatrix_trace_cube hK (Nat.le_of_lt_succ c.isLt))
  simpa only [h] using cubic_color_mass (V := V) K hK

end GinibreProducts.Decorations
