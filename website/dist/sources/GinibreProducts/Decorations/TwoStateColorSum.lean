import GinibreProducts.Decorations.CubicMass
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The two-state critical vertex matrix in decreasing, increasing order. -/

set_option autoImplicit false

namespace GinibreProducts.Decorations

open scoped BigOperators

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
  calc
    _ = ∑ c : Fin (K + 1), cubicVertexColorWeight K c.val := by
      apply Finset.sum_congr rfl
      intro c _
      exact criticalVertexMatrix_trace_cube hK (Nat.le_of_lt_succ c.isLt)
    _ = _ := cubic_vertex_color_mass_fin K hK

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
  calc
    _ = ∑ colors : V → Fin (K + 1), ∏ v, cubicVertexColorWeight K (colors v).val := by
      apply Finset.sum_congr rfl
      intro colors _
      apply Finset.prod_congr rfl
      intro v _
      have hc : (colors v).val ≤ K := Nat.le_of_lt_succ (colors v).isLt
      rw [criticalVertexSignSum_eq_trace hK hc, criticalVertexMatrix_trace_cube hK hc]
    _ = _ := cubic_color_mass K hK

end GinibreProducts.Decorations
