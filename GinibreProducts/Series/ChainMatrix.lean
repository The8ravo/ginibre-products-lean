import GinibreProducts.Series.Theta
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.NoncommRing

/-!
# The tridiagonal chain operator

The tridiagonal operator gives the recurrence for the edge kernel.
Index `a` corresponds to the decreasing endpoint state `(a + 1, a)`.
-/

namespace GinibreProducts

noncomputable section

variable {R : Type*} [CommRing R]

/-- The last diagonal entry incorporates the terminal boundary correction. -/
def chainDiagonal (K a : ℕ) (f g : R) : R :=
  if a + 1 = K then f + g - f * g else f + g

/-- The tridiagonal operator for the edge-kernel recurrence. -/
def chainTridiagonal (K : ℕ) (f g : R) : Matrix (Fin K) (Fin K) R :=
  fun i j => (if i = j then chainDiagonal K i.val f g else 0) -
    (if j.val + 1 = i.val then f * g else 0) -
    (if i.val + 1 = j.val then 1 else 0)

/-- Multiplication by the tridiagonal matrix has precisely three row terms. -/
theorem chainTridiagonal_mul_apply (K : ℕ) (f g : R)
    (X : Matrix (Fin K) (Fin K) R) (i j : Fin K) :
    (chainTridiagonal K f g * X) i j =
      chainDiagonal K i.val f g * X i j -
        (if i.val = 0 then 0 else
          f * g * X ⟨i.val - 1, by omega⟩ j) -
        (if h : i.val + 1 < K then X ⟨i.val + 1, h⟩ j else 0) := by
  classical
  have hprev (k : Fin K) :
      k.val + 1 = i.val ↔ i.val ≠ 0 ∧ k = ⟨i.val - 1, by omega⟩ := by
    rw [Fin.ext_iff]
    change k.val + 1 = i.val ↔ i.val ≠ 0 ∧ k.val = i.val - 1
    omega
  simp only [Matrix.mul_apply, chainTridiagonal, sub_mul, Finset.sum_sub_distrib,
    hprev, ite_mul, zero_mul, one_mul]
  by_cases hn : i.val + 1 < K
  · have hnext (k : Fin K) : i.val + 1 = k.val ↔ k = ⟨i.val + 1, hn⟩ := by
      rw [Fin.ext_iff]
      exact eq_comm
    simp only [hnext, dif_pos hn]
    by_cases hz : i.val = 0 <;> simp [hz]
  · have hnext (k : Fin K) : i.val + 1 ≠ k.val := by omega
    simp only [hnext, dif_neg hn, if_false]
    by_cases hz : i.val = 0 <;> simp [hz]

/-- The tree equations give the scalar identity for the edge kernel. -/
theorem chainBlock_scalar_of_tree_equations (K : ℕ) (f g u v : R)
    (hf : u * f ^ (K + 1) = f - 1)
    (hg : v * g ^ (K + 1) = g - 1) :
    (u * v) * (f * g) ^ (K + 1) = f * g - (f + g) + 1 := by
  rw [mul_pow, mul_mul_mul_comm, hf, hg]
  ring

@[simp] theorem chainTridiagonal_one (f g : R) :
    chainTridiagonal 1 f g 0 0 = f + g - f * g := by
  simp [chainTridiagonal, chainDiagonal]

private theorem chain_det_firstColumn_sparse {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hz : ∀ i : Fin n, M i.succ 0 = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [hz]

private theorem chain_det_firstRow_two {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (hz : ∀ j : Fin n, M 0 j.succ.succ = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det -
      M 0 1 * (M.submatrix Fin.succ (1 : Fin (n + 2)).succAbove).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [hz, Fin.succ_zero_eq_one, sub_eq_add_neg]

/-- Deleting the initial row and column preserves the terminal boundary. -/
theorem chainTridiagonal_principal_shift (n : ℕ) (f g : R) :
    (chainTridiagonal (n + 1) f g).submatrix Fin.succ Fin.succ =
      chainTridiagonal n f g := by
  ext i j
  have hd : (i.val + 1) + 1 = n + 1 ↔ i.val + 1 = n := by omega
  have hl : (j.val + 1) + 1 = i.val + 1 ↔ j.val + 1 = i.val := by omega
  have hu : (i.val + 1) + 1 = j.val + 1 ↔ i.val + 1 = j.val := by omega
  simp only [Matrix.submatrix_apply, chainTridiagonal, chainDiagonal,
    Fin.succ_inj, Fin.val_succ, hd, hl, hu]

/-- The exact determinant recurrence, proved by the two sparse expansions. -/
theorem chainTridiagonal_det_recurrence (n : ℕ) (f g : R) :
    (chainTridiagonal (n + 2) f g).det =
      (f + g) * (chainTridiagonal (n + 1) f g).det -
        f * g * (chainTridiagonal n f g).det := by
  let H := chainTridiagonal (n + 2) f g
  let M := H.submatrix Fin.succ (1 : Fin (n + 2)).succAbove
  have hrow (j : Fin n) : H 0 j.succ.succ = 0 := by
    simp [H, chainTridiagonal, Fin.ext_iff]
  have hcol (i : Fin n) : M i.succ 0 = 0 := by
    simp [M, H, Matrix.submatrix_apply, chainTridiagonal, Fin.ext_iff]
  have hminor : M.submatrix Fin.succ Fin.succ = chainTridiagonal n f g := by
    have he : M.submatrix Fin.succ Fin.succ =
        (H.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ := by
      ext i j
      simp [M, Matrix.submatrix_apply]
    rw [he]
    change ((chainTridiagonal (n + 2) f g).submatrix Fin.succ Fin.succ).submatrix
      Fin.succ Fin.succ = _
    rw [chainTridiagonal_principal_shift (n + 1) f g,
      chainTridiagonal_principal_shift n f g]
  have h00 : H 0 0 = f + g := by
    simp [H, chainTridiagonal, chainDiagonal]
  have h01 : H 0 1 = -1 := by
    simp [H, chainTridiagonal]
  have hm00 : M 0 0 = -(f * g) := by
    simp [M, H, Matrix.submatrix_apply, chainTridiagonal]
  have he := chain_det_firstRow_two H hrow
  rw [h00, h01, show H.submatrix Fin.succ Fin.succ =
    chainTridiagonal (n + 1) f g from chainTridiagonal_principal_shift (n + 1) f g,
    chain_det_firstColumn_sparse M hcol, hm00, hminor] at he
  exact he.trans (by ring)

/-- The full tridiagonal determinant is the continuant polynomial. -/
theorem chainTridiagonal_det (K : ℕ) (f g : R) :
    (chainTridiagonal K f g).det = chainContinuant K f g := by
  induction K using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₀ h₁ =>
    rw [chainTridiagonal_det_recurrence, h₀, h₁, chainContinuant_recurrence]


end

end GinibreProducts
