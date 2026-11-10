import GinibreProducts.Series.Theta
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.NoncommRing

/-!
# The tridiagonal chain operator

This file treats the polynomial tridiagonal operator in the chain-matrix
calculation. Index `a` is zero-based and corresponds to the reversed
one-based index `a+1` and lower color `K-a-1`.
-/

namespace GinibreProducts

noncomputable section

variable {R : Type*} [CommRing R]

/-- The last diagonal entry incorporates the terminal boundary correction. -/
def chainDiagonal (K a : ℕ) (f g : R) : R :=
  if a + 1 = K then f + g - f * g else f + g

/-- The tridiagonal operator displayed as `H` in the manuscript. -/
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

/-- Reversed block entries, with scalar variables `q=uv` and `p=fg`. -/
def chainBlockEntry (a b : ℕ) (q p : R) : R :=
  q * p ^ (max a b + 1) * thetaLower (min a b + 1) p 1

def chainBlockMatrix (K : ℕ) (q p : R) : Matrix (Fin K) (Fin K) R :=
  fun a b => chainBlockEntry a.val b.val q p

def chainScaleMatrix (K : ℕ) (q p : R) : Matrix (Fin K) (Fin K) R :=
  Matrix.diagonal fun a => q * p ^ (a.val + 1)

def chainTurningMatrix (K : ℕ) (p : R) : Matrix (Fin K) (Fin K) R :=
  Matrix.diagonal fun a => p ^ (K - a.val)

@[simp] theorem chainBlockEntry_zero (b : ℕ) (q p : R) :
    chainBlockEntry 0 b q p = q * p ^ (b + 1) := by
  simp [chainBlockEntry]

/-- Consecutive weighted differences turn the block kernel into a step function. -/
theorem chainBlockEntry_difference (a b : ℕ) (q p : R) :
    chainBlockEntry (a + 1) b q p - p * chainBlockEntry a b q p =
      if a < b then q * p ^ (b + 1) else 0 := by
  by_cases hab : a < b
  · have hle : a ≤ b := by omega
    have hn : a + 1 ≤ b := by omega
    simp only [chainBlockEntry, max_eq_right hle, min_eq_left hle,
      max_eq_right hn, min_eq_left hn, if_pos hab]
    rw [thetaLower_succ_left]
    simp only [one_pow]
    ring
  · have hle : b ≤ a := by omega
    have hn : b ≤ a + 1 := by omega
    simp only [chainBlockEntry, max_eq_left hle, min_eq_right hle,
      max_eq_left hn, min_eq_right hn, if_neg hab]
    rw [show a + 1 + 1 = (a + 1) + 1 by rfl, pow_succ]
    ring

theorem chainBlockEntry_backward_difference (a b : ℕ) (q p : R) :
    chainBlockEntry a b q p -
      (if a = 0 then 0 else p * chainBlockEntry (a - 1) b q p) =
      if a ≤ b then q * p ^ (b + 1) else 0 := by
  by_cases hz : a = 0
  · simp [hz]
  · rw [if_neg hz]
    have h := chainBlockEntry_difference (a - 1) b q p
    simpa only [show a - 1 + 1 = a by omega,
      show a - 1 < b ↔ a ≤ b by omega] using h

/-- The block kernel is the Green kernel for the elementary difference operator. -/
theorem chainBlock_row (K a b : ℕ) (q p : R) (ha : a < K) (hb : b < K) :
    (if a + 1 = K then (1 : R) else p + 1) * chainBlockEntry a b q p -
      (if a = 0 then 0 else p * chainBlockEntry (a - 1) b q p) -
      (if a + 1 < K then chainBlockEntry (a + 1) b q p else 0) =
      if a = b then q * p ^ (a + 1) else 0 := by
  have hprev := chainBlockEntry_backward_difference a b q p
  have hnext := chainBlockEntry_difference a b q p
  by_cases hlast : a + 1 = K
  · simp only [hlast, if_true, Nat.lt_irrefl, if_false, one_mul, sub_zero]
    rw [hprev]
    by_cases heq : a = b
    · simp [heq, ← hlast]
    · have hnot : ¬ a ≤ b := by omega
      simp [hnot, heq]
  · have hlt : a + 1 < K := by omega
    simp only [hlast, if_false, hlt, if_true]
    rcases lt_trichotomy a b with hab | rfl | hba
    · simp only [hab.le, hab, hab.ne, if_true, if_false] at hprev hnext ⊢
      linear_combination hprev - hnext
    · simp only [le_rfl, lt_irrefl, if_true, if_false] at hprev hnext ⊢
      linear_combination hprev - hnext
    · simp only [hba.not_ge, hba.le.not_gt, hba.ne', if_false] at hprev hnext ⊢
      linear_combination hprev - hnext

/-- The two diagonal block factors multiply to a scalar matrix. -/
theorem chainScale_mul_turning (K : ℕ) (q p : R) :
    chainScaleMatrix K q p * chainTurningMatrix K p =
      (q * p ^ (K + 1)) • (1 : Matrix (Fin K) (Fin K) R) := by
  classical
  rw [chainScaleMatrix, chainTurningMatrix, Matrix.diagonal_mul_diagonal]
  ext a b
  have he : (a.val + 1) + (K - a.val) = K + 1 := by omega
  have hp : (q * p ^ (a.val + 1)) * p ^ (K - a.val) = q * p ^ (K + 1) := by
    rw [mul_assoc, ← pow_add, he]
  simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, hp]

/-- The elementary difference operator has determinant one and sends the block
matrix to the diagonal scale matrix. No scalar nonzero hypothesis is needed. -/
theorem chainTridiagonal_one_mul_block (K : ℕ) (q p : R) :
    chainTridiagonal K 1 p * chainBlockMatrix K q p = chainScaleMatrix K q p := by
  classical
  ext a b
  rw [chainTridiagonal_mul_apply]
  have h := chainBlock_row K a.val b.val q p a.isLt b.isLt
  have hd : chainDiagonal K a.val (1 : R) p =
      if a.val + 1 = K then 1 else p + 1 := by
    unfold chainDiagonal
    split_ifs <;> ring
  simpa only [chainBlockMatrix, chainScaleMatrix, Matrix.diagonal_apply,
    hd, one_mul, Fin.ext_iff, dite_eq_ite] using h

private theorem chainTridiagonal_shift (K : ℕ) (f g q : R)
    (hq : q * (f * g) ^ (K + 1) = f * g - (f + g) + 1) :
    chainTridiagonal K f g = chainTridiagonal K 1 (f * g) -
      (q * (f * g) ^ (K + 1)) • (1 : Matrix (Fin K) (Fin K) R) := by
  classical
  ext a b
  simp only [chainTridiagonal, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, one_mul]
  by_cases h : a = b
  · simp only [h, if_true, hq, chainDiagonal, one_mul]
    split_ifs <;> ring
  · simp only [if_neg h, sub_zero]

/-- The tree equations supply exactly the scalar identity in the block bridge. -/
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

/-- The block determinant is the tridiagonal continuant. Exchange the two
block factors and multiply by the elementary difference matrix of determinant one. -/
theorem chainResolvent_det (K : ℕ) (f g q : R)
    (hq : q * (f * g) ^ (K + 1) = f * g - (f + g) + 1) :
    (1 - chainTurningMatrix K (f * g) * chainBlockMatrix K q (f * g)).det =
      chainContinuant K f g := by
  let E := chainTridiagonal K 1 (f * g)
  let B := chainBlockMatrix K q (f * g)
  let D := chainTurningMatrix K (f * g)
  have hE : E.det = 1 := by
    change (chainTridiagonal K 1 (f * g)).det = 1
    rw [chainTridiagonal_det, chainContinuant_one_left]
  have hH : chainTridiagonal K f g = E * (1 - B * D) := by
    rw [chainTridiagonal_shift K f g q hq]
    simp only [E, B, D, mul_sub, mul_one, ← mul_assoc,
      chainTridiagonal_one_mul_block, chainScale_mul_turning]
  calc
    _ = (1 - B * D).det := Matrix.det_one_sub_mul_comm D B
    _ = (E * (1 - B * D)).det := by rw [Matrix.det_mul, hE, one_mul]
    _ = _ := by rw [← hH, chainTridiagonal_det]

end

end GinibreProducts
