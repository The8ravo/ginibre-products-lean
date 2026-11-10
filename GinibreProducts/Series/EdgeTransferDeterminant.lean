import GinibreProducts.Series.EdgeTransfer
import Mathlib.LinearAlgebra.Matrix.Block

namespace GinibreProducts

open scoped Matrix
noncomputable section

variable {R : Type*} [CommRing R]

private def lowerStep (K : ℕ) (c : R) : Matrix (Fin K) (Fin K) R :=
  fun i j => if j.val + 1 = i.val then c else 0

private theorem det_one_sub_lowerStep (K : ℕ) (c : R) :
    (1 - lowerStep K c).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · simp [lowerStep]
  · intro i j hij
    have h : i.val < j.val := hij
    have hne : i ≠ j := ne_of_lt (show i < j from h)
    simp [lowerStep, Matrix.one_apply_ne hne, show j.val + 1 ≠ i.val by omega]

private theorem upper_lower_step (K : ℕ) (c : R) :
    (lowerStep K c)ᵀ * lowerStep K (1 : R) =
      Matrix.diagonal (fun i : Fin K => if i.val + 1 < K then c else 0) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i.val + 1 < K
  · let k : Fin K := ⟨i.val + 1, hi⟩
    rw [Finset.sum_eq_single k]
    · simp [lowerStep, k, hi, Matrix.diagonal_apply, Fin.ext_iff, eq_comm]
    · intro a _ ha
      have hne : i.val + 1 ≠ a.val := fun h => ha (Fin.ext h.symm)
      simp [lowerStep, hne]
    · simp
  · have hne (a : Fin K) : i.val + 1 ≠ a.val := by omega
    simp [lowerStep, hne, hi, Matrix.diagonal_apply]

/-- Eliminating the increasing/decreasing step blocks gives the same tridiagonal
continuant as the lower-turn block operator. -/
theorem edgeTransfer_det (K : ℕ) :
    (1 - edgeTransfer (R := R) K).det =
      chainContinuant K (bivariateFussLeft K) (bivariateFussRight K) := by
  let f : BivariateSeries R := bivariateFussLeft K
  let g : BivariateSeries R := bivariateFussRight K
  let w := f * g
  let q : BivariateSeries R := bivariateU * bivariateV
  let A := 1 - lowerStep K w
  let B := Matrix.diagonal (fun i : Fin K => w ^ (i.val + 1))
  let C := Matrix.diagonal (fun i : Fin K => q * w ^ (K - i.val))
  let D := 1 - (lowerStep K w)ᵀ
  let L := 1 - lowerStep K (1 : BivariateSeries R)
  let e : Fin K ⊕ Fin K ≃ EdgeState K :=
    { toFun := Sum.elim (·, false) (·, true)
      invFun := fun p => if p.2 then Sum.inr p.1 else Sum.inl p.1
      left_inv := by rintro (i | i) <;> rfl
      right_inv := by rintro ⟨i, b⟩; cases b <;> rfl }
  have hblocks : (1 - edgeTransfer (R := R) K).submatrix e e =
      Matrix.fromBlocks A (-B) (-C) D := by
    rw [Matrix.submatrix_sub]
    change (1 : Matrix (EdgeState K) (EdgeState K) (BivariateSeries R)).submatrix e e -
      (edgeTransfer (R := R) K).submatrix e e = _
    rw [Matrix.submatrix_one_equiv]
    apply Matrix.ext
    rintro (i | i) (j | j)
    · simp [e, A, edgeTransfer, lowerStep, Matrix.one_apply, w, f, g]
    · by_cases h : j = i
      · subst j; simp [e, B, edgeTransfer, w, f, g]
      · simp [e, B, edgeTransfer, h, Ne.symm h]
    · by_cases h : j = i
      · subst j; simp [e, C, edgeTransfer, q, w, f, g]
      · simp [e, C, edgeTransfer, h, Ne.symm h]
    · simp [e, D, edgeTransfer, lowerStep, Matrix.one_apply, w, f, g]
  have hBL : B * L = A * B := by
    simp only [A, L, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    congr 1
    apply Matrix.ext
    intro i j
    change (B * lowerStep K (1 : BivariateSeries R)) i j = (lowerStep K w * B) i j
    rw [show B = Matrix.diagonal (fun i : Fin K => w ^ (i.val + 1)) from rfl,
      Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hij : j.val + 1 = i.val
    · simp only [lowerStep, hij, if_true, mul_one]
      rw [← hij, pow_succ']
    · simp [lowerStep, hij]
  have hq : q * w ^ (K + 1) = w - (f + g) + 1 :=
    chainBlock_scalar_of_tree_equations K f g _ _
      (bivariateFussLeft_tree K) (bivariateFussRight_tree K)
  have hCB : C * B = Matrix.diagonal (fun _ : Fin K => q * w ^ (K + 1)) := by
    simp only [C, B, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [mul_assoc, ← pow_add, show K - i.val + (i.val + 1) = K + 1 by omega]
  have hdiag : D * L - C * B = (chainTridiagonal K f g)ᵀ := by
    simp only [D, L, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      upper_lower_step, hCB, hq]
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst j
      have hb : i.val + 1 < K ↔ i.val + 1 ≠ K := by omega
      by_cases hi : i.val + 1 = K <;>
        simp [chainTridiagonal, chainDiagonal, lowerStep, hi, hb, w] <;> ring
    · simp [chainTridiagonal, lowerStep, hij, Ne.symm hij, w]
  have hmul : Matrix.fromBlocks A (-B) (-C) D * Matrix.fromBlocks 1 B 0 L =
      Matrix.fromBlocks A 0 (-C) (D * L - C * B) := by
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero,
      add_zero, Matrix.neg_mul, hBL, add_neg_cancel, sub_eq_add_neg]
    rw [add_comm (-(C * B)) (D * L)]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    det_one_sub_lowerStep, one_mul, mul_one, Matrix.det_fromBlocks_zero₁₂,
    det_one_sub_lowerStep, one_mul, hdiag, Matrix.det_transpose,
    chainTridiagonal_det] at hdet
  rw [← Matrix.det_submatrix_equiv_self e, hblocks, hdet]

theorem edgeTransfer_det_outerConstant (K : ℕ) :
    PowerSeries.constantCoeff (1 - edgeTransfer (R := R) K).det = 1 := by
  rw [edgeTransfer_det]
  exact chainContinuant_map_eq_one_of_left (bivariateFussLeft (R := R) K)
    (bivariateFussRight K) K (PowerSeries.constantCoeff : BivariateSeries R →+* PowerSeries R)
    (constantCoeff_bivariateFussLeft K)

end

end GinibreProducts
