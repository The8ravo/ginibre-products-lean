import GinibreProducts.Ribbon.CycleBlockContourData
import GinibreProducts.Series.CycleWords
import GinibreProducts.Series.CycleEndToEnd
import Mathlib.Data.Fin.Rev

/-!
# Literal rooted block products and matrix traces

Every upper function is summed independently. Reversing the lower-color
index gives the exact turning-times-block matrix, with a fixed root and
without a quotient of periodic words.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.CycleBlockContourCounting
noncomputable section
attribute [local instance] Classical.propDecidable

open CornerFactors Decorations

variable {K r : ℕ}

def rootedBlockWeight {R : Type*} [CommMonoid R]
    (B : RootedBlockData K r) (u v f g : R) : R :=
  ∏ q : CornerOccurrence B, pairFactor K u v f g (corner B q)

theorem rootedBlockWeight_eq_local {R : Type*} [CommMonoid R]
    (B : RootedBlockData K r) (u v f g : R) :
    rootedBlockWeight B u v f g =
      ∏ t : Fin r, pairFactor K u v f g ⟨(B.lower t).val, .lower⟩ *
        pieceFactor K u v f g
          (blockCorners (B.lower t).val (B.upper t).val.val
            (B.lower (finRotate r t)).val) := by
  change (∏ q : Sigma fun t : Fin r => Fin (localCorners B t).length,
    pairFactor K u v f g ((localCorners B q.1).get q.2)) = _
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro t ht
  calc
    (∏ q : Fin (localCorners B t).length,
        pairFactor K u v f g ((localCorners B t).get q)) =
        ((localCorners B t).map (pairFactor K u v f g)).prod := by
      simpa only [List.get_eq_getElem] using
        (Fin.prod_univ_fun_getElem (localCorners B t) (pairFactor K u v f g))
    _ = _ := rfl

theorem map_rootedBlockWeight {R S : Type*} [CommMonoid R] [CommMonoid S]
    (h : R →* S) (B : RootedBlockData K r) (u v f g : R) :
    h (rootedBlockWeight B u v f g) =
      rootedBlockWeight B (h u) (h v) (h f) (h g) := by
  simp only [rootedBlockWeight, pairFactor, map_prod, map_mul, map_pow]

/-- Enumerate each actual upper color once, in decreasing order. -/
private def literalBlockUpperEquiv {K : ℕ} (i k : Fin K) :
    LiteralBlockUpper K i k ≃ Fin (K - max i.val k.val) where
  toFun j := ⟨K - j.val.val, by
    have hj := j.val.isLt
    have hij := j.property.1
    have hkj := j.property.2
    omega⟩
  invFun t := ⟨⟨K - t.val, by omega⟩, by
    have ht := t.isLt
    change i.val < K - t.val ∧ k.val < K - t.val
    constructor <;> omega⟩
  left_inv j := by
    apply Subtype.ext
    apply Fin.ext
    have hj := j.val.isLt
    simp only
    omega
  right_inv t := by
    apply Fin.ext
    have ht := t.isLt
    simp only
    omega

section Polynomial

variable {R : Type*} [CommRing R]

private theorem sum_literalBlockUpper {K : ℕ} (i k : Fin K) (F : ℕ → R) :
    (∑ j : LiteralBlockUpper K i k, F j.val.val) =
      ∑ t : Fin (K - max i.val k.val), F (K - t.val) := by
  apply Fintype.sum_equiv (literalBlockUpperEquiv i k)
  intro j
  change F j.val.val = F (K - (K - j.val.val))
  have hj := j.val.isLt
  have he : K - (K - j.val.val) = j.val.val := by omega
  rw [he]

/-- Sum of the actual two-side interior products, with no endpoint corner. -/
private def literalBlockKernel {K : ℕ} (i k : Fin K) (u v f g : R) : R :=
  ∑ j : LiteralBlockUpper K i k,
    pieceFactor K u v f g (blockCorners i.val j.val.val k.val)

/-- The literal block sum is the reversed entry used in the formal
geometric chain construction.  Both independent side factors are kept. -/
private theorem literalBlockKernel_eq_chainBlockMatrix {K : ℕ} (i k : Fin K)
    (u v f g : R) :
    literalBlockKernel i k u v f g =
      chainBlockMatrix K (u * v) (f * g)
        (Fin.revPerm i) (Fin.revPerm k) := by
  have hi := i.isLt
  have hk := k.isLt
  have hmin : min (K - (i.val + 1)) (K - (k.val + 1)) + 1 =
      K - max i.val k.val := by omega
  unfold literalBlockKernel
  calc
    _ = ∑ t : Fin (K - max i.val k.val),
        pieceFactor K u v f g (blockCorners i.val (K - t.val) k.val) :=
      sum_literalBlockUpper i k
        (fun j => pieceFactor K u v f g (blockCorners i.val j k.val))
    _ = ∑ t ∈ Finset.range (K - max i.val k.val),
        pieceFactor K u v f g (blockCorners i.val (K - t) k.val) :=
      Fin.sum_univ_eq_sum_range
        (fun t => pieceFactor K u v f g (blockCorners i.val (K - t) k.val))
        (K - max i.val k.val)
    _ = _ := by
      unfold chainBlockMatrix chainBlockEntry
      simp only [Fin.revPerm_apply, Fin.val_rev, thetaLower, hmin,
        Finset.mul_sum, one_pow, mul_one]
      apply Finset.sum_congr rfl
      intro t ht
      have ht' := Finset.mem_range.mp ht
      have hij : i.val < K - t := by omega
      have hkj : k.val < K - t := by omega
      rw [block_factor hij hkj (Nat.sub_le K t), mul_assoc (u * v), ← pow_add]
      apply congrArg (fun n : ℕ => (u * v) * (f * g) ^ n)
      omega

/-- The lower-turn corner belongs between successive blocks.  Under the
same reversed indexing it is precisely the turning diagonal entry. -/
private theorem literalLowerTurn_eq_chainTurningMatrix {K : ℕ} (i : Fin K)
    (u v f g : R) :
    pairFactor K u v f g ⟨i.val, .lower⟩ =
      chainTurningMatrix K (f * g)
        (Fin.revPerm i) (Fin.revPerm i) := by
  have hi := i.isLt
  have h : K - (Fin.revPerm i).val = i.val + 1 := by
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  simp only [pairFactor, upperIndicator, exposed, pow_zero, one_mul,
    chainTurningMatrix, Matrix.diagonal_apply_eq, h]

private theorem literalCycleOperator_apply (u v f g : R) (i k : Fin K) :
    (chainTurningMatrix K (f * g) * chainBlockMatrix K (u * v) (f * g))
        (Fin.revPerm i) (Fin.revPerm k) =
      pairFactor K u v f g ⟨i.val, .lower⟩ * literalBlockKernel i k u v f g := by
  calc
    _ = chainTurningMatrix K (f * g)
          (Fin.revPerm i) (Fin.revPerm i) *
        chainBlockMatrix K (u * v) (f * g)
          (Fin.revPerm i) (Fin.revPerm k) := by
      simp only [chainTurningMatrix, Matrix.diagonal_mul, Matrix.diagonal_apply_eq]
    _ = _ := by
      rw [← literalLowerTurn_eq_chainTurningMatrix i u v f g,
        ← literalBlockKernel_eq_chainBlockMatrix i k u v f g]

/-- Every literal rooted lower/upper code occurs exactly once in the trace sum. -/
theorem trace_literalCycleOperator_pow_eq_sum (K r : ℕ) (hr : 0 < r)
    (u v f g : R) :
    Matrix.trace
        ((chainTurningMatrix K (f * g) * chainBlockMatrix K (u * v) (f * g)) ^ r) =
      ∑ B : RootedBlockData K r, rootedBlockWeight B u v f g := by
  let A := chainTurningMatrix K (f * g) * chainBlockMatrix K (u * v) (f * g)
  rw [matrix_trace_pow_eq_sum_rootedCycleWords_relabel
    Fin.revPerm A r hr]
  calc
    (∑ lower : Fin r → Fin K,
        rootedCycleWordWeight (fun i k => A (Fin.revPerm i)
          (Fin.revPerm k)) lower) =
        ∑ lower : Fin r → Fin K,
          ∑ upper : (t : Fin r) →
              LiteralBlockUpper K (lower t) (lower (finRotate r t)),
            ∏ t : Fin r, pairFactor K u v f g ⟨(lower t).val, .lower⟩ *
              pieceFactor K u v f g
                (blockCorners (lower t).val (upper t).val.val
                  (lower (finRotate r t)).val) := by
      apply Finset.sum_congr rfl
      intro lower hlower
      unfold rootedCycleWordWeight
      simp only [A, literalCycleOperator_apply, literalBlockKernel, Finset.mul_sum]
      exact Fintype.prod_sum (fun (t : Fin r)
        (j : LiteralBlockUpper K (lower t) (lower (finRotate r t))) =>
        pairFactor K u v f g ⟨(lower t).val, .lower⟩ *
          pieceFactor K u v f g
            (blockCorners (lower t).val j.val.val (lower (finRotate r t)).val))
    _ = ∑ p : Sigma fun lower : Fin r → Fin K => (t : Fin r) →
          LiteralBlockUpper K (lower t) (lower (finRotate r t)),
        ∏ t : Fin r, pairFactor K u v f g ⟨(p.1 t).val, .lower⟩ *
          pieceFactor K u v f g
            (blockCorners (p.1 t).val (p.2 t).val.val
              (p.1 (finRotate r t)).val) := by
      rw [Fintype.sum_sigma]
    _ = ∑ B : RootedBlockData K r, rootedBlockWeight B u v f g := by
      apply Fintype.sum_equiv (rootedBlockDataEquivSigma K r).symm
      intro p
      exact (rootedBlockWeight_eq_local
        ((rootedBlockDataEquivSigma K r).symm p) u v f g).symm

end Polynomial

theorem trace_cycleDiagonalOperator_pow_eq_sum (K r : ℕ) (hr : 0 < r) :
    Matrix.trace ((cycleDiagonalOperator K) ^ r) =
      ∑ B : RootedBlockData K r, rootedBlockWeight B
        (PowerSeries.X : PowerSeries ℚ) PowerSeries.X (cycleTreeSeries K) (cycleTreeSeries K) := by
  simpa only [cycleDiagonalOperator, cycleBlockOperator] using
    trace_literalCycleOperator_pow_eq_sum K r hr
      (PowerSeries.X : PowerSeries ℚ) PowerSeries.X (cycleTreeSeries K) (cycleTreeSeries K)

theorem trace_cycleBivariateOperator_pow_eq_sum (K r : ℕ) (hr : 0 < r) :
    Matrix.trace ((cycleBivariateOperator K) ^ r) =
      ∑ B : RootedBlockData K r, rootedBlockWeight B
        (bivariateU : BivariateSeries ℚ) bivariateV
        (bivariateFussLeft K) (bivariateFussRight K) := by
  simpa only [cycleBivariateOperator, cycleBlockOperator] using
    trace_literalCycleOperator_pow_eq_sum K r hr
      (bivariateU : BivariateSeries ℚ) bivariateV
      (bivariateFussLeft K) (bivariateFussRight K)

end
end GinibreProducts.Ribbon.CycleBlockContourCounting
