import GinibreProducts.Ribbon.CycleBlockContourData
import GinibreProducts.Series.CycleWords
import GinibreProducts.Series.CycleEndToEnd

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

section Polynomial

variable {R : Type*} [CommRing R]

theorem literalCycleOperator_apply (u v f g : R) (i k : Fin K) :
    (chainTurningMatrix K (f * g) * chainBlockMatrix K (u * v) (f * g))
        (lowerColorChainEquiv K i) (lowerColorChainEquiv K k) =
      pairFactor K u v f g ⟨i.val, .lower⟩ * literalBlockKernel i k u v f g := by
  calc
    _ = chainTurningMatrix K (f * g)
          (lowerColorChainEquiv K i) (lowerColorChainEquiv K i) *
        chainBlockMatrix K (u * v) (f * g)
          (lowerColorChainEquiv K i) (lowerColorChainEquiv K k) := by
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
    (lowerColorChainEquiv K) A r hr]
  calc
    (∑ lower : Fin r → Fin K,
        rootedCycleWordWeight (fun i k => A (lowerColorChainEquiv K i)
          (lowerColorChainEquiv K k)) lower) =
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
