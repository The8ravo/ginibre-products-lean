import GinibreProducts.Ribbon.CycleBlockContourWeights

/-!
# Counting actual contours on rooted cycle blocks

The corner row counts identify the actual grade-cardinality series.
Independent side matchings are convolved by the finite graded-product
theorems, and the literal rooted block trace expansion sums the codes.
The code-dependent phase function remains arbitrary throughout.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.CycleBlockContourCounting
noncomputable section
attribute [local instance] Classical.propDecidable

open CornerFactors Series.GradedFiniteProducts PowerSeries

def rationalSeriesMap : PowerSeries ℕ →+* PowerSeries ℚ :=
  PowerSeries.map (Nat.castRingHom ℚ)

def rationalBivariateMap : BivariateSeries ℕ →+* BivariateSeries ℚ :=
  PowerSeries.map rationalSeriesMap

@[simp] theorem coeff_rationalSeriesMap (n : ℕ) (A : PowerSeries ℕ) :
    coeff n (rationalSeriesMap A) = ((coeff n A : ℕ) : ℚ) := rfl

@[simp] theorem coeff_rationalBivariateMap (n m : ℕ) (A : BivariateSeries ℕ) :
    bivariateCoeff n m (rationalBivariateMap A) =
      ((bivariateCoeff n m A : ℕ) : ℚ) := rfl

theorem rationalBivariateMap_uMap (A : PowerSeries ℕ) :
    rationalBivariateMap (bivariateUMap A) = bivariateUMap (rationalSeriesMap A) := by
  apply PowerSeries.ext
  intro n
  apply PowerSeries.ext
  intro m
  simp [rationalBivariateMap, rationalSeriesMap, bivariateUMap]

theorem rationalBivariateMap_vMap (A : PowerSeries ℕ) :
    rationalBivariateMap (bivariateVMap A) = bivariateVMap (rationalSeriesMap A) := by
  apply PowerSeries.ext
  intro n
  apply PowerSeries.ext
  intro m
  simp [rationalBivariateMap, rationalSeriesMap, bivariateVMap]

@[simp] theorem rationalBivariateMap_U :
    rationalBivariateMap (bivariateU : BivariateSeries ℕ) = bivariateU := by
  simp [rationalBivariateMap, bivariateU]

@[simp] theorem rationalBivariateMap_V :
    rationalBivariateMap (bivariateV : BivariateSeries ℕ) = bivariateV := by
  simp [rationalBivariateMap, rationalSeriesMap, bivariateV]

variable {K r : ℕ} [NeZero K]

theorem corner_gradeSeries (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K))
    (p : CornerOccurrence B × Bool) :
    gradeSeries (fun p : CornerOccurrence B × Bool =>
      CornerContourAtPeaks K (phase p.1 p.2) (corner B p.1)) p =
      sideFactor K X (fussCatalanSeries K) (corner B p.1) := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_gradeSeries]
  exact natCard_cornerContourAtPeaks K (phase p.1 p.2) (corner B p.1) n
    (corner_admissible B p.1)

private theorem bivariateCoeff_separated (A B : PowerSeries ℕ) (n m : ℕ) :
    bivariateCoeff n m (bivariateUMap A * bivariateVMap B) =
      coeff n A * coeff m B := by
  simp only [bivariateCoeff, bivariateUMap, bivariateVMap,
    PowerSeries.coeff_mul_C, PowerSeries.coeff_map, PowerSeries.coeff_C_mul]

theorem corner_bigradeSeries (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) (q : CornerOccurrence B) :
    bigradeSeries (fun q : CornerOccurrence B => fun n m =>
      CornerContourAtPeaks K (phase q false) (corner B q) n ×
        CornerContourAtPeaks K (phase q true) (corner B q) m) q =
      pairFactor K (bivariateU : BivariateSeries ℕ) bivariateV
        (bivariateUMap (fussCatalanSeries K))
        (bivariateVMap (fussCatalanSeries K)) (corner B q) := by
  rw [pairFactor_eq_two_sides]
  have hleft : sideFactor K (bivariateU : BivariateSeries ℕ)
      (bivariateUMap (fussCatalanSeries K)) (corner B q) =
      bivariateUMap (sideFactor K X (fussCatalanSeries K) (corner B q)) := by
    simp [sideFactor, bivariateUMap, bivariateU]
  have hright : sideFactor K (bivariateV : BivariateSeries ℕ)
      (bivariateVMap (fussCatalanSeries K)) (corner B q) =
      bivariateVMap (sideFactor K X (fussCatalanSeries K) (corner B q)) := by
    simp [sideFactor, bivariateVMap, bivariateV]
  rw [hleft, hright]
  apply PowerSeries.ext
  intro n
  apply PowerSeries.ext
  intro m
  change bivariateCoeff n m _ = bivariateCoeff n m _
  rw [coeff_bigradeSeries, Nat.card_prod, bivariateCoeff_separated,
    natCard_cornerContourAtPeaks K (phase q false) (corner B q) n (corner_admissible B q),
    natCard_cornerContourAtPeaks K (phase q true) (corner B q) m (corner_admissible B q)]

theorem natCard_oneFaceAt (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) (n : ℕ) :
    Nat.card (OneFaceAt B phase n) = coeff n
      (rootedBlockWeight B (X : PowerSeries ℕ) X
        (fussCatalanSeries K) (fussCatalanSeries K)) := by
  rw [card_totalGrade]
  apply congrArg (coeff n)
  calc
    (∏ p : CornerOccurrence B × Bool,
        gradeSeries (fun p : CornerOccurrence B × Bool =>
          CornerContourAtPeaks K (phase p.1 p.2) (corner B p.1)) p) =
        ∏ p : CornerOccurrence B × Bool,
          sideFactor K X (fussCatalanSeries K) (corner B p.1) := by
      apply Finset.prod_congr rfl
      intro p hp
      exact corner_gradeSeries B phase p
    _ = rootedBlockWeight B X X (fussCatalanSeries K) (fussCatalanSeries K) := by
      rw [Fintype.prod_prod_type]
      simp only [Fintype.prod_bool]
      apply Finset.prod_congr rfl
      intro q hq
      exact (pairFactor_eq_two_sides K X X
        (fussCatalanSeries K) (fussCatalanSeries K) (corner B q)).symm

theorem natCard_twoFaceAt (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) (n m : ℕ) :
    Nat.card (TwoFaceAt B phase n m) = bivariateCoeff n m
      (rootedBlockWeight B (bivariateU : BivariateSeries ℕ) bivariateV
        (bivariateUMap (fussCatalanSeries K)) (bivariateVMap (fussCatalanSeries K))) := by
  rw [card_totalBigrade]
  apply congrArg (bivariateCoeff n m)
  apply Finset.prod_congr rfl
  intro q hq
  exact corner_bigradeSeries B phase q

omit [NeZero K] in
theorem rationalSeriesMap_weight (B : RootedBlockData K r) :
    rationalSeriesMap (rootedBlockWeight B (X : PowerSeries ℕ) X
      (fussCatalanSeries K) (fussCatalanSeries K)) =
      rootedBlockWeight B (X : PowerSeries ℚ) X (cycleTreeSeries K) (cycleTreeSeries K) := by
  have hX : rationalSeriesMap (X : PowerSeries ℕ) = X := by
    simp [rationalSeriesMap]
  have hF : rationalSeriesMap (fussCatalanSeries K) = cycleTreeSeries K := rfl
  simp only [rootedBlockWeight, pairFactor, map_prod, map_mul, map_pow, hX, hF]

omit [NeZero K] in
theorem rationalBivariateMap_weight (B : RootedBlockData K r) :
    rationalBivariateMap (rootedBlockWeight B (bivariateU : BivariateSeries ℕ) bivariateV
      (bivariateUMap (fussCatalanSeries K)) (bivariateVMap (fussCatalanSeries K))) =
      rootedBlockWeight B (bivariateU : BivariateSeries ℚ) bivariateV
        (bivariateFussLeft K) (bivariateFussRight K) := by
  have hleft : rationalBivariateMap (bivariateUMap (fussCatalanSeries K)) =
      bivariateFussLeft (R := ℚ) K := by
    rw [rationalBivariateMap_uMap]
    rfl
  have hright : rationalBivariateMap (bivariateVMap (fussCatalanSeries K)) =
      bivariateFussRight (R := ℚ) K := by
    rw [rationalBivariateMap_vMap]
    rfl
  simp only [rootedBlockWeight, pairFactor, map_prod, map_mul, map_pow,
    rationalBivariateMap_U, rationalBivariateMap_V, hleft, hright]

theorem ratCard_oneFaceAt (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) (n : ℕ) :
    (Nat.card (OneFaceAt B phase n) : ℚ) = coeff n
      (rootedBlockWeight B (X : PowerSeries ℚ) X (cycleTreeSeries K) (cycleTreeSeries K)) := by
  rw [natCard_oneFaceAt]
  simpa only [coeff_rationalSeriesMap] using
    congrArg (coeff n) (rationalSeriesMap_weight B)

theorem ratCard_twoFaceAt (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) (n m : ℕ) :
    (Nat.card (TwoFaceAt B phase n m) : ℚ) = bivariateCoeff n m
      (rootedBlockWeight B (bivariateU : BivariateSeries ℚ) bivariateV
        (bivariateFussLeft K) (bivariateFussRight K)) := by
  rw [natCard_twoFaceAt]
  simpa only [coeff_rationalBivariateMap] using
    congrArg (bivariateCoeff n m) (rationalBivariateMap_weight B)

/-- The full one-face sum counts every rooted lower/upper code, including periodic codes. -/
theorem sum_card_oneFaceAt (phase : PhaseFamily K r) (n : ℕ) (hr : 0 < r) :
    (∑ B : RootedBlockData K r, (Nat.card (OneFaceAt B (phase B) n) : ℚ)) =
      coeff n (Matrix.trace ((cycleDiagonalOperator K) ^ r)) := by
  simp_rw [ratCard_oneFaceAt]
  rw [← map_sum, ← trace_cycleDiagonalOperator_pow_eq_sum K r hr]

/-- Both labelled face grades are retained in the full rooted two-face sum. -/
theorem sum_card_twoFaceAt (phase : PhaseFamily K r) (n m : ℕ) (hr : 0 < r) :
    (∑ B : RootedBlockData K r, (Nat.card (TwoFaceAt B (phase B) n m) : ℚ)) =
      bivariateCoeff n m (Matrix.trace ((cycleBivariateOperator K) ^ r)) := by
  simp_rw [ratCard_twoFaceAt]
  rw [trace_cycleBivariateOperator_pow_eq_sum K r hr]
  simp only [bivariateCoeff, map_sum]

/-- The actual finite one-face decorated rooted carrier has the trace coefficient. -/
theorem natCard_oneFaceRootedData (phase : PhaseFamily K r) (n : ℕ) (hr : 0 < r) :
    (Nat.card (OneFaceRootedData K r phase n) : ℚ) =
      coeff n (Matrix.trace ((cycleDiagonalOperator K) ^ r)) := by
  rw [Nat.card_sigma, Nat.cast_sum]
  exact sum_card_oneFaceAt phase n hr

/-- The actual finite two-face decorated rooted carrier has the mixed trace coefficient. -/
theorem natCard_twoFaceRootedData (phase : PhaseFamily K r) (n m : ℕ) (hr : 0 < r) :
    (Nat.card (TwoFaceRootedData K r phase n m) : ℚ) =
      bivariateCoeff n m (Matrix.trace ((cycleBivariateOperator K) ^ r)) := by
  rw [Nat.card_sigma, Nat.cast_sum]
  exact sum_card_twoFaceAt phase n m hr

end
end GinibreProducts.Ribbon.CycleBlockContourCounting
