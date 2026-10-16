import GinibreProducts.Limits.GraphFaceBound
import GinibreProducts.Tails.FaceProductCollapse

/-!
# Collapsing the face-growth product

The actual graph-lattice bound is reduced to the total number of singular
edges.  The denominator decay is retained explicitly for the moderate-defect
tail estimate.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits
noncomputable section

open Estimates

/-- A common numerator bound separates the face denominator whose product
provides the essential decay in the number of singular edges. -/
theorem faceGrowthTarget_le_of_numerator (l n : ℕ) {P : ℝ} (hP : 0 < P)
    (hNumerator : (n : ℝ) + (l : ℝ) / 4 + 1 ≤ P) :
    faceGrowthTarget l n ≤
      (Real.exp 1) ^ ((l : ℝ) / 4) * P ^ ((l : ℝ) / 4) *
        ((l : ℝ) / 4 + 1) ^ (-((l : ℝ) / 4) + 1 / 2 : ℝ) := by
  let c : ℝ := (l : ℝ) / 4
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc1 : 0 < c + 1 := by positivity
  have hRatio : 1 + (n : ℝ) / (c + 1) ≤ P / (c + 1) := by
    apply (le_div_iff₀ hc1).mpr
    have hEq : (1 + (n : ℝ) / (c + 1)) * (c + 1) = (n : ℝ) + c + 1 := by
      field_simp [hc1.ne'] ; ring
    rw [hEq]
    exact hNumerator
  have hPower : (Real.exp 1 * (1 + (n : ℝ) / (c + 1))) ^ c ≤
      (Real.exp 1 * (P / (c + 1))) ^ c := by
    apply Real.rpow_le_rpow (by positivity)
    · exact mul_le_mul_of_nonneg_left hRatio (Real.exp_pos 1).le
    · exact hc
  change Real.sqrt (c + 1) *
    (Real.exp 1 * (1 + (n : ℝ) / (c + 1))) ^ c ≤
      (Real.exp 1) ^ c * P ^ c * (c + 1) ^ (-c + 1 / 2)
  calc
    _ ≤ Real.sqrt (c + 1) * (Real.exp 1 * (P / (c + 1))) ^ c :=
      mul_le_mul_of_nonneg_left hPower (Real.sqrt_nonneg _)
    _ = (Real.exp 1) ^ c * P ^ c * (c + 1) ^ (-c + 1 / 2) := by
      rw [Real.mul_rpow (Real.exp_pos 1).le (div_pos hP hc1).le,
        Real.div_rpow hP.le hc1.le, Real.sqrt_eq_rpow,
        div_eq_mul_inv (P ^ c) ((c + 1) ^ c), ← Real.rpow_neg hc1.le]
      calc
        _ = (Real.exp 1) ^ c * P ^ c *
            ((c + 1) ^ (-c) * (c + 1) ^ (1 / 2 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hc1]

/-- The face growth product depends on the face counts through their total
`k/2`, with the required `(k+1)^(-k/2+s/2)` decay. -/
theorem prod_faceGrowthTarget_le {Face : Type*} [Fintype Face]
    (l n : Face → ℕ) (k : ℕ)
    (hTotal : (∑ f, (l f : ℝ) / 4) = (k : ℝ) / 2)
    {P : ℝ} (hP : 0 < P)
    (hNumerator : ∀ f, (n f : ℝ) + (l f : ℝ) / 4 + 1 ≤ P) :
    (∏ f, faceGrowthTarget (l f) (n f)) ≤
      ((Real.exp 1) ^ ((k : ℝ) / 2) * P ^ ((k : ℝ) / 2)) *
        ((Real.exp (Fintype.card Face : ℝ)) ^ k *
          ((k : ℝ) + 1) ^ (-(k : ℝ) / 2 + (Fintype.card Face : ℝ) / 2)) := by
  have hFace := Tails.face_product_collapse (fun f => (l f : ℝ) / 4) k
    (fun f => by positivity) hTotal
  calc
    _ ≤ ∏ f, (Real.exp 1) ^ ((l f : ℝ) / 4) * P ^ ((l f : ℝ) / 4) *
        ((l f : ℝ) / 4 + 1) ^ (-((l f : ℝ) / 4) + 1 / 2 : ℝ) := by
      apply Finset.prod_le_prod
      · intro f _
        exact faceGrowthTarget_nonneg _ _
      · intro f _
        exact faceGrowthTarget_le_of_numerator (l f) (n f) hP (hNumerator f)
    _ = ((Real.exp 1) ^ ((k : ℝ) / 2) * P ^ ((k : ℝ) / 2)) *
        ∏ f, ((l f : ℝ) / 4 + 1) ^ (-((l f : ℝ) / 4) + 1 / 2 : ℝ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        ← Real.rpow_sum_of_pos (Real.exp_pos 1), ← Real.rpow_sum_of_pos hP, hTotal]
    _ ≤ _ := mul_le_mul_of_nonneg_left hFace (by positivity)

variable {Face Edge : Type*} [Fintype Face] [DecidableEq Face]
  [Fintype Edge] [DecidableEq Edge]

omit [DecidableEq Face] in

/-- Actual singular-side counts have total quarter-count `(E-|J|)/2`. -/
theorem sum_singularFaceSide_quarters (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (J : Finset Edge) :
    (∑ f, ((regularFaceSides d S J f)ᶜ.card : ℝ) / 4) =
      ((Fintype.card Edge - J.card : ℕ) : ℝ) / 2 := by
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_singularFaceSides_card]
  push_cast
  ring

/-- The graph side sum satisfies the numerical one-graph estimate, before
absorbing the displayed exponential factors into a single face-dependent
constant. All cardinalities are those of the original graph incidence. -/
theorem mixedGraphSideSum_le_totalGrowth (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (J : Finset Edge) (n : Face → ℕ) :
    mixedGraphSideSum d S J n ≤
      (1024 : ℝ) ^ (2 * Fintype.card Edge) *
        (((Real.exp 1) ^ (((Fintype.card Edge - J.card : ℕ) : ℝ) / 2) *
          (((∑ f, n f : ℕ) : ℝ) + (Fintype.card Edge : ℝ) + 1) ^
            (((Fintype.card Edge - J.card : ℕ) : ℝ) / 2)) *
          ((Real.exp (Fintype.card Face : ℝ)) ^ (Fintype.card Edge - J.card) *
            (((Fintype.card Edge - J.card : ℕ) : ℝ) + 1) ^
              (-((Fintype.card Edge - J.card : ℕ) : ℝ) / 2 +
                (Fintype.card Face : ℝ) / 2))) := by
  let k : ℕ := Fintype.card Edge - J.card
  let l : Face → ℕ := fun f => (regularFaceSides d S J f)ᶜ.card
  have hTotal : (∑ f, (l f : ℝ) / 4) = (k : ℝ) / 2 :=
    sum_singularFaceSide_quarters d S J
  have hNumerator (f : Face) :
      (n f : ℝ) + (l f : ℝ) / 4 + 1 ≤
        ((∑ g, n g : ℕ) : ℝ) + (Fintype.card Edge : ℝ) + 1 := by
    have hn : (n f : ℝ) ≤ ((∑ g, n g : ℕ) : ℝ) := by
      exact_mod_cast Finset.single_le_sum (fun g _ => Nat.zero_le (n g)) (Finset.mem_univ f)
    have hl : (l f : ℝ) / 4 ≤ (k : ℝ) / 2 := by
      rw [← hTotal]
      exact Finset.single_le_sum (f := fun g : Face => (l g : ℝ) / 4)
        (fun g _ => by positivity) (Finset.mem_univ f)
    have hk : (k : ℝ) ≤ (Fintype.card Edge : ℝ) := by
      exact_mod_cast Nat.sub_le (Fintype.card Edge) J.card
    linarith
  exact (mixedGraphSideSum_le_faceGrowth d S J n).trans
    (mul_le_mul_of_nonneg_left
      (prod_faceGrowthTarget_le l n k hTotal (by positivity) hNumerator) (by positivity))

/-- One constant depending only on the number of labeled faces. -/
def graphConvolutionConstant (Face : Type*) [Fintype Face] : ℝ :=
  (1024 : ℝ) ^ 2 * (2 * Real.exp 1) * Real.exp (Fintype.card Face : ℝ)
omit [DecidableEq Face] in

theorem graphConvolutionConstant_pos : 0 < graphConvolutionConstant Face := by
  unfold graphConvolutionConstant
  positivity

/-- The manuscript's numerical one-graph side-lattice bound.  Its constant
depends only on the face count and is raised to the genuine edge count. -/
theorem mixedGraphSideSum_le_oneGraph (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (J : Finset Edge) (n : Face → ℕ)
    (hE : 0 < Fintype.card Edge) :
    mixedGraphSideSum d S J n ≤
      graphConvolutionConstant Face ^ Fintype.card Edge *
        (((∑ f, n f : ℕ) : ℝ) + (Fintype.card Edge : ℝ)) ^
          (((Fintype.card Edge - J.card : ℕ) : ℝ) / 2) *
        (((Fintype.card Edge - J.card : ℕ) : ℝ) + 1) ^
          (-((Fintype.card Edge - J.card : ℕ) : ℝ) / 2 + (Fintype.card Face : ℝ) / 2) := by
  let E : ℕ := Fintype.card Edge
  let k : ℕ := E - J.card
  let P : ℝ := ((∑ f, n f : ℕ) : ℝ) + (E : ℝ)
  let T : ℝ := (k : ℝ) / 2
  let D : ℝ := ((k : ℝ) + 1) ^ (-(k : ℝ) / 2 + (Fintype.card Face : ℝ) / 2)
  have hP1 : 1 ≤ P := by
    dsimp [P, E]
    have he : (1 : ℝ) ≤ (Fintype.card Edge : ℝ) := by exact_mod_cast hE
    linarith [Nat.cast_nonneg (α := ℝ) (∑ f, n f)]
  have hP : 0 < P := lt_of_lt_of_le zero_lt_one hP1
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hk : k ≤ E := Nat.sub_le E J.card
  have hTE : T ≤ (E : ℝ) := by
    have hkR : (k : ℝ) ≤ (E : ℝ) := by exact_mod_cast hk
    dsimp [T]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have he1 : 1 ≤ Real.exp 1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (by norm_num : (0 : ℝ) ≤ 1)
  have he2 : 1 ≤ 2 * Real.exp 1 := by linarith
  have hs : 1 ≤ Real.exp (Fintype.card Face : ℝ) := by
    simpa only [Real.exp_zero] using
      Real.exp_le_exp.mpr (Nat.cast_nonneg (α := ℝ) (Fintype.card Face))
  have hPpower : (P + 1) ^ T ≤ (2 : ℝ) ^ T * P ^ T := by
    calc
      _ ≤ (2 * P) ^ T := Real.rpow_le_rpow (by positivity) (by linarith) hT
      _ = _ := Real.mul_rpow (by norm_num) hP.le
  have hExpPower : (Real.exp 1) ^ T * (2 : ℝ) ^ T ≤ (2 * Real.exp 1) ^ E := by
    rw [← Real.mul_rpow (Real.exp_pos 1).le (by norm_num), mul_comm (Real.exp 1) 2]
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le he2 hTE
  have hFacePower : (Real.exp (Fintype.card Face : ℝ)) ^ k ≤
      (Real.exp (Fintype.card Face : ℝ)) ^ E := pow_le_pow_right₀ hs hk
  have hPrefix : (1024 : ℝ) ^ (2 * E) *
      (((Real.exp 1) ^ T * (P + 1) ^ T) * (Real.exp (Fintype.card Face : ℝ)) ^ k) ≤
        graphConvolutionConstant Face ^ E * P ^ T := by
    calc
      _ ≤ (1024 : ℝ) ^ (2 * E) *
          (((Real.exp 1) ^ T * ((2 : ℝ) ^ T * P ^ T)) *
            (Real.exp (Fintype.card Face : ℝ)) ^ k) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hPpower (by positivity)) (by positivity)
      _ = (1024 : ℝ) ^ (2 * E) *
          (((Real.exp 1) ^ T * (2 : ℝ) ^ T) *
            (Real.exp (Fintype.card Face : ℝ)) ^ k) * P ^ T := by ring
      _ ≤ (1024 : ℝ) ^ (2 * E) *
          ((2 * Real.exp 1) ^ E * (Real.exp (Fintype.card Face : ℝ)) ^ E) * P ^ T := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hExpPower hFacePower (by positivity) (by positivity)
      _ = _ := by
        dsimp [graphConvolutionConstant]
        simp only [pow_mul, mul_pow]
        ring
  have hGraph : mixedGraphSideSum d S J n ≤
      (1024 : ℝ) ^ (2 * E) *
        (((Real.exp 1) ^ T * (P + 1) ^ T) *
          ((Real.exp (Fintype.card Face : ℝ)) ^ k * D)) :=
    mixedGraphSideSum_le_totalGrowth d S J n
  change mixedGraphSideSum d S J n ≤ graphConvolutionConstant Face ^ E * P ^ T * D
  calc
    _ ≤ (1024 : ℝ) ^ (2 * E) *
        (((Real.exp 1) ^ T * (P + 1) ^ T) *
          ((Real.exp (Fintype.card Face : ℝ)) ^ k * D)) := hGraph
    _ = ((1024 : ℝ) ^ (2 * E) *
        (((Real.exp 1) ^ T * (P + 1) ^ T) *
          (Real.exp (Fintype.card Face : ℝ)) ^ k)) * D := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hPrefix (by dsimp [D]; positivity)

/-- The proved graph-lattice estimate transfers any normalized coefficient
envelope to the exact marked coefficient functional.  The displayed local
envelope is the remaining WP10 input; no graph asymptotic is assumed. -/
theorem markedGraphCoefficientSum_le_oneGraph (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (J : Finset Edge) (n : Face → ℕ)
    (hE : 0 < Fintype.card Edge) (K h : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (A : LiteralSideCounts d n → ℝ)
    (hA : ∀ m, A m ≤ C ^ Fintype.card Edge * ((K : ℝ) + 1) ^ h *
      ∏ e, mixedGraphEdgeWeight S J m.val e) :
    markedGraphCoefficientSum d n A ≤
      (C * graphConvolutionConstant Face) ^ Fintype.card Edge * ((K : ℝ) + 1) ^ h *
        (((∑ f, n f : ℕ) : ℝ) + (Fintype.card Edge : ℝ)) ^
          (((Fintype.card Edge - J.card : ℕ) : ℝ) / 2) *
        (((Fintype.card Edge - J.card : ℕ) : ℝ) + 1) ^
          (-((Fintype.card Edge - J.card : ℕ) : ℝ) / 2 + (Fintype.card Face : ℝ) / 2) := by
  calc
    _ ≤ (C ^ Fintype.card Edge * ((K : ℝ) + 1) ^ h) * mixedGraphSideSum d S J n :=
      markedGraphCoefficientSum_le d n S J A _ hA
    _ ≤ (C ^ Fintype.card Edge * ((K : ℝ) + 1) ^ h) *
        (graphConvolutionConstant Face ^ Fintype.card Edge *
          (((∑ f, n f : ℕ) : ℝ) + (Fintype.card Edge : ℝ)) ^
            (((Fintype.card Edge - J.card : ℕ) : ℝ) / 2) *
          (((Fintype.card Edge - J.card : ℕ) : ℝ) + 1) ^
            (-((Fintype.card Edge - J.card : ℕ) : ℝ) / 2 + (Fintype.card Face : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left (mixedGraphSideSum_le_oneGraph d S J n hE)
        (mul_nonneg (pow_nonneg hC _) (pow_nonneg (by positivity) _))
    _ = _ := by rw [mul_pow]; ring

end
end GinibreProducts.Limits
