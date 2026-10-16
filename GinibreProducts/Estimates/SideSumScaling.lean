import GinibreProducts.Estimates.GraphCutoff
import GinibreProducts.Estimates.GraphKernelBounds
import GinibreProducts.Estimates.SideSumDefinition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact normalization of the finite side-count sum

Rescaling the side counts by a positive real scale turns the discrete edge
shift by one into the literal regularization `1 / a`.  The marked sides and
the free-coordinate dimension give exactly the normalization `a ^ (-E / 2)`.
-/

set_option autoImplicit false
open scoped BigOperators NNReal

namespace GinibreProducts.Estimates
noncomputable section

/-- The discrete edge shift by one is the regularization `1 / a` after
rescaling, with its exact homogeneity factor. -/
theorem regularizedEdgeWeight_rescaled {a : ℝ} (ha : 0 < a) (r s : ℕ) :
    ((r : ℝ) / a + (s : ℝ) / a + 1 / a) ^ (-3 / 2 : ℝ) =
      a ^ (3 / 2 : ℝ) * graphEdgeWeight (r + s) := by
  have hnum : (0 : ℝ) < ((r + s : ℕ) : ℝ) + 1 := by positivity
  have hbase : (r : ℝ) / a + (s : ℝ) / a + 1 / a =
      (((r + s : ℕ) : ℝ) + 1) / a := by
    rw [Nat.cast_add]
    ring
  have hneg : a ^ (-3 / 2 : ℝ) = (a ^ (3 / 2 : ℝ))⁻¹ := by
    rw [neg_div]
    exact Real.rpow_neg ha.le (3 / 2 : ℝ)
  calc
    _ = ((((r + s : ℕ) : ℝ) + 1) / a) ^ (-3 / 2 : ℝ) := by rw [hbase]
    _ = graphEdgeWeight (r + s) / a ^ (-3 / 2 : ℝ) :=
      Real.div_rpow hnum.le ha.le (-3 / 2 : ℝ)
    _ = a ^ (3 / 2 : ℝ) * graphEdgeWeight (r + s) := by
      rw [hneg, div_inv_eq_mul, mul_comm]

variable {Face Edge : Type*} [Fintype Face] [DecidableEq Face]
  [Fintype Edge] [DecidableEq Edge]

omit [DecidableEq Face] [DecidableEq Edge] in
/-- Exact homogeneity of the regularized kernel on every admissible count
array.  No positivity of the side counts is required. -/
theorem regularizedRawGraphKernel_rescaledFaceCounts (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (n : Face → ℕ) {a : ℝ} (ha : 0 < a)
    (m : AdmissibleFaceCounts d n) :
    regularizedRawGraphKernel d S (NNReal.mk (1 / a) (one_div_pos.mpr ha).le)
      (fun f => (n f : ℝ) / a) (rescaledFaceCounts d n a m) =
      a ^ ((3 / 2 : ℝ) * (Fintype.card Edge : ℝ) - (Fintype.card Face : ℝ)) *
        ((∏ f, (sideCount d n m ⟨f, none⟩ : ℝ)) *
          ∏ e, graphEdgeWeight
            (sideCount d n m (S.sides (e, false)) +
              sideCount d n m (S.sides (e, true)))) := by
  have hmarks : (∏ f, (sideCount d n m ⟨f, none⟩ : ℝ) / a) =
      a ^ (-(Fintype.card Face : ℝ)) *
        ∏ f, (sideCount d n m ⟨f, none⟩ : ℝ) := by
    calc
      _ = ∏ f, a ^ (-1 : ℝ) * (sideCount d n m ⟨f, none⟩ : ℝ) := by
        apply Finset.prod_congr rfl
        intro f _
        simp only [Real.rpow_neg_one, div_eq_mul_inv, mul_comm]
      _ = (a ^ (-1 : ℝ)) ^ Fintype.card Face *
          ∏ f, (sideCount d n m ⟨f, none⟩ : ℝ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      _ = _ := by
        rw [← Real.rpow_mul_natCast ha.le, neg_one_mul]
  have hedges :
      (∏ e, ((sideCount d n m (S.sides (e, false)) : ℝ) / a +
        (sideCount d n m (S.sides (e, true)) : ℝ) / a + 1 / a) ^ (-3 / 2 : ℝ)) =
      a ^ ((3 / 2 : ℝ) * (Fintype.card Edge : ℝ)) *
        ∏ e, graphEdgeWeight
          (sideCount d n m (S.sides (e, false)) +
            sideCount d n m (S.sides (e, true))) := by
    calc
      _ = ∏ e, a ^ (3 / 2 : ℝ) * graphEdgeWeight
          (sideCount d n m (S.sides (e, false)) +
            sideCount d n m (S.sides (e, true))) := by
        apply Finset.prod_congr rfl
        intro e _
        exact regularizedEdgeWeight_rescaled ha _ _
      _ = (a ^ (3 / 2 : ℝ)) ^ Fintype.card Edge *
          ∏ e, graphEdgeWeight
            (sideCount d n m (S.sides (e, false)) +
              sideCount d n m (S.sides (e, true))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      _ = _ := by rw [← Real.rpow_mul_natCast ha.le]
  have hexp : -(Fintype.card Face : ℝ) +
      (3 / 2 : ℝ) * (Fintype.card Edge : ℝ) =
      (3 / 2 : ℝ) * (Fintype.card Edge : ℝ) - (Fintype.card Face : ℝ) := by ring
  simp only [regularizedRawGraphKernel, NNReal.coe_mk, sideLength_rescaledFaceCounts]
  rw [hmarks, hedges]
  calc
    _ = (a ^ (-(Fintype.card Face : ℝ)) *
        a ^ ((3 / 2 : ℝ) * (Fintype.card Edge : ℝ))) *
        ((∏ f, (sideCount d n m ⟨f, none⟩ : ℝ)) *
          ∏ e, graphEdgeWeight
            (sideCount d n m (S.sides (e, false)) +
              sideCount d n m (S.sides (e, true)))) := by ring
    _ = _ := by rw [← Real.rpow_add ha, hexp]

omit [DecidableEq Face] [DecidableEq Edge] in

/-- The free-coordinate normalization is exactly the manuscript's edge
normalization on every actual count array. -/
theorem normalized_regularizedRawGraphKernel_rescaledFaceCounts (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (n : Face → ℕ) {a : ℝ} (ha : 0 < a)
    (m : AdmissibleFaceCounts d n) :
    a ^ (-(Fintype.card (FreeSide d) : ℝ)) *
      regularizedRawGraphKernel d S (NNReal.mk (1 / a) (one_div_pos.mpr ha).le)
        (fun f => (n f : ℝ) / a) (rescaledFaceCounts d n a m) =
      a ^ (-(Fintype.card Edge : ℝ) / 2) *
        ((∏ f, (sideCount d n m ⟨f, none⟩ : ℝ)) *
          ∏ e, graphEdgeWeight
            (sideCount d n m (S.sides (e, false)) +
              sideCount d n m (S.sides (e, true)))) := by
  have hexp : -(Fintype.card (FreeSide d) : ℝ) +
      ((3 / 2 : ℝ) * (Fintype.card Edge : ℝ) - (Fintype.card Face : ℝ)) =
      -(Fintype.card Edge : ℝ) / 2 := by
    have hdegree := side_sum_scaling_degree d S
    linarith
  rw [regularizedRawGraphKernel_rescaledFaceCounts d S n ha m,
    ← mul_assoc, ← Real.rpow_add ha, hexp]

omit [DecidableEq Edge] in
/-- Reindex the literal finite side-count sum by the omitted-side coordinates. -/
theorem graphSideSum_eq_sum_admissibleFaceCounts (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (n : Face → ℕ) :
    graphSideSum d S n =
      ∑ m : AdmissibleFaceCounts d n,
        (∏ f, (sideCount d n m ⟨f, none⟩ : ℝ)) *
          ∏ e, graphEdgeWeight
            (sideCount d n m (S.sides (e, false)) +
              sideCount d n m (S.sides (e, true))) := by
  classical
  exact ((sideCountFiberEquiv d n).sum_comp
    (fun m : LiteralSideCounts d n =>
      (∏ f, (m.val ⟨f, none⟩ : ℝ)) *
        ∏ e, graphEdgeWeight
          (m.val (S.sides (e, false)) + m.val (S.sides (e, true))))).symm

omit [DecidableEq Edge] in

/-- The actual normalized graph side sum is the finite Riemann sum of the
literal regularized graph kernel in rescaled free coordinates. -/
theorem normalizedGraphSideSum_eq_rescaledKernel_sum (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (n : Face → ℕ) {a : ℝ} (ha : 0 < a) :
    normalizedGraphSideSum d S a n =
      a ^ (-(Fintype.card (FreeSide d) : ℝ)) *
        ∑ m : AdmissibleFaceCounts d n,
          regularizedRawGraphKernel d S (NNReal.mk (1 / a) (one_div_pos.mpr ha).le)
            (fun f => (n f : ℝ) / a) (rescaledFaceCounts d n a m) := by
  classical
  rw [normalizedGraphSideSum, graphSideSum_eq_sum_admissibleFaceCounts,
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  exact (normalized_regularizedRawGraphKernel_rescaledFaceCounts d S n ha m).symm

end
end GinibreProducts.Estimates
