import GinibreProducts.Estimates.GraphIntegral

/-! Pointwise bounds for the actual marked-side kernel. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Estimates
noncomputable section

variable {Face Edge : Type*} [Fintype Face] [DecidableEq Face]
  [Fintype Edge] [DecidableEq Edge]

omit [DecidableEq Face] [DecidableEq Edge] in

/-- Free lattice coordinates, marked-point factors, and edge singularities
give exactly the exponent `E / 2` in the side-length sum. -/
theorem side_sum_scaling_degree (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) :
    (Fintype.card (FreeSide d) : ℝ) + (Fintype.card Face : ℝ) -
      (3 / 2 : ℝ) * (Fintype.card Edge : ℝ) = (Fintype.card Edge : ℝ) / 2 := by
  have h : (Fintype.card (FreeSide d) : ℝ) + (Fintype.card Face : ℝ) =
      2 * (Fintype.card Edge : ℝ) := by
    exact_mod_cast free_dimension_add_faces d S
  linarith
omit [DecidableEq Face] [DecidableEq Edge] in

theorem product_edge_side_powers (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (l : FaceSide d → ℝ) (p : ℝ) :
    (∏ e, (l (S.sides (e, false))) ^ p * (l (S.sides (e, true))) ^ p) =
      ∏ σ : FaceSide d, (l σ) ^ p := by
  calc
    _ = ∏ q : Edge × Bool, (l (S.sides q)) ^ p := by
      simp [Fintype.prod_prod_type, mul_comm]
    _ = _ := S.sides.prod_comp (fun σ => (l σ) ^ p)

omit [DecidableEq Face] [DecidableEq Edge] in

theorem rawGraphKernel_le_sidePowerEnvelope (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (x : Face → ℝ)
    {z : FreeSide d → ℝ} (hz : z ∈ positiveFaceFiber d x) :
    rawGraphKernel d S x z ≤ (∏ f, x f) * sidePowerEnvelope d x z := by
  have hsimplex := positiveFaceFiber_subset_faceSimplex d x hz
  have hmarks : (∏ f, sideLength d x z ⟨f, none⟩) ≤ ∏ f, x f := by
    apply Finset.prod_le_prod
    · intro f _
      exact (hz ⟨f, none⟩).le
    · intro f _
      exact sideLength_le_perimeter d x hsimplex ⟨f, none⟩
  have hedges :
      (∏ e, (sideLength d x z (S.sides (e, false)) +
        sideLength d x z (S.sides (e, true))) ^ (-3 / 2 : ℝ)) ≤
        ∏ σ : FaceSide d, (sideLength d x z σ) ^ (-3 / 4 : ℝ) := by
    rw [← product_edge_side_powers d S (sideLength d x z) (-3 / 4 : ℝ)]
    apply Finset.prod_le_prod
    · intro e _
      exact Real.rpow_nonneg (add_nonneg
        (hz (S.sides (e, false))).le (hz (S.sides (e, true))).le) _
    · intro e _
      exact singular_edge_le_side_powers
        (hz (S.sides (e, false))) (hz (S.sides (e, true)))
  rw [sidePowerEnvelope, if_pos hz]
  exact mul_le_mul hmarks hedges
    (Finset.prod_nonneg (fun e _ => Real.rpow_nonneg (add_nonneg
      (hz (S.sides (e, false))).le (hz (S.sides (e, true))).le) _))
    (Finset.prod_nonneg (fun f _ =>
      (hz ⟨f, none⟩).le.trans (sideLength_le_perimeter d x hsimplex ⟨f, none⟩)))

omit [DecidableEq Face] [DecidableEq Edge] in

theorem graphIntegrand_le_sidePowerEnvelope (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (x : Face → ℝ) (z : FreeSide d → ℝ) :
    graphIntegrand d S x z ≤ (∏ f, x f) * sidePowerEnvelope d x z := by
  by_cases hz : z ∈ positiveFaceFiber d x
  · rw [graphIntegrand, if_pos hz]
    exact rawGraphKernel_le_sidePowerEnvelope d S x hz
  · simp [graphIntegrand, sidePowerEnvelope, hz]
omit [DecidableEq Face] in

theorem sidePowerEnvelope_nonneg (d : Face → ℕ) (x : Face → ℝ)
    (z : FreeSide d → ℝ) : 0 ≤ sidePowerEnvelope d x z := by
  unfold sidePowerEnvelope
  split_ifs with hz
  · exact Finset.prod_nonneg (fun σ _ => Real.rpow_nonneg (hz σ).le _)
  · exact le_rfl

theorem singular_edge_shift_le_side_powers {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b + 1) ^ (-3 / 2 : ℝ) ≤
      (a + 1) ^ (-3 / 4 : ℝ) * (b + 1) ^ (-3 / 4 : ℝ) := by
  have hr : 0 < a + b + 1 := by linarith
  have h₁ := Real.rpow_le_rpow_of_nonpos (show 0 < a + 1 by linarith)
    (show a + 1 ≤ a + b + 1 by linarith) (by norm_num : (-3 / 4 : ℝ) ≤ 0)
  have h₂ := Real.rpow_le_rpow_of_nonpos (show 0 < b + 1 by linarith)
    (show b + 1 ≤ a + b + 1 by linarith) (by norm_num : (-3 / 4 : ℝ) ≤ 0)
  calc
    _ = (a + b + 1) ^ (-3 / 4 : ℝ) * (a + b + 1) ^ (-3 / 4 : ℝ) := by
      rw [← Real.rpow_add hr]; congr 1 ; norm_num
    _ ≤ _ := mul_le_mul h₁ h₂ (Real.rpow_nonneg hr.le _)
      (Real.rpow_nonneg (by linarith : 0 ≤ a + 1) _)

end
end GinibreProducts.Estimates
