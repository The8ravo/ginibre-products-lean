import GinibreProducts.Estimates.FaceLattice
import GinibreProducts.Series.ChainCriticalMass

/-!
# Exact critical reweighting on the original side-count fibre

Every original side occurrence belongs to exactly one edge and one face.
Consequently multiplying all literal bivariate coefficients by their critical
powers contributes exactly one common factor `rho K ^ (sum n)`.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits
noncomputable section

open Estimates

variable {Face Edge : Type*} [Fintype Face] [DecidableEq Face]
  [Fintype Edge] [DecidableEq Edge]

omit [DecidableEq Face] [DecidableEq Edge] in
/-- The two separate edge-end counts sum to the original face perimeters. -/
theorem sum_edge_side_counts (d n : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (m : LiteralSideCounts d n) :
    (∑ e : Edge, (m.val (S.sides (e, false)) + m.val (S.sides (e, true)))) =
      ∑ f, n f := by
  calc
    _ = ∑ e : Edge, ∑ b : Bool, m.val (S.sides (e, b)) := by
      apply Finset.sum_congr rfl
      intro e _
      simp only [Fintype.sum_bool, add_comm]
    _ = ∑ p : Edge × Bool, m.val (S.sides p) := by rw [Fintype.sum_prod_type]
    _ = ∑ σ : FaceSide d, m.val σ := S.sides.sum_comp m.val
    _ = ∑ f, n f := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl (fun f _ => m.property f)

omit [DecidableEq Face] [DecidableEq Edge] in

/-- Critical reweighting of the actual edge coefficient product is exact,
without any positivity or convergence assumption on the formal series. -/
theorem prod_bivariateWeightedTerm_eq_total (d n : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (m : LiteralSideCounts d n)
    (r : ℝ) (A : Edge → BivariateSeries ℝ) :
    (∏ e, bivariateWeightedTerm r (A e)
      (m.val (S.sides (e, false)), m.val (S.sides (e, true)))) =
    r ^ (∑ f, n f) *
      ∏ e, bivariateCoeff (m.val (S.sides (e, false)))
        (m.val (S.sides (e, true))) (A e) := by
  simp only [bivariateWeightedTerm]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    sum_edge_side_counts d n S m]
  ring

omit [DecidableEq Edge] in

/-- The mark multiplicities retain the same common critical power on the
entire actual finite side-count fibre. -/
theorem marked_bivariateWeightedTerm_sum_eq_total (d n : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (r : ℝ) (A : Edge → BivariateSeries ℝ) :
    (∑ m : LiteralSideCounts d n,
      (∏ f, (m.val ⟨f, none⟩ : ℝ)) *
        ∏ e, bivariateWeightedTerm r (A e)
          (m.val (S.sides (e, false)), m.val (S.sides (e, true)))) =
    r ^ (∑ f, n f) *
      ∑ m : LiteralSideCounts d n,
        (∏ f, (m.val ⟨f, none⟩ : ℝ)) *
          ∏ e, bivariateCoeff (m.val (S.sides (e, false)))
            (m.val (S.sides (e, true))) (A e) := by
  simp_rw [prod_bivariateWeightedTerm_eq_total d n S]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  ring

omit [DecidableEq Edge] in

/-- At the actual critical radius the common reweighting is exactly the
normalization in the Gaussian trace defect term. -/
theorem marked_bivariateWeightedTerm_sum_eq_lambda_normalized (K : ℕ)
    (d n : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    (A : Edge → BivariateSeries ℝ) :
    (∑ m : LiteralSideCounts d n,
      (∏ f, (m.val ⟨f, none⟩ : ℝ)) *
        ∏ e, bivariateWeightedTerm (rho K) (A e)
          (m.val (S.sides (e, false)), m.val (S.sides (e, true)))) =
    (lambda K)⁻¹ ^ (∑ f, n f) *
      ∑ m : LiteralSideCounts d n,
        (∏ f, (m.val ⟨f, none⟩ : ℝ)) *
          ∏ e, bivariateCoeff (m.val (S.sides (e, false)))
            (m.val (S.sides (e, true))) (A e) := by
  exact marked_bivariateWeightedTerm_sum_eq_total d n S (rho K) A

end
end GinibreProducts.Limits
