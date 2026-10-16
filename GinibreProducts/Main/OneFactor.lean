import GinibreProducts.Model.Scales

/-! Exact special cases. These comparisons follow from equality of the
ensembles and matching powers when K=1; they do not treat growing K. -/

set_option autoImplicit false
open Filter
namespace GinibreProducts
noncomputable section

theorem wishartComparisonUniform_one (s : ℕ) (ε M : ℝ) :
    WishartComparisonUniform (fun _ => 1) s ε M := by
  intro η hη
  exact Filter.Eventually.of_forall fun N n _ => by
    simpa using hη

theorem wishartComparisonUniform_of_eventually_one
    {K : ℕ → ℕ} (hK : ∀ᶠ N : ℕ in atTop, K N = 1)
    (s : ℕ) (ε M : ℝ) : WishartComparisonUniform K s ε M := by
  intro η hη
  filter_upwards [hK] with N hN
  intro n _
  simp only [hN, matchedPowers_one, sub_self, abs_zero]
  exact hη

end
end GinibreProducts
