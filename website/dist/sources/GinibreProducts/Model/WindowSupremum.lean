import GinibreProducts.Model.Definitions
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Order.Basic

/-! Finite power windows and their literal maximum error.

The comparison equivalence at the end is a logical reformulation of the target:
it does not prove the Gaussian asymptotic comparison. Empty windows have error zero.
-/

set_option autoImplicit false
open Filter

namespace GinibreProducts
noncomputable section

/-- A bounded enumeration of the admissible natural powers, filtered by the exact window. -/
def admissiblePowers {s : ℕ} (N K : ℕ) (ε M : ℝ) : Finset (Fin s → ℕ) := by
  classical
  exact ((Finset.univ : Finset (Fin s → Fin (⌊M * edgeScale N K⌋₊ + 1))).image
    (fun n j => (n j : ℕ))).filter (powerWindow N K ε M)

lemma mem_admissiblePowers_iff {s N K : ℕ} {ε M : ℝ} {n : Fin s → ℕ}
    (hscale : 0 < edgeScale N K) :
    n ∈ admissiblePowers N K ε M ↔ powerWindow N K ε M n := by
  classical
  simp only [admissiblePowers, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  refine and_iff_right_of_imp ?_
  intro hw
  exact ⟨fun j => ⟨n j, Nat.lt_succ_of_le (Nat.le_floor ((div_le_iff₀ hscale).mp (hw j).2.2))⟩, rfl⟩

/-- The error compares the actual Gaussian integrals from `Definitions`. -/
def traceMomentError {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) : ℝ :=
  |mixedTraceMoment N K n - mixedTraceMoment N 1 (matchedPowers K n)|

/-- The finite supremum with the explicit convention that an empty window gives zero. -/
def uniformErrorSup {s : ℕ} (N K : ℕ) (ε M : ℝ) : ℝ := by
  classical
  exact (insert 0 ((admissiblePowers (s := s) N K ε M).image
    (traceMomentError N K))).sup' (Finset.insert_nonempty _ _) id

lemma uniformErrorSup_nonneg {s N K : ℕ} (ε M : ℝ) :
    0 ≤ uniformErrorSup (s := s) N K ε M := by
  classical
  exact Finset.le_sup' id (Finset.mem_insert_self _ _)

lemma uniformErrorSup_lt_iff {s N K : ℕ} {ε M η : ℝ}
    (hscale : 0 < edgeScale N K) (hη : 0 < η) :
    uniformErrorSup (s := s) N K ε M < η ↔
      ∀ n : Fin s → ℕ, powerWindow N K ε M n → traceMomentError N K n < η := by
  classical
  simp only [uniformErrorSup, Finset.sup'_lt_iff, Finset.forall_mem_insert,
    Finset.forall_mem_image, id_eq, mem_admissiblePowers_iff hscale, hη, true_and]

/-- Conditional equivalence of the epsilon/eventually and finite-supremum formulations.
This theorem makes no assertion that either comparison condition is true. -/
theorem wishartComparisonUniform_iff_uniformErrorSup_tendsto
    (K : ℕ → ℕ) (s : ℕ) (ε M : ℝ)
    (hscale : ∀ᶠ N : ℕ in atTop, 0 < edgeScale N (K N)) :
    WishartComparisonUniform K s ε M ↔
      Tendsto (fun N : ℕ => uniformErrorSup (s := s) N (K N) ε M) atTop (nhds 0) := by
  rw [tendsto_order, and_iff_right (fun _ ha => Eventually.of_forall fun _ =>
    ha.trans_le (uniformErrorSup_nonneg ε M)), WishartComparisonUniform]
  refine forall_congr' fun η => imp_congr_right fun hη => eventually_congr ?_
  exact hscale.mono fun _ hs => (uniformErrorSup_lt_iff hs hη).symm

end
end GinibreProducts
