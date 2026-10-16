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
  constructor
  · intro hn
    exact (Finset.mem_filter.mp hn).2
  · intro hw
    have hbound (j : Fin s) : n j ≤ ⌊M * edgeScale N K⌋₊ := by
      exact Nat.le_floor ((div_le_iff₀ hscale).mp (hw j).2.2)
    let bounded : Fin s → Fin (⌊M * edgeScale N K⌋₊ + 1) :=
      fun j => ⟨n j, Nat.lt_succ_of_le (hbound j)⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, hw⟩
    exact Finset.mem_image.mpr ⟨bounded, Finset.mem_univ _, rfl⟩

/-- The error compares the actual Gaussian integrals from `Definitions`. -/
def traceMomentError {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) : ℝ :=
  |mixedTraceMoment N K n - mixedTraceMoment N 1 (matchedPowers K n)|

lemma traceMomentError_nonneg {s N K : ℕ} (n : Fin s → ℕ) :
    0 ≤ traceMomentError N K n := abs_nonneg _

/-- The finite supremum with the explicit convention that an empty window gives zero. -/
def uniformErrorSup {s : ℕ} (N K : ℕ) (ε M : ℝ) : ℝ := by
  classical
  exact (insert 0 ((admissiblePowers (s := s) N K ε M).image
    (traceMomentError N K))).sup' (Finset.insert_nonempty _ _) id

lemma uniformErrorSup_nonneg {s N K : ℕ} (ε M : ℝ) :
    0 ≤ uniformErrorSup (s := s) N K ε M := by
  classical
  exact Finset.le_sup' id (Finset.mem_insert_self _ _)

lemma uniformErrorSup_eq_zero_of_empty {s N K : ℕ} {ε M : ℝ}
    (hempty : admissiblePowers (s := s) N K ε M = ∅) :
    uniformErrorSup (s := s) N K ε M = 0 := by
  classical
  simp [uniformErrorSup, hempty]

lemma uniformErrorSup_lt_iff {s N K : ℕ} {ε M η : ℝ}
    (hscale : 0 < edgeScale N K) (hη : 0 < η) :
    uniformErrorSup (s := s) N K ε M < η ↔
      ∀ n : Fin s → ℕ, powerWindow N K ε M n → traceMomentError N K n < η := by
  classical
  unfold uniformErrorSup
  rw [Finset.sup'_lt_iff]
  constructor
  · intro h n hn
    exact h (traceMomentError N K n)
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨n, (mem_admissiblePowers_iff hscale).mpr hn, rfl⟩))
  · intro h x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hη
    · rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
      exact h n ((mem_admissiblePowers_iff hscale).mp hn)

/-- Conditional equivalence of the epsilon/eventually and finite-supremum formulations.
This theorem makes no assertion that either comparison condition is true. -/
theorem wishartComparisonUniform_iff_uniformErrorSup_tendsto
    (K : ℕ → ℕ) (s : ℕ) (ε M : ℝ)
    (hscale : ∀ᶠ N : ℕ in atTop, 0 < edgeScale N (K N)) :
    WishartComparisonUniform K s ε M ↔
      Tendsto (fun N : ℕ => uniformErrorSup (s := s) N (K N) ε M) atTop (nhds 0) := by
  constructor
  · intro h
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Filter.Eventually.of_forall
        (fun N => lt_of_lt_of_le ha (uniformErrorSup_nonneg (s := s) (N := N)
          (K := K N) ε M))
    · intro η hη
      filter_upwards [hscale, h η hη] with N hs hN
      exact (uniformErrorSup_lt_iff hs hη).mpr hN
  · intro h η hη
    have hupper := (tendsto_order.mp h).2 η hη
    filter_upwards [hscale, hupper] with N hs hN
    exact (uniformErrorSup_lt_iff hs hη).mp hN

end
end GinibreProducts
