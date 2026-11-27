import GinibreProducts

set_option autoImplicit false
open Filter
namespace GinibreProducts

example {K : ℕ → ℕ} (hK : sublinearFactors K)
    {s : ℕ} (hs : 0 < s) {ε M : ℝ} (hε : 0 < ε) (hεM : ε < M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 0 < N → ∀ n : Fin s → ℕ,
      powerWindow N (K N) ε M n →
      |mixedTraceMoment N (K N) n| ≤ C ∧
      |mixedTraceMoment N 1 (matchedPowers (K N) n)| ≤ C :=
  mixedTraceMoments_uniformlyBounded hK hs hε hεM

example {K : ℕ → ℕ} (hK : sublinearFactors K)
    {s : ℕ} (hs : 0 < s) {ε M : ℝ} (hε : 0 < ε) (hεM : ε < M) :
    Tendsto (fun N : ℕ => uniformErrorSup (s := s) N (K N) ε M) atTop (nhds 0) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 0 < N → ∀ n : Fin s → ℕ,
      powerWindow N (K N) ε M n →
      |mixedTraceMoment N (K N) n| ≤ C ∧
      |mixedTraceMoment N 1 (matchedPowers (K N) n)| ≤ C :=
  traceComparisonWithWishart hK hs hε hεM

end GinibreProducts

namespace GinibreProducts
open Ribbon
open scoped BigOperators

example (K n : ℕ) (hK : 0 < K) (hn : 0 < n) :
    (connectedGraphDefectCount K (fun _ : Fin 1 => n) (0 : ℤ) : ℚ) =
      (K : ℚ) / (2 * (K + 1 : ℚ)) *
        ∑ j ∈ Finset.Icc 1 (n - 1),
          (Nat.choose ((K + 1) * j) j : ℚ) *
            (Nat.choose ((K + 1) * (n - j)) (n - j) : ℚ) := by
  simpa only [oneFaceCycleCoefficient] using ActualCycleCounts.oneFaceCycleCount K n hK hn

example (K n : ℕ) (hK : 0 < K) (hn : 0 < n) :
    (connectedGraphDefectCount K (fun _ : Fin 1 => n) (0 : ℤ) : ℚ) =
      (n : ℚ) / 4 * ∑ j ∈ Finset.Icc 1 (n - 1),
        (connectedGraphDefectCount K (Fin.cases j (fun _ : Fin 1 => n - j)) (0 : ℤ) : ℚ) /
          ((j : ℚ) * (n - j : ℕ)) :=
  ActualCycleCounts.oneFaceCycleCount_eq_annularSum K n hK hn

example (K : ℕ) (n : Fin 2 → ℕ) (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    (connectedGraphDefectCount K n (0 : ℤ) : ℚ) =
      2 * (K : ℚ) * (n 0 : ℚ) * (n 1 : ℚ) /
          ((K + 1 : ℚ) * ((n 0 + n 1 : ℕ) : ℚ)) *
        (Nat.choose ((K + 1) * n 0) (n 0) : ℚ) *
        (Nat.choose ((K + 1) * n 1) (n 1) : ℚ) :=
  (ActualCycleCounts.twoFaceCycleCount K n hK hn).trans
    (twoFaceCycleCoefficient_eq_closedForm K _ _ hK (hn 0) (hn 1))

example {K n : ℕ} (hK : 0 < K) (hn : 0 < n) :
    |oneFaceCycleTerm K n - (1 / 4 : ℝ)| ≤ 360 * ((n : ℝ) + 1) ^ (-1 / 2 : ℝ) :=
  oneFaceCycleTerm_error hK hn

end GinibreProducts

#print axioms GinibreProducts.ActualCycleCounts.oneFaceCycleCount
#print axioms GinibreProducts.ActualCycleCounts.twoFaceCycleCount
#print axioms GinibreProducts.coeff_edgeTransfer_neg_log_det_eq_trace_sum
