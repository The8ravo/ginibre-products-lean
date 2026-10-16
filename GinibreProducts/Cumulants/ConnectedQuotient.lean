import GinibreProducts.Cumulants.TraceFullTransport
import GinibreProducts.Probability.WickQuotient
import Mathlib.Tactic.Positivity

/-!
# Actual trace cumulants counted by connected endpoint quotients

The left-hand side is the recursively defined cumulant of actual Gaussian
trace integrals. The matching component decomposition and all label sums have
been proved independently. Each color-compatible matching contributes one
unrestricted numerical label per actual endpoint equivalence class.

Different endpoint classes may receive the same numerical label. The count is
therefore a power of the matrix dimension, with no injectivity requirement.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Cumulants

open GinibreProducts.Probability GinibreProducts.TraceExpansion
open PairingComponents WickQuotient

noncomputable section

/-- Evaluate every numerical vertex-label sum in the actual connected Wick
expansion. This step uses the endpoint quotient count for each fixed matching. -/
theorem traceConnectedSum_univ_eq_connected_quotient_sum
    {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) :
    traceConnectedSum N K n Finset.univ =
      ((lambda K)⁻¹ ^ (∑ j, n j) * (N : ℝ)⁻¹ ^ (K * ∑ j, n j)) *
        ∑ M : TraceConnectedMatching K n,
          if traceColorCompatible K n M.1 then
            (N : ℝ) ^ traceVertexCount K n M.1 else 0 := by
  classical
  rw [traceConnectedSum_univ_eq_sum_traceLabels, traceNormalization_eq]
  congr 1
  apply Fintype.sum_congr
  intro M
  exact sum_traceLabels_matchingWeight N K n M.1

/-- The exact connected quotient formula for the cumulant of all selected
Gaussian traces. No Gaussian-to-diagram or label-count identity is supplied as
a hypothesis. The only nonemptiness condition is that a cumulant has at least
one marked trace. -/
theorem jointCumulant_traceSubsetMoment_univ_eq_connected_quotient_sum
    {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) (hs : 0 < s) :
    jointCumulant (traceSubsetMoment N K n) Finset.univ =
      ((lambda K)⁻¹ ^ (∑ j, n j) * (N : ℝ)⁻¹ ^ (K * ∑ j, n j)) *
        ∑ M : TraceConnectedMatching K n,
          if traceColorCompatible K n M.1 then
            (N : ℝ) ^ traceVertexCount K n M.1 else 0 := by
  classical
  have ht : (Finset.univ : Finset (Fin s)).Nonempty :=
    ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  rw [jointCumulant_traceSubsetMoment_eq_connectedSum N K n Finset.univ ht,
    traceConnectedSum_univ_eq_connected_quotient_sum]

/-- Connected real matchings which also preserve the independent matrix-factor
label. Their endpoint quotient, rather than an imposed diagram weight, defines
the number of free vertex labels in the following exact sum. -/
def CompatibleTraceConnectedMatching {s : ℕ} (K : ℕ) (n : Fin s → ℕ) :=
  {M : TraceConnectedMatching K n // traceColorCompatible K n M.1}

instance compatibleTraceConnectedMatchingFintype
    {s : ℕ} (K : ℕ) (n : Fin s → ℕ) :
    Fintype (CompatibleTraceConnectedMatching K n) :=
  Fintype.ofFinite {M : TraceConnectedMatching K n // traceColorCompatible K n M.1}

/-- The same exact cumulant formula with the incompatible zero terms removed. -/
theorem jointCumulant_traceSubsetMoment_univ_eq_compatible_connected_quotient_sum
    {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) (hs : 0 < s) :
    jointCumulant (traceSubsetMoment N K n) Finset.univ =
      ((lambda K)⁻¹ ^ (∑ j, n j) * (N : ℝ)⁻¹ ^ (K * ∑ j, n j)) *
        ∑ M : CompatibleTraceConnectedMatching K n,
          (N : ℝ) ^ traceVertexCount K n M.1.1 := by
  classical
  rw [jointCumulant_traceSubsetMoment_univ_eq_connected_quotient_sum N K n hs]
  congr 1
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun M => by simp) _

/-- All nonempty cumulants of these real Gaussian normalized trace powers are
nonnegative, as every surviving connected quotient has a nonnegative weight. -/
theorem jointCumulant_traceSubsetMoment_univ_nonneg
    {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) (hs : 0 < s) :
    0 ≤ jointCumulant (traceSubsetMoment N K n) Finset.univ := by
  rw [jointCumulant_traceSubsetMoment_univ_eq_compatible_connected_quotient_sum
    N K n hs]
  apply mul_nonneg
  · unfold lambda
    positivity
  · apply Finset.sum_nonneg
    intro M _
    positivity

end

end GinibreProducts.Cumulants
