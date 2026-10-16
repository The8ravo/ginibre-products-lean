import GinibreProducts.Probability.LayerEndpointBridge
import GinibreProducts.Tails.MatchingChainTupleCount
import GinibreProducts.Tails.MatchingCountMajorant

/-! # Actual Wick matching counts and fixed-boundary matching chains -/
set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Probability.LayerMatchings
noncomputable section
attribute [local instance] Classical.propDecidable
open TraceExpansion

abbrev CompatibleTraceMatching {s : ℕ} (K : ℕ) (n : Fin s → ℕ) :=
  {M : PerfectMatching (MixedTraceSlots K n) // WickQuotient.traceColorCompatible K n M}

def actualMatchingDefect {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : CompatibleTraceMatching K n) : ℤ :=
  ((K * ∑ j, n j : ℕ) : ℤ) - (WickQuotient.traceVertexCount K n M.val : ℤ)

abbrev ActualDefectMatching {s : ℕ} (K : ℕ) (n : Fin s → ℕ) (h : ℕ) :=
  {M : CompatibleTraceMatching K n // actualMatchingDefect K n M = (h : ℤ)}

theorem actualMatching_weight_at_defect {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (hN : 0 < N) (M : CompatibleTraceMatching K n) (h : ℕ)
    (hdefect : actualMatchingDefect K n M = (h : ℤ)) :
    (N : ℝ)⁻¹ ^ (K * ∑ j, n j) * (N : ℝ) ^ WickQuotient.traceVertexCount K n M.val =
      (N : ℝ)⁻¹ ^ h := by
  have hnat : K * ∑ j, n j = WickQuotient.traceVertexCount K n M.val + h := by
    unfold actualMatchingDefect at hdefect
    omega
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [hnat, pow_add]
  calc
    _ = (((N : ℝ)⁻¹) ^ WickQuotient.traceVertexCount K n M.val *
        (N : ℝ) ^ WickQuotient.traceVertexCount K n M.val) * (N : ℝ)⁻¹ ^ h := by ring
    _ = _ := by rw [← mul_pow, inv_mul_cancel₀ hNne, one_pow, one_mul]

theorem chainDefect_actual {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : CompatibleTraceMatching K n) (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    (Tails.matchingChainDefect (∑ j, n j) K
      (lowerBoundaryMatching (finiteFactorNext n)) upperBoundaryMatching
      (actualFiniteLayerMatchingsEquiv K n M) : ℤ) =
      (∑ j, n j : ℕ) + actualMatchingDefect K n M := by
  unfold Tails.matchingChainDefect
  change ((∑ a : Fin (K + 1), ((∑ j, n j) - Tails.alternatingCycleCount
    ((matchingChain (finiteFactorNext n) (actualFiniteLayerMatchingsEquiv K n M)) a.castSucc)
    ((matchingChain (finiteFactorNext n) (actualFiniteLayerMatchingsEquiv K n M)) a.succ)) : ℕ) : ℤ) = _
  rw [← actualFiniteMatchingChain_eq]
  simpa only [Nat.cast_sum, actualMatchingDefect] using
    actual_finite_sum_distance_eq_defect K n M hK hn

theorem actualDefect_iff_chainDefect {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : CompatibleTraceMatching K n) (hK : 0 < K) (hn : ∀ j, 0 < n j) (h : ℕ) :
    actualMatchingDefect K n M = (h : ℤ) ↔
      Tails.matchingChainDefect (∑ j, n j) K
        (lowerBoundaryMatching (finiteFactorNext n)) upperBoundaryMatching
        (actualFiniteLayerMatchingsEquiv K n M) = (∑ j, n j) + h := by
  have hd := chainDefect_actual K n M hK hn
  constructor
  · intro hdef
    rw [hdef] at hd
    exact_mod_cast hd
  · intro hchain
    have hc : (Tails.matchingChainDefect (∑ j, n j) K
        (lowerBoundaryMatching (finiteFactorNext n)) upperBoundaryMatching
        (actualFiniteLayerMatchingsEquiv K n M) : ℤ) =
        (∑ j, n j : ℕ) + (h : ℤ) := by exact_mod_cast hchain
    omega

/-- Restrict the genuine matching equivalence to a prescribed defect. -/
def actualDefectLayersEquiv {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) (h : ℕ) :
    ActualDefectMatching K n h ≃
      {layers : Fin K → PerfectMatching (Fin (∑ j, n j) × Bool) //
        Tails.matchingChainDefect (∑ j, n j) K
          (lowerBoundaryMatching (finiteFactorNext n)) upperBoundaryMatching layers =
            (∑ j, n j) + h} :=
  Equiv.subtypeEquiv (actualFiniteLayerMatchingsEquiv K n)
    (fun M => actualDefect_iff_chainDefect K n M hK hn h)

/-- The actual color-compatible Wick count is the fixed-boundary chain count. -/
theorem card_actualDefectMatching {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) (h : ℕ) :
    Fintype.card (ActualDefectMatching K n h) =
      Tails.fixedTerminalMatchingChainCount (∑ j, n j) upperBoundaryMatching (K + 1)
        (lowerBoundaryMatching (finiteFactorNext n)) ((∑ j, n j) + h) := by
  rw [Fintype.card_congr (actualDefectLayersEquiv K n hK hn h)]
  exact (Tails.fixedTerminalMatchingChainCount_eq_card_matchingChainDefect
    (∑ j, n j) K ((∑ j, n j) + h)
    (lowerBoundaryMatching (finiteFactorNext n)) upperBoundaryMatching).symm

/-- Dropping any further matching predicate, including connectedness, can
only increase the actual count. -/
theorem card_constrained_actualDefectMatching_le {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) (h : ℕ)
    (q : ActualDefectMatching K n h → Prop) :
    Fintype.card {M : ActualDefectMatching K n h // q M} ≤
      Tails.fixedTerminalMatchingChainCount (∑ j, n j) upperBoundaryMatching (K + 1)
        (lowerBoundaryMatching (finiteFactorNext n)) ((∑ j, n j) + h) := by
  rw [← card_actualDefectMatching K n hK hn h]
  exact Fintype.card_subtype_le q

theorem card_actualDefectMatching_factorial_bound {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) (h : ℕ) :
    (Fintype.card (ActualDefectMatching K n h) : ℝ) ≤
      ((((K + 1 : ℕ) : ℝ) *
        (((∑ j, n j : ℕ) : ℝ) * (((∑ j, n j : ℕ) : ℝ) - 1))) ^ ((∑ j, n j) + h)) /
          (((∑ j, n j) + h).factorial : ℝ) := by
  rw [card_actualDefectMatching K n hK hn h]
  exact Tails.fixedTerminalMatchingChainCount_le_factorial_majorant _ K _ _ _
    (by simp [Nat.mul_comm])

theorem actualDefectMatching_scaled_le_factorialMajorant {s : ℕ}
    (N K : ℕ) (n : Fin s → ℕ) (hN : 0 < N) (hK : 0 < K)
    (hn : ∀ j, 0 < n j) (h : ℕ) :
    rho K ^ (∑ j, n j) * (N : ℝ)⁻¹ ^ h *
      (Fintype.card (ActualDefectMatching K n h) : ℝ) ≤
        Tails.factorialMajorant N K (∑ j, n j) h := by
  rw [card_actualDefectMatching K n hK hn h]
  exact Tails.fixedTerminalMatchingChainCount_scaled_le_factorialMajorant
    N K (∑ j, n j) h _ _ (by simp [Nat.mul_comm]) hN hK

/-- In particular, imposing connectedness or any other matching property
retains the numerical large-defect majorant. -/
theorem constrained_actualDefectMatching_scaled_le_factorialMajorant {s : ℕ}
    (N K : ℕ) (n : Fin s → ℕ) (hN : 0 < N) (hK : 0 < K)
    (hn : ∀ j, 0 < n j) (h : ℕ) (q : ActualDefectMatching K n h → Prop) :
    rho K ^ (∑ j, n j) * (N : ℝ)⁻¹ ^ h *
      (Fintype.card {M : ActualDefectMatching K n h // q M} : ℝ) ≤
        Tails.factorialMajorant N K (∑ j, n j) h := by
  have hscale : 0 ≤ rho K ^ (∑ j, n j) * (N : ℝ)⁻¹ ^ h :=
    mul_nonneg (pow_nonneg (rho_pos hK).le _)
      (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) h)
  calc
    _ ≤ rho K ^ (∑ j, n j) * (N : ℝ)⁻¹ ^ h *
        (Fintype.card (ActualDefectMatching K n h) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Fintype.card_subtype_le q) hscale
    _ ≤ _ := actualDefectMatching_scaled_le_factorialMajorant N K n hN hK hn h

/-- The original vertex-power contribution at a fixed nonnegative defect
has exactly the scaling factor used in the factorial majorant. -/
theorem constrained_actualDefect_vertex_sum_eq_scaled_card {s : ℕ}
    (N K : ℕ) (n : Fin s → ℕ) (hN : 0 < N) (h : ℕ)
    (q : ActualDefectMatching K n h → Prop) :
    rho K ^ (∑ j, n j) * (N : ℝ)⁻¹ ^ (K * ∑ j, n j) *
      (∑ M : {D : ActualDefectMatching K n h // q D},
        (N : ℝ) ^ WickQuotient.traceVertexCount K n M.val.val.val) =
      rho K ^ (∑ j, n j) * (N : ℝ)⁻¹ ^ h *
        (Fintype.card {D : ActualDefectMatching K n h // q D} : ℝ) := by
  rw [mul_assoc, Finset.mul_sum]
  have hterm (M : {D : ActualDefectMatching K n h // q D}) :
      (N : ℝ)⁻¹ ^ (K * ∑ j, n j) *
        (N : ℝ) ^ WickQuotient.traceVertexCount K n M.val.val.val = (N : ℝ)⁻¹ ^ h :=
    actualMatching_weight_at_defect N K n hN M.val.val h M.val.property
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem constrained_actualDefect_vertex_sum_le_factorialMajorant {s : ℕ}
    (N K : ℕ) (n : Fin s → ℕ) (hN : 0 < N) (hK : 0 < K)
    (hn : ∀ j, 0 < n j) (h : ℕ) (q : ActualDefectMatching K n h → Prop) :
    rho K ^ (∑ j, n j) * (N : ℝ)⁻¹ ^ (K * ∑ j, n j) *
      (∑ M : {D : ActualDefectMatching K n h // q D},
        (N : ℝ) ^ WickQuotient.traceVertexCount K n M.val.val.val) ≤
          Tails.factorialMajorant N K (∑ j, n j) h := by
  rw [constrained_actualDefect_vertex_sum_eq_scaled_card N K n hN h q]
  exact constrained_actualDefectMatching_scaled_le_factorialMajorant N K n hN hK hn h q

end
end GinibreProducts.Probability.LayerMatchings
