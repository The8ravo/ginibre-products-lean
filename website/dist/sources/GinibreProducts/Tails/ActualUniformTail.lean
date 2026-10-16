import GinibreProducts.Probability.LayerCountBridge
import GinibreProducts.Tails.UniformFactorialTail

/-!
# Uniform high-defect tail for actual color-compatible Wick matchings

The summands below retain the vertex-power weight from the Wick expansion.
The predicate may impose connectedness or any other condition, independently
at each defect.  All sums are finite, as they are in the original expansion.
-/

set_option autoImplicit false

open scoped BigOperators
open Filter

namespace GinibreProducts.Probability.LayerMatchings

noncomputable section
attribute [local instance] Classical.propDecidable
open TraceExpansion

/-- A defect greater than the number of Wick edges would force a negative
vertex count.  Thus the actual defect strata have finite support. -/
theorem isEmpty_actualDefectMatching_of_gt
    {s K h : ℕ} (n : Fin s → ℕ)
    (hh : K * (∑ j, n j) < h) :
    IsEmpty (ActualDefectMatching K n h) := by
  refine ⟨fun D => ?_⟩
  have hdef := D.property
  have hvertex : (0 : ℤ) ≤
      (WickQuotient.traceVertexCount K n D.val.val : ℤ) := by
    exact_mod_cast Nat.zero_le (WickQuotient.traceVertexCount K n D.val.val)
  have hhigh : ((K * ∑ j, n j : ℕ) : ℤ) < (h : ℤ) := by
    exact_mod_cast hh
  unfold actualMatchingDefect at hdef
  omega

theorem card_actualDefectMatching_eq_zero_of_gt
    {s K h : ℕ} (n : Fin s → ℕ)
    (hh : K * (∑ j, n j) < h) :
    Fintype.card (ActualDefectMatching K n h) = 0 := by
  letI := isEmpty_actualDefectMatching_of_gt n hh
  exact Fintype.card_eq_zero

/-- Zero total power has no positive-defect stratum. This includes the
empty family of trace powers. -/
theorem card_actualDefectMatching_eq_zero_of_sum_eq_zero
    {s K h : ℕ} (n : Fin s → ℕ)
    (hp : (∑ j, n j) = 0) (hh : 0 < h) :
    Fintype.card (ActualDefectMatching K n h) = 0 := by
  exact card_actualDefectMatching_eq_zero_of_gt n (by simpa [hp] using hh)

/-- Every constrained vertex-power summand also vanishes beyond the finite
defect support. -/
theorem constrained_actualDefect_vertex_sum_eq_zero_of_gt
    {s N K h : ℕ} (n : Fin s → ℕ)
    (hh : K * (∑ j, n j) < h)
    (q : ActualDefectMatching K n h → Prop) :
    rho K ^ (∑ j, n j) * (N : ℝ)⁻¹ ^ (K * ∑ j, n j) *
      (∑ M : {D : ActualDefectMatching K n h // q D},
        (N : ℝ) ^ WickQuotient.traceVertexCount K n M.val.val.val) = 0 := by
  letI : IsEmpty (ActualDefectMatching K n h) :=
    isEmpty_actualDefectMatching_of_gt n hh
  letI : IsEmpty {D : ActualDefectMatching K n h // q D} :=
    ⟨fun D => isEmptyElim D.val⟩
  simp

/-- The pointwise factorial comparison extends to every finite high-defect
tail of actual Wick matchings, even after an arbitrary constraint is imposed
at each defect. -/
theorem constrained_actualDefect_vertex_finite_tail_le_factorialMajorant
    {s N K : ℕ} (n : Fin s → ℕ)
    (hN : 0 < N) (hK : 0 < K) (hn : ∀ j, 0 < n j)
    (q : ∀ h : ℕ, ActualDefectMatching K n h → Prop) (t : ℕ) :
    (∑ i ∈ Finset.range t,
      rho K ^ (∑ j, n j) * (N : ℝ)⁻¹ ^ (K * ∑ j, n j) *
        (∑ M : {D : ActualDefectMatching K n
            ((6 * (∑ j, n j) + 1) + i) //
              q ((6 * (∑ j, n j) + 1) + i) D},
          (N : ℝ) ^ WickQuotient.traceVertexCount K n M.val.val.val)) ≤
      ∑ i ∈ Finset.range t,
        Tails.factorialMajorant N K (∑ j, n j)
          ((6 * (∑ j, n j) + 1) + i) := by
  apply Finset.sum_le_sum
  intro i _
  exact constrained_actualDefect_vertex_sum_le_factorialMajorant
    N K n hN hK hn ((6 * (∑ j, n j) + 1) + i)
      (q ((6 * (∑ j, n j) + 1) + i))

/-- For every fixed power window, the normalized vertex-power contribution
of all actual high-defect Wick matchings tends to zero uniformly in the
admissible trace powers.  The threshold in `N` precedes the choice of powers,
the constraint (such as connectedness), and the finite tail length. -/
theorem constrained_actualDefect_vertex_powerWindow_tail_uniformly_small
    {s : ℕ} {K : ℕ → ℕ} (hK : sublinearFactors K) (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε < M)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ n : Fin s → ℕ,
      powerWindow N (K N) ε M n →
      ∀ q : ∀ h : ℕ, ActualDefectMatching (K N) n h → Prop,
      ∀ t : ℕ,
        (∑ i ∈ Finset.range t,
          rho (K N) ^ (∑ j, n j) *
            (N : ℝ)⁻¹ ^ ((K N) * ∑ j, n j) *
              (∑ A : {D : ActualDefectMatching (K N) n
                  ((6 * (∑ j, n j) + 1) + i) //
                    q ((6 * (∑ j, n j) + 1) + i) D},
                (N : ℝ) ^ WickQuotient.traceVertexCount (K N) n A.val.val.val)) < η := by
  have hmajorant := Tails.factorialMajorant_powerWindow_tail_uniformly_small
    hK hs hε hεM hη
  filter_upwards [hmajorant, eventually_gt_atTop 0] with N htail hN
  intro n hw q t
  have hKn : 0 < K N := hK.1 N hN
  have hn : ∀ j, 0 < n j := fun j => (hw j).1
  exact lt_of_le_of_lt
    (constrained_actualDefect_vertex_finite_tail_le_factorialMajorant
      n hN hKn hn q t)
    (htail n hw t)

/-- No term remains after the explicit support length used below. -/
theorem constrained_actualDefect_vertex_high_offset_eq_zero_of_ge
    {s N K : ℕ} (n : Fin s → ℕ)
    (q : ∀ h : ℕ, ActualDefectMatching K n h → Prop)
    (i : ℕ) (hi : K * (∑ j, n j) + 1 ≤ i) :
    rho K ^ (∑ j, n j) * (N : ℝ)⁻¹ ^ (K * ∑ j, n j) *
      (∑ A : {D : ActualDefectMatching K n
          ((6 * (∑ j, n j) + 1) + i) //
            q ((6 * (∑ j, n j) + 1) + i) D},
        (N : ℝ) ^ WickQuotient.traceVertexCount K n A.val.val.val) = 0 := by
  exact constrained_actualDefect_vertex_sum_eq_zero_of_gt n (by omega)
    (q ((6 * (∑ j, n j) + 1) + i))

/-- In the zero-total-power case every high-defect tail is identically
zero; no positivity or division assumption is needed. -/
theorem constrained_actualDefect_vertex_high_tail_eq_zero_of_sum_eq_zero
    {s N K : ℕ} (n : Fin s → ℕ)
    (hp : (∑ j, n j) = 0)
    (q : ∀ h : ℕ, ActualDefectMatching K n h → Prop) (t : ℕ) :
    (∑ i ∈ Finset.range t,
      rho K ^ (∑ j, n j) * (N : ℝ)⁻¹ ^ (K * ∑ j, n j) *
        (∑ A : {D : ActualDefectMatching K n
            ((6 * (∑ j, n j) + 1) + i) //
              q ((6 * (∑ j, n j) + 1) + i) D},
          (N : ℝ) ^ WickQuotient.traceVertexCount K n A.val.val.val)) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact constrained_actualDefect_vertex_sum_eq_zero_of_gt n
    (by simp only [hp, Nat.mul_zero, Nat.zero_add]; omega)
    (q ((6 * (∑ j, n j) + 1) + i))

/-- The displayed finite sum contains the complete actual high-defect tail:
every defect above `K * ∑ j, n j` has an empty matching stratum by
`isEmpty_actualDefectMatching_of_gt`.  The cutoff is uniform in the sense that
the threshold in `N` precedes the admissible powers and the constraint. -/
theorem constrained_actualDefect_vertex_powerWindow_full_tail_uniformly_small
    {s : ℕ} {K : ℕ → ℕ} (hK : sublinearFactors K) (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε < M)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ n : Fin s → ℕ,
      powerWindow N (K N) ε M n →
      ∀ q : ∀ h : ℕ, ActualDefectMatching (K N) n h → Prop,
        (∑ i ∈ Finset.range ((K N) * (∑ j, n j) + 1),
          rho (K N) ^ (∑ j, n j) *
            (N : ℝ)⁻¹ ^ ((K N) * ∑ j, n j) *
              (∑ A : {D : ActualDefectMatching (K N) n
                  ((6 * (∑ j, n j) + 1) + i) //
                    q ((6 * (∑ j, n j) + 1) + i) D},
                (N : ℝ) ^ WickQuotient.traceVertexCount (K N) n A.val.val.val)) < η := by
  filter_upwards [constrained_actualDefect_vertex_powerWindow_tail_uniformly_small
    hK hs hε hεM hη] with N htail
  intro n hw q
  exact htail n hw q ((K N) * (∑ j, n j) + 1)

end
end GinibreProducts.Probability.LayerMatchings
