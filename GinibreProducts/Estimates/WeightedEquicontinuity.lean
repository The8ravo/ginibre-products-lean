import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Equicontinuity of positive finite quadrature rules

A common bound on the total mass turns the uniform continuity of a kernel on
two compact spaces into a common continuity modulus for every quadrature rule.
The finite sample spaces and their cardinalities may change with the rule.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Estimates
noncomputable section

variable {P Z : Type*}

/-- A finite weighted rule applied to the second variable of a kernel. -/
def weightedQuadrature (S : ℕ → Type*) [∀ n, Fintype (S n)]
    (w : ∀ n, S n → ℝ) (x : ∀ n, S n → Z) (F : P → Z → ℝ)
    (n : ℕ) (p : P) : ℝ :=
  ∑ i, w n i * F p (x n i)

/-- Positive quadrature rules of uniformly bounded mass share a uniform
continuity modulus in the parameter of every jointly continuous kernel. -/
theorem uniformEquicontinuous_weightedQuadrature
    [PseudoMetricSpace P] [CompactSpace P]
    [PseudoMetricSpace Z] [CompactSpace Z]
    (S : ℕ → Type*) [∀ n, Fintype (S n)]
    (w : ∀ n, S n → ℝ) (x : ∀ n, S n → Z) (F : P → Z → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hNonneg : ∀ n i, 0 ≤ w n i)
    (hMass : ∀ n, ∑ i, w n i ≤ C)
    (hF : Continuous (fun q : P × Z => F q.1 q.2)) :
    UniformEquicontinuous (weightedQuadrature S w x F) := by
  classical
  have hUniform := CompactSpace.uniformContinuous_of_continuous hF
  apply Metric.uniformEquicontinuous_iff.mpr
  intro ε hε
  have hDenom : 0 < C + 1 := by linarith
  have hBudget : 0 < ε / (C + 1) := div_pos hε hDenom
  obtain ⟨δ, hδ, hKernel⟩ :=
    Metric.uniformContinuous_iff.mp hUniform (ε / (C + 1)) hBudget
  refine ⟨δ, hδ, ?_⟩
  intro p q hpq n
  have hSample (i : S n) :
      |F p (x n i) - F q (x n i)| ≤ ε / (C + 1) := by
    have hPair : dist (p, x n i) (q, x n i) < δ := by
      simpa only [dist_prod_same_right] using hpq
    exact (show |F p (x n i) - F q (x n i)| < ε / (C + 1) by
      simpa only [Real.dist_eq] using hKernel hPair).le
  have hStrict : C * (ε / (C + 1)) < ε := by
    have hCancel : ε / (C + 1) * (C + 1) = ε :=
      div_mul_cancel₀ ε (ne_of_gt hDenom)
    nlinarith
  change |(∑ i, w n i * F p (x n i)) -
    (∑ i, w n i * F q (x n i))| < ε
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i, (w n i * F p (x n i) - w n i * F q (x n i))| ≤
        ∑ i, |w n i * F p (x n i) - w n i * F q (x n i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, w n i * |F p (x n i) - F q (x n i)| := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_sub, abs_mul, abs_of_nonneg (hNonneg n i)]
    _ ≤ ∑ i, w n i * (ε / (C + 1)) :=
      Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (hSample i) (hNonneg n i))
    _ = (∑ i, w n i) * (ε / (C + 1)) := by rw [Finset.sum_mul]
    _ ≤ C * (ε / (C + 1)) :=
      mul_le_mul_of_nonneg_right (hMass n) hBudget.le
    _ < ε := hStrict

/-- Equicontinuity follows from the common uniform modulus of positive
quadrature rules. -/
theorem equicontinuous_weightedQuadrature
    [PseudoMetricSpace P] [CompactSpace P]
    [PseudoMetricSpace Z] [CompactSpace Z]
    (S : ℕ → Type*) [∀ n, Fintype (S n)]
    (w : ∀ n, S n → ℝ) (x : ∀ n, S n → Z) (F : P → Z → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hNonneg : ∀ n i, 0 ≤ w n i)
    (hMass : ∀ n, ∑ i, w n i ≤ C)
    (hF : Continuous (fun q : P × Z => F q.1 q.2)) :
    Equicontinuous (weightedQuadrature S w x F) :=
  (uniformEquicontinuous_weightedQuadrature S w x F C hC hNonneg hMass hF).equicontinuous

end
end GinibreProducts.Estimates
