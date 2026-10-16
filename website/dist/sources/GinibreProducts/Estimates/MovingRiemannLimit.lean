import GinibreProducts.Estimates.CutoffComparison
import GinibreProducts.Estimates.CutoffSideSumLimit
import GinibreProducts.Estimates.GraphBoundaryRescaling
import GinibreProducts.Estimates.GraphIntegralBoundary
import GinibreProducts.Estimates.BoundaryRescaling

/-!
# The singular moving-face Riemann limit

The proof uses the actual finite side-count sum.  One fixed positive cutoff
controls both singular boundaries, the continuous cutoff converges uniformly
on the actual integer mesh, and the two boundary errors tend to zero.
-/

set_option autoImplicit false
open scoped BigOperators Topology NNReal
open Filter

namespace GinibreProducts.Estimates
noncomputable section

variable {Face Edge : Type*} [Fintype Face] [DecidableEq Face]
  [Fintype Edge] [DecidableEq Edge]

theorem naturalMeshNNRegularizer_eq_reciprocal {a : ℝ} (ha : 0 < a) :
    naturalMeshNNRegularizer a =
      NNReal.mk (1 / a) (one_div_pos.mpr ha).le := by
  apply NNReal.eq
  rw [naturalMeshNNRegularizer_coe ha.le, NNReal.coe_mk]
  simp only [naturalMeshRegularizer, one_div]

/-- The singular side-count Riemann sum converges uniformly in every compact
positive face-perimeter window.  The mesh scale is an arbitrary real number. -/
theorem side_sum_limit (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    (ε M : ℝ) (hε : 0 < ε) (hεM : ε ≤ M) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ a : ℝ in atTop, ∀ n : Face → ℕ,
      (∀ f, ε ≤ (n f : ℝ) / a ∧ (n f : ℝ) / a ≤ M) →
      |normalizedGraphSideSum d S a n -
        graphIntegral d S (fun f => (n f : ℝ) / a)| < δ := by
  have hM : 0 < M := hε.trans_le hεM
  obtain ⟨Cₗ, hCₗ, hLattice⟩ :=
    normalizedGraphBoundarySideSum_compact_bound d S ε M hε hM
  obtain ⟨Cᵢ, δᵢ, hCᵢ, hδᵢ, hIntegral⟩ :=
    exists_uniform_graphIntegral_cutoff_bound d S ε M hε hεM
  let C : ℝ := max Cₗ Cᵢ
  have hC : 0 ≤ C := hCₗ.le.trans (le_max_left _ _)
  intro δ hδ
  have hthird : 0 < δ / 3 := by positivity
  have hcap : 0 < min ε (8 * δᵢ) := lt_min hε (by positivity)
  obtain ⟨η, hη, hηcap, hηsmall, htail⟩ :=
    boundary_quarter_tolerance
      (a := fun a : ℝ => a) (C := C) (ε := min ε (8 * δᵢ))
      (δ := δ / 3) tendsto_id hC hcap hthird
  have hηε : η ≤ ε / 4 := by
    have hm := min_le_left ε (8 * δᵢ)
    linarith
  have hηδ : η ≤ δᵢ := by
    have hm := min_le_right ε (8 * δᵢ)
    linarith
  have hcutoff := normalizedCutoffGraphSideSum_uniform_limit d S hη ε M hM.le
    (δ / 3) hthird
  filter_upwards [htail, hcutoff, eventually_ge_atTop (2 : ℝ)] with a hta hca ha
  intro n hn
  have ha0 : 0 < a := hta.1
  have hτ := naturalMeshNNRegularizer_eq_reciprocal ha0
  have h₁ : |normalizedGraphSideSum d S a n -
      normalizedCutoffGraphSideSum d S η (naturalMeshNNRegularizer a) a n| < δ / 3 := by
    calc
      _ ≤ normalizedGraphBoundarySideSum d S a η n := by
        rw [hτ]
        exact abs_normalizedGraphSideSum_sub_cutoff_le_boundary d n S ha0 hη
      _ ≤ Cₗ * (η + 1 / a) ^ (1 / 4 : ℝ) :=
        hLattice a η n (by linarith) hη.le hηε hn
      _ ≤ C * (η + 1 / a) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (by positivity) _)
      _ < δ / 3 := hta.2
  have h₂ := hca n hn
  have h₃ : |graphCutoffBoxIntegral d S η (2 * M + 1)
      (fun f => (n f : ℝ) / a) - graphIntegral d S (fun f => (n f : ℝ) / a)| < δ / 3 := by
    rw [abs_sub_comm]
    calc
      _ ≤ Cᵢ * η ^ (1 / 4 : ℝ) := hIntegral _ hn η hη hηδ
      _ ≤ C * η ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hη.le _)
      _ < δ / 3 := hηsmall
  calc
    _ ≤ |normalizedGraphSideSum d S a n -
          normalizedCutoffGraphSideSum d S η (naturalMeshNNRegularizer a) a n| +
        |normalizedCutoffGraphSideSum d S η (naturalMeshNNRegularizer a) a n -
          graphCutoffBoxIntegral d S η (2 * M + 1) (fun f => (n f : ℝ) / a)| +
        |graphCutoffBoxIntegral d S η (2 * M + 1) (fun f => (n f : ℝ) / a) -
          graphIntegral d S (fun f => (n f : ℝ) / a)| := by
      have h := abs_add_le
        (normalizedGraphSideSum d S a n -
          normalizedCutoffGraphSideSum d S η (naturalMeshNNRegularizer a) a n)
        (normalizedCutoffGraphSideSum d S η (naturalMeshNNRegularizer a) a n -
          graphIntegral d S (fun f => (n f : ℝ) / a))
      have h' := abs_add_le
        (normalizedCutoffGraphSideSum d S η (naturalMeshNNRegularizer a) a n -
          graphCutoffBoxIntegral d S η (2 * M + 1) (fun f => (n f : ℝ) / a))
        (graphCutoffBoxIntegral d S η (2 * M + 1) (fun f => (n f : ℝ) / a) -
          graphIntegral d S (fun f => (n f : ℝ) / a))
      simp only [sub_add_sub_cancel] at h h'
      linarith
    _ < δ / 3 + δ / 3 + δ / 3 := add_lt_add (add_lt_add h₁ h₂) h₃
    _ = δ := by ring

/-- The same uniform singular limit along any diverging real scale. -/
theorem side_sum_limit_comp (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    (ε M : ℝ) (hε : 0 < ε) (hεM : ε ≤ M)
    {J : Type*} {l : Filter J} {a : J → ℝ} (ha : Tendsto a l atTop) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j in l, ∀ n : Face → ℕ,
      (∀ f, ε ≤ (n f : ℝ) / a j ∧ (n f : ℝ) / a j ≤ M) →
      |normalizedGraphSideSum d S (a j) n -
        graphIntegral d S (fun f => (n f : ℝ) / a j)| < δ := by
  intro δ hδ
  exact ha.eventually (side_sum_limit d S ε M hε hεM δ hδ)

end
end GinibreProducts.Estimates
