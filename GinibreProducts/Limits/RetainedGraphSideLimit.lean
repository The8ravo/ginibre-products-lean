import GinibreProducts.Limits.RetainedGraphLatticeComparison
import GinibreProducts.Limits.RetainedGraphIntegralBoundary

/-!
# The moving-perimeter side sum on a retained marked diagram
-/

set_option autoImplicit false
open scoped Topology BigOperators
open Filter MeasureTheory

namespace GinibreProducts.Limits.RetainedGraphIntegral

noncomputable section

open Ribbon Ribbon.ActualMapClass

variable {E s V : ℕ} (A : RetainedMarkedMap E s V)

local instance sideLimitSideFintype : Fintype A.map.Side := Fintype.ofFinite _

/-- The retained marked integral is continuous on each compact positive
perimeter window. -/
theorem continuousOn_integral_window (ε M : ℝ) (hε : 0 < ε) (hεM : ε ≤ M) :
    ContinuousOn (integral A) (Set.Icc (fun _ : Fin s => ε) (fun _ => M)) := by
  exact continuousOn_integral_window_of_boundary A ε M
    (eventually_uniform_cutoffIntegral_error A ε M hε hεM)

/-- Continuity for strictly positive perimeters follows by taking a window
with the given perimeter vector in its interior. -/
theorem continuousOn_integral :
    ContinuousOn (integral A) {x : Fin s → ℝ | ∀ r, 0 < x r} := by
  classical
  intro x hx
  change ∀ r, 0 < x r at hx
  let T : Finset ℝ := insert 1 (Finset.univ.image x)
  have hT : T.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let m : ℝ := T.min' hT
  have hm : 0 < m := by
    apply (Finset.lt_min'_iff T hT).mpr
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · norm_num
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy
      exact hx r
  have hmle (r : Fin s) : m ≤ x r :=
    Finset.min'_le T (x r) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩))
  have hmone : m ≤ 1 := Finset.min'_le T 1 (Finset.mem_insert_self _ _)
  let ε : ℝ := m / 2
  let M : ℝ := 1 + ∑ r, x r
  have hε : 0 < ε := half_pos hm
  have hεlt (r : Fin s) : ε < x r := by dsimp [ε]; linarith [hmle r]
  have hsum : 0 ≤ ∑ r, x r := Finset.sum_nonneg (fun r _ => (hx r).le)
  have hMgt (r : Fin s) : x r < M := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := x)
      (fun r _ => (hx r).le) (Finset.mem_univ r)
    dsimp [M]
    linarith
  have hεM : ε ≤ M := by dsimp [ε, M]; linarith
  exact ((continuousOn_integral_window A ε M hε hεM).continuousAt
    (pi_Icc_mem_nhds hεlt hMgt)).continuousWithinAt

/-- Uniform convergence of the uncut side sum to the marked graph integral,
before multiplying by the manuscript's normalization constant. -/
theorem side_sum_limit (ε M : ℝ) (hε : 0 < ε) (hεM : ε ≤ M) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ a : ℝ in atTop, ∀ n : Fin s → ℕ,
      (∀ r, ε ≤ (n r : ℝ) / a ∧ (n r : ℝ) / a ≤ M) →
      |normalizedMarkedGraphSum A a n -
        (4 * Real.pi) ^ s * integral A (fun r => (n r : ℝ) / a)| < δ := by
  obtain ⟨Cd, hCd, hd⟩ := normalizedBoundarySum_compact_bound A (M := M) hε
  let C := Cd * (2 : ℝ) ^ (1 / 4 : ℝ)
  have hC : 0 ≤ C := mul_nonneg hCd.le (by positivity)
  have hDisc (a η : ℝ) (n : Fin s → ℕ) (ha : 2 ≤ a) (hη : 0 < η) (hητ : η ≤ ε / 4)
      (hn : ∀ r, ε ≤ (n r : ℝ) / a ∧ (n r : ℝ) / a ≤ M) :
      normalizedBoundarySum A a n ⌊(2 * η * a)⌋₊ ≤ C * (η + 1 / a) ^ (1 / 4 : ℝ) := by
    have ha0 : 0 < a := by linarith
    have h4η : 2 * (2 * η) ≤ ε := by linarith
    have hpow : (2 * η + a⁻¹) ^ (1 / 4 : ℝ) ≤
        (2 : ℝ) ^ (1 / 4 : ℝ) * (η + 1 / a) ^ (1 / 4 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
        (show 0 ≤ η + 1 / a by positivity)]
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      rw [one_div]
      have hInv := inv_nonneg.mpr ha0.le
      linarith
    calc
      _ ≤ Cd * (2 * η + a⁻¹) ^ (1 / 4 : ℝ) :=
        hd n (by linarith) (by positivity) h4η (fun r => (hn r).1) (fun r => (hn r).2)
      _ ≤ Cd * ((2 : ℝ) ^ (1 / 4 : ℝ) * (η + 1 / a) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow hCd.le
      _ = _ := (mul_assoc _ _ _).symm
  simpa only [rawIntegral_eq A] using
    normalizedMarkedGraphSum_limit_of_boundary A ε M C (ε / 4) (hε.trans_le hεM).le hC
      (by positivity) hDisc (eventually_uniform_cutoffIntegral_error A ε M hε hεM)

/-- The same limit along any diverging scale. -/
theorem side_sum_limit_comp (ε M : ℝ) (hε : 0 < ε) (hεM : ε ≤ M)
    {ι : Type*} {l : Filter ι} {a : ι → ℝ} (ha : Tendsto a l atTop) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ∀ n : Fin s → ℕ,
      (∀ r, ε ≤ (n r : ℝ) / a i ∧ (n r : ℝ) / a i ≤ M) →
      |normalizedMarkedGraphSum A (a i) n -
        (4 * Real.pi) ^ s * integral A (fun r => (n r : ℝ) / a i)| < δ := by
  intro δ hδ
  exact ha.eventually (side_sum_limit A ε M hε hεM δ hδ)

end
end GinibreProducts.Limits.RetainedGraphIntegral
