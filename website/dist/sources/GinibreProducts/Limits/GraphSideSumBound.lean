import GinibreProducts.Estimates.GraphBoundaryRescaling

/-!
# A direct bound on the actual normalized graph side sum

Fixed-face singular convolutions control the full lattice, including its
boundary, without using the moving Riemann limit.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits
noncomputable section

open Estimates

variable {Face Edge : Type*} [Fintype Face] [DecidableEq Face]
  [Fintype Edge] [DecidableEq Edge]
omit [DecidableEq Edge] in

theorem graphSideSum_nonneg (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (n : Face → ℕ) :
    0 ≤ graphSideSum d S n := by
  apply Finset.sum_nonneg
  intro m _
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun f _ => Nat.cast_nonneg _)
  · exact Finset.prod_nonneg (fun e _ => Real.rpow_nonneg (by positivity) _)

omit [DecidableEq Edge] in

theorem normalizedGraphSideSum_nonneg (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) {a : ℝ} (ha : 0 ≤ a) (n : Face → ℕ) :
    0 ≤ normalizedGraphSideSum d S a n :=
  mul_nonneg (Real.rpow_nonneg ha _) (graphSideSum_nonneg d S n)

/-- Fixed-face convolution bounds give an actual uniform bound on the
normalized lattice sum, including its boundary. -/
theorem normalizedGraphSideSum_fixed_compact_bound (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) {M : ℝ} (hM : 0 < M) :
    ∃ B : ℝ, 0 < B ∧ ∀ (a : ℝ) (n : Face → ℕ), 1 ≤ a →
      (∀ f, (n f : ℝ) / a ≤ M) → normalizedGraphSideSum d S a n ≤ B := by
  classical
  let C : Face → ℝ := fun f => Classical.choose (marked_singleFace_singular_bound (d f))
  have hC (f : Face) : 0 < C f :=
    (Classical.choose_spec (marked_singleFace_singular_bound (d f))).1
  have hFace (f : Face) (n : ℕ) :
      (n : ℝ) * singleFaceKernelSum (d f) n (fun _ => singularSideWeight) ≤
        C f * ((n : ℝ) + 1) ^ (((d f : ℝ) + 1) / 4) :=
    (Classical.choose_spec (marked_singleFace_singular_bound (d f))).2 n
  have hTotal : (∑ f, ((d f : ℝ) + 1) / 4) = (Fintype.card Edge : ℝ) / 2 := by
    have hc := Fintype.card_congr S.sides
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma,
      Fintype.card_option, Fintype.card_fin] at hc
    have hcR : (Fintype.card Edge : ℝ) * 2 = ∑ f : Face, ((d f : ℝ) + 1) := by
      exact_mod_cast hc
    rw [← Finset.sum_div]
    linarith
  refine ⟨(∏ f, C f) * (M + 1) ^ ((Fintype.card Edge : ℝ) / 2), by
    exact mul_pos (Finset.prod_pos (fun f _ => hC f)) (Real.rpow_pos_of_pos (by linarith) _), ?_⟩
  intro a n ha hn
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hM1 : 0 < M + 1 := by linarith
  have hLattice : graphSideSum d S n ≤
      ∏ f, (n f : ℝ) * singleFaceKernelSum (d f) (n f) (fun _ => singularSideWeight) := by
    simpa only [graphSideSum, mixedGraphSideSum, mixedGraphEdgeWeight,
      mixedGraphSideWeight, Finset.notMem_empty, if_false, graphEdgeWeight, sideWeight] using
      mixedGraphSideSum_le_prod_face d S ∅ n
  have hPer (f : Face) : (n f : ℝ) + 1 ≤ (M + 1) * a := by
    have h := (div_le_iff₀ ha0).mp (hn f)
    nlinarith
  have hProd : (∏ f, (n f : ℝ) * singleFaceKernelSum (d f) (n f) (fun _ => singularSideWeight)) ≤
      (∏ f, C f) * ((M + 1) * a) ^ ((Fintype.card Edge : ℝ) / 2) := by
    calc
      _ ≤ ∏ f, C f * (((M + 1) * a) ^ (((d f : ℝ) + 1) / 4)) := by
        apply Finset.prod_le_prod
        · intro f _
          apply mul_nonneg (Nat.cast_nonneg _)
          apply Finset.sum_nonneg
          intro m _
          exact Finset.prod_nonneg (fun i _ => (singularSideWeight_pos _).le)
        · intro f _
          exact (hFace f (n f)).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) (hPer f) (by positivity)) (hC f).le)
      _ = _ := by
        rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos (mul_pos hM1 ha0), hTotal]
  have hScale : a ^ (-(Fintype.card Edge : ℝ) / 2) *
      ((M + 1) * a) ^ ((Fintype.card Edge : ℝ) / 2) =
        (M + 1) ^ ((Fintype.card Edge : ℝ) / 2) := by
    rw [Real.mul_rpow hM1.le ha0.le]
    calc
      _ = (M + 1) ^ ((Fintype.card Edge : ℝ) / 2) *
          (a ^ (-(Fintype.card Edge : ℝ) / 2) * a ^ ((Fintype.card Edge : ℝ) / 2)) := by ring
      _ = _ := by
        rw [← Real.rpow_add ha0,
          show -(Fintype.card Edge : ℝ) / 2 + (Fintype.card Edge : ℝ) / 2 = 0 by ring,
          Real.rpow_zero, mul_one]
  calc
    _ ≤ a ^ (-(Fintype.card Edge : ℝ) / 2) *
        ((∏ f, C f) * ((M + 1) * a) ^ ((Fintype.card Edge : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left (hLattice.trans hProd) (Real.rpow_nonneg ha0.le _)
    _ = _ := by
      calc
        _ = (∏ f, C f) * (a ^ (-(Fintype.card Edge : ℝ) / 2) *
            ((M + 1) * a) ^ ((Fintype.card Edge : ℝ) / 2)) := by ring
        _ = _ := by rw [hScale]

end
end GinibreProducts.Limits
