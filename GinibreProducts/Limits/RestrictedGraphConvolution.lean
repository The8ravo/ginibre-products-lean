import GinibreProducts.Limits.FaceConvolution

/-! Exact factorization of a restricted original side count. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits
noncomputable section

open Estimates

variable {Face : Type*} [Fintype Face] [DecidableEq Face]

def restrictedGraphSideKernelSum (d n : Face → ℕ) (σ : FaceSide d)
    (b : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ m : LiteralSideCounts d n,
    if m.val σ ≤ b then ∏ τ, w (m.val τ) else 0

/-- Restricting any original side count changes precisely the convolution
on its own face. Every other literal face fiber factors independently. -/
theorem restrictedGraphSideKernelSum_eq_prod (d n : Face → ℕ)
    (f : Face) (i : Option (Fin (d f))) (b : ℕ) (w : ℕ → ℝ) :
    restrictedGraphSideKernelSum d n ⟨f, i⟩ b w =
      restrictedSingleFaceSum (d f) (n f) i b w *
        ∏ g ∈ (Finset.univ : Finset Face).erase f,
          singleFaceKernelSum (d g) (n g) (fun _ => w) := by
  classical
  let W : FaceSide d → ℕ → ℝ := fun τ q =>
    if τ = ⟨f, i⟩ then (if q ≤ b then w q else 0) else w q
  have hAsKernel : restrictedGraphSideKernelSum d n ⟨f, i⟩ b w =
      ∑ m : LiteralSideCounts d n, ∏ τ, W τ (m.val τ) := by
    unfold restrictedGraphSideKernelSum
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : m.val ⟨f, i⟩ ≤ b
    · rw [if_pos hm]
      apply Finset.prod_congr rfl
      intro τ _
      by_cases hτ : τ = ⟨f, i⟩
      · subst τ
        simp only [W, if_pos rfl, if_pos hm, if_true]
      · simp only [W, if_neg hτ]
    · rw [if_neg hm]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ ⟨f, i⟩)
      simp only [W, if_pos rfl, if_neg hm, if_true]
  rw [hAsKernel, sum_literalSideCounts_prod]
  let F : Face → ℝ := fun g =>
    singleFaceKernelSum (d g) (n g) (fun j => W ⟨g, j⟩)
  have hAt : F f = restrictedSingleFaceSum (d f) (n f) i b w := by
    rw [restrictedSingleFaceSum_eq_kernelSum]
    dsimp [F]
    congr 1
    funext j q
    by_cases hj : j = i
    · subst j
      simp only [W, if_pos rfl, if_true]
    · have hSigma : (⟨f, j⟩ : FaceSide d) ≠ ⟨f, i⟩ := by
        intro h
        have h' : j = i := by simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using h
        exact hj h'
      simp only [W, if_neg hSigma, if_neg hj]
  have hOther (g : Face) (hg : g ≠ f) :
      F g = singleFaceKernelSum (d g) (n g) (fun _ => w) := by
    dsimp [F]
    congr 1
    funext j q
    have hSigma : (⟨g, j⟩ : FaceSide d) ≠ ⟨f, i⟩ := by
      intro h
      exact hg (congrArg Sigma.fst h)
    simp only [W, if_neg hSigma]
  change (∏ g, F g) = _
  rw [← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ f), hAt]
  congr 1
  apply Finset.prod_congr rfl
  intro g hg
  exact hOther g (Finset.mem_erase.mp hg).1

end
end GinibreProducts.Limits
