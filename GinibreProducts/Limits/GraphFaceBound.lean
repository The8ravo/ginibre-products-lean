import GinibreProducts.Limits.FaceConvolution
import GinibreProducts.Estimates.SingularFaceBound

/-!
# Growing-complexity bounds on the actual graph side lattice

The regular-side subset on each face is read from the original edge-side
incidence.  Its complement therefore counts exactly two occurrences for each
singular edge.  Applying the growing-size face estimate keeps its complete
dependence on those counts for the later moderate-defect tail bound.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits
noncomputable section

open Estimates

variable {Face Edge : Type*} [Fintype Face] [DecidableEq Face]
  [Fintype Edge] [DecidableEq Edge]

def regularFaceSides (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    (J : Finset Edge) (f : Face) : Finset (Option (Fin (d f))) :=
  Finset.univ.filter (fun i => (S.sides.symm ⟨f, i⟩).1 ∈ J)
omit [Fintype Face] [DecidableEq Face] [Fintype Edge] in

@[simp] theorem mem_regularFaceSides (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (J : Finset Edge)
    (f : Face) (i : Option (Fin (d f))) :
    i ∈ regularFaceSides d S J f ↔ (S.sides.symm ⟨f, i⟩).1 ∈ J := by
  simp [regularFaceSides]

omit [Fintype Face] [DecidableEq Face] [Fintype Edge] in
/-- The literal mixed face sum has exactly the singular and regular counts
read from its original side occurrences. -/
theorem mixedGraphFaceKernelSum_eq (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (J : Finset Edge)
    (n : Face → ℕ) (f : Face) :
    singleFaceKernelSum (d f) (n f) (fun i => mixedGraphSideWeight S J ⟨f, i⟩) =
      mixedFaceConvolution (regularFaceSides d S J f)ᶜ.card
        (regularFaceSides d S J f).card (n f) := by
  have hWeights : (fun i => mixedGraphSideWeight S J ⟨f, i⟩) =
      (fun i => if i ∈ regularFaceSides d S J f then sideWeight else singularSideWeight) := by
    funext i
    simp only [mixedGraphSideWeight, mem_regularFaceSides]
  rw [hWeights]
  exact singleFaceKernelSum_mixed_eq (d f) (n f) (regularFaceSides d S J f)

omit [DecidableEq Face] in
/-- Exactly two original side occurrences belong to each retained edge in
the selected set, also when both are on the same face. -/
theorem sum_regularFaceSides_card (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (J : Finset Edge) :
    (∑ f, (regularFaceSides d S J f).card) = 2 * J.card := by
  classical
  calc
    _ = ∑ σ : FaceSide d, if (S.sides.symm σ).1 ∈ J then 1 else 0 := by
      simp only [regularFaceSides, Finset.card_eq_sum_ones, Finset.sum_filter,
        Fintype.sum_sigma]
    _ = ∑ p : Edge × Bool, if p.1 ∈ J then 1 else 0 := by
      rw [← S.sides.sum_comp (fun σ => if (S.sides.symm σ).1 ∈ J then (1 : ℕ) else 0)]
      simp only [Equiv.symm_apply_apply]
    _ = 2 * J.card := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      rw [Finset.sum_add_distrib]
      simp [two_mul]

omit [Fintype Face] [DecidableEq Face] [Fintype Edge] in
/-- A face has precisely `d f + 1` original side occurrences. -/
theorem face_side_partition_card (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (J : Finset Edge) (f : Face) :
    (regularFaceSides d S J f)ᶜ.card + (regularFaceSides d S J f).card = d f + 1 := by
  simpa only [Fintype.card_option, Fintype.card_fin] using
    Finset.card_compl_add_card (regularFaceSides d S J f)

omit [DecidableEq Face] in
/-- The total singular-side count is twice the number of edges outside `J`. -/
theorem sum_singularFaceSides_card (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (J : Finset Edge) :
    (∑ f, (regularFaceSides d S J f)ᶜ.card) = 2 * (Fintype.card Edge - J.card) := by
  have hComp (f : Face) : regularFaceSides d S Jᶜ f = (regularFaceSides d S J f)ᶜ := by
    ext i
    simp
  simpa only [hComp, Finset.card_compl] using sum_regularFaceSides_card d S Jᶜ

/-- The actual graph lattice obeys the absolute growing-size face bound.
The constant is exponential in the genuine edge count, while each face growth
factor retains its exact number of singular side occurrences. -/
theorem mixedGraphSideSum_le_faceGrowth (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (J : Finset Edge) (n : Face → ℕ) :
    mixedGraphSideSum d S J n ≤
      (1024 : ℝ) ^ (2 * Fintype.card Edge) *
        ∏ f, faceGrowthTarget (regularFaceSides d S J f)ᶜ.card (n f) := by
  classical
  have hTotal : (∑ f, (d f + 1)) = 2 * Fintype.card Edge := by
    have h := Fintype.card_congr S.sides
    simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma,
      Fintype.card_option, Fintype.card_fin, mul_comm] using h.symm
  calc
    _ ≤ ∏ f, (n f : ℝ) * singleFaceKernelSum (d f) (n f)
        (fun i => mixedGraphSideWeight S J ⟨f, i⟩) :=
      mixedGraphSideSum_le_prod_face d S J n
    _ ≤ ∏ f, (1024 : ℝ) ^ (d f + 1) *
        faceGrowthTarget (regularFaceSides d S J f)ᶜ.card (n f) := by
      apply Finset.prod_le_prod
      · intro f _
        apply mul_nonneg (Nat.cast_nonneg _)
        apply Finset.sum_nonneg
        intro m _
        exact Finset.prod_nonneg (fun i _ => mixedGraphSideWeight_nonneg S J ⟨f, i⟩ _)
      · intro f _
        rw [mixedGraphFaceKernelSum_eq]
        simpa only [face_side_partition_card] using
          nat_mul_mixedFaceConvolution_le (regularFaceSides d S J f)ᶜ.card
            (regularFaceSides d S J f).card (n f)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hTotal]

end
end GinibreProducts.Limits
