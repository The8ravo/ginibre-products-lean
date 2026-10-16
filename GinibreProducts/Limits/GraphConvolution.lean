import GinibreProducts.Estimates.FaceLattice
import GinibreProducts.Estimates.Convolution
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Separating the actual graph side lattice by faces

Every edge has its two distinct side occurrences, including a loop.  Splitting
an edge kernel into two quarter-power side kernels turns the actual constrained
graph sum into independent finite face sums.  Marked-side counts are bounded by
their own prescribed face total.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits
noncomputable section

open Estimates

/-- Recover the marked count in one literal face-count fiber. -/
def singleFaceSideCount {d n : ℕ} (m : SingleFaceCounts d n)
    (i : Option (Fin d)) : ℕ :=
  match i with
  | none => n - ∑ j, (m.val j).val
  | some j => (m.val j).val

theorem sum_singleFaceSideCount {d n : ℕ} (m : SingleFaceCounts d n) :
    (∑ i, singleFaceSideCount m i) = n := by
  simp only [Fintype.sum_option, singleFaceSideCount]
  exact Nat.sub_add_cancel m.property

/-- A finite face convolution with the original side occurrences as indices. -/
def singleFaceKernelSum (d n : ℕ) (w : Option (Fin d) → ℕ → ℝ) : ℝ :=
  ∑ m : SingleFaceCounts d n, ∏ i, w i (singleFaceSideCount m i)

variable {Face Edge : Type*} [Fintype Face] [DecidableEq Face]
  [Fintype Edge] [DecidableEq Edge]

/-- Any product of independent side weights factors over the literal face
constraints, with no lost coordinate or additional multiplicity. -/
theorem sum_literalSideCounts_prod (d n : Face → ℕ)
    (w : FaceSide d → ℕ → ℝ) :
    (∑ m : LiteralSideCounts d n, ∏ σ, w σ (m.val σ)) =
      ∏ f, singleFaceKernelSum (d f) (n f) (fun i => w ⟨f, i⟩) := by
  classical
  have hCount (m : AdmissibleFaceCounts d n) (f : Face) (i : Option (Fin (d f))) :
      (sideCountFiberEquiv d n m).val ⟨f, i⟩ =
        singleFaceSideCount (admissibleFaceCountsEquivPi d n m f) i := by
    cases i <;> rfl
  rw [← (sideCountFiberEquiv d n).sum_comp (fun m => ∏ σ, w σ (m.val σ))]
  simp only [Fintype.prod_sigma]
  simp_rw [hCount]
  exact sum_admissibleFaceCounts_prod d n
    (fun f m => ∏ i, w ⟨f, i⟩ (singleFaceSideCount m i))

omit [Fintype Face] [DecidableEq Face] in
/-- Each marked count is at most the exact total of its own face. -/
theorem literal_marked_count_le (d n : Face → ℕ)
    (m : LiteralSideCounts d n) (f : Face) : m.val ⟨f, none⟩ ≤ n f := by
  rw [← m.property f]
  exact Finset.single_le_sum
    (f := fun i : Option (Fin (d f)) => m.val ⟨f, i⟩)
    (fun i _ => Nat.zero_le _) (Finset.mem_univ none)

/-- The scalar edge kernel occurring after summing a fixed regular-edge set. -/
def mixedGraphEdgeWeight {d : Face → ℕ} (S : SideIncidence (Edge := Edge) d)
    (J : Finset Edge) (m : FaceSide d → ℕ) (e : Edge) : ℝ :=
  if e ∈ J then sideWeight (m (S.sides (e, false))) * sideWeight (m (S.sides (e, true)))
  else sideWeight (m (S.sides (e, false)) + m (S.sides (e, true)))

/-- The separated side kernel retains the actual edge membership. -/
def mixedGraphSideWeight {d : Face → ℕ} (S : SideIncidence (Edge := Edge) d)
    (J : Finset Edge) (σ : FaceSide d) : ℕ → ℝ :=
  if (S.sides.symm σ).1 ∈ J then sideWeight else singularSideWeight
omit [Fintype Face] [DecidableEq Face] [Fintype Edge] in

theorem mixedGraphEdgeWeight_nonneg {d : Face → ℕ}
    (S : SideIncidence (Edge := Edge) d) (J : Finset Edge)
    (m : FaceSide d → ℕ) (e : Edge) : 0 ≤ mixedGraphEdgeWeight S J m e := by
  unfold mixedGraphEdgeWeight
  split
  · exact mul_nonneg (sideWeight_nonneg _) (sideWeight_nonneg _)
  · exact sideWeight_nonneg _
omit [Fintype Face] [DecidableEq Face] [Fintype Edge] in

theorem mixedGraphSideWeight_nonneg {d : Face → ℕ}
    (S : SideIncidence (Edge := Edge) d) (J : Finset Edge)
    (σ : FaceSide d) (n : ℕ) : 0 ≤ mixedGraphSideWeight S J σ n := by
  unfold mixedGraphSideWeight
  split
  · exact sideWeight_nonneg _
  · exact (singularSideWeight_pos _).le

omit [DecidableEq Face] in
/-- The edge splitting is a bound on the two original side occurrences. -/
theorem prod_mixedGraphEdgeWeight_le {d : Face → ℕ}
    (S : SideIncidence (Edge := Edge) d) (J : Finset Edge)
    (m : FaceSide d → ℕ) :
    (∏ e, mixedGraphEdgeWeight S J m e) ≤
      ∏ σ, mixedGraphSideWeight S J σ (m σ) := by
  classical
  calc
    _ ≤ ∏ e, mixedGraphSideWeight S J (S.sides (e, true)) (m (S.sides (e, true))) *
        mixedGraphSideWeight S J (S.sides (e, false)) (m (S.sides (e, false))) := by
      apply Finset.prod_le_prod
      · intro e _
        exact mixedGraphEdgeWeight_nonneg S J m e
      · intro e _
        simp only [mixedGraphSideWeight, Equiv.symm_apply_apply]
        by_cases he : e ∈ J
        · simp [mixedGraphEdgeWeight, he, mul_comm]
        · simpa only [mixedGraphEdgeWeight, if_neg he, mul_comm] using
            sideWeight_add_le (m (S.sides (e, false))) (m (S.sides (e, true)))
    _ = ∏ p : Edge × Bool, mixedGraphSideWeight S J (S.sides p) (m (S.sides p)) := by
      rw [Fintype.prod_prod_type]
      simp only [Fintype.prod_bool]
    _ = _ := S.sides.prod_comp (fun σ => mixedGraphSideWeight S J σ (m σ))

/-- The marked constrained graph sum with a specified regular-edge set. -/
def mixedGraphSideSum (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    (J : Finset Edge) (n : Face → ℕ) : ℝ :=
  ∑ m : LiteralSideCounts d n,
    (∏ f, (m.val ⟨f, none⟩ : ℝ)) * ∏ e, mixedGraphEdgeWeight S J m.val e

theorem mixedGraphSideSum_nonneg (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (J : Finset Edge) (n : Face → ℕ) :
    0 ≤ mixedGraphSideSum d S J n := by
  apply Finset.sum_nonneg
  intro m _
  exact mul_nonneg (Finset.prod_nonneg (fun f _ => Nat.cast_nonneg _))
    (Finset.prod_nonneg (fun e _ => mixedGraphEdgeWeight_nonneg S J m.val e))

/-- The exact graph lattice is bounded by a product of marked face
convolutions.  This keeps the number of singular and regular sides available
for the growing-complexity estimates, rather than hiding it in a graph constant. -/
theorem mixedGraphSideSum_le_prod_face (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (J : Finset Edge) (n : Face → ℕ) :
    mixedGraphSideSum d S J n ≤
      ∏ f, (n f : ℝ) * singleFaceKernelSum (d f) (n f)
        (fun i => mixedGraphSideWeight S J ⟨f, i⟩) := by
  classical
  calc
    _ ≤ ∑ m : LiteralSideCounts d n,
        (∏ f, (n f : ℝ)) * ∏ σ, mixedGraphSideWeight S J σ (m.val σ) := by
      apply Finset.sum_le_sum
      intro m _
      apply mul_le_mul
      · apply Finset.prod_le_prod
        · intro f _
          exact Nat.cast_nonneg _
        · intro f _
          exact_mod_cast literal_marked_count_le d n m f
      · exact prod_mixedGraphEdgeWeight_le S J m.val
      · exact Finset.prod_nonneg (fun e _ => mixedGraphEdgeWeight_nonneg S J m.val e)
      · exact Finset.prod_nonneg (fun f _ => Nat.cast_nonneg _)
    _ = (∏ f, (n f : ℝ)) *
        (∑ m : LiteralSideCounts d n, ∏ σ, mixedGraphSideWeight S J σ (m.val σ)) := by
      rw [Finset.mul_sum]
    _ = (∏ f, (n f : ℝ)) *
        ∏ f, singleFaceKernelSum (d f) (n f)
          (fun i => mixedGraphSideWeight S J ⟨f, i⟩) := by
      rw [sum_literalSideCounts_prod]
    _ = _ := (Finset.prod_mul_distrib).symm

/-- Apply the literal marked-side coefficient functional to any array on the
actual face-count fiber.  The reconstruction coefficient is one such array. -/
def markedGraphCoefficientSum (d n : Face → ℕ)
    (A : LiteralSideCounts d n → ℝ) : ℝ :=
  ∑ m : LiteralSideCounts d n, (∏ f, (m.val ⟨f, none⟩ : ℝ)) * A m

theorem markedGraphCoefficientSum_nonneg (d n : Face → ℕ)
    (A : LiteralSideCounts d n → ℝ) (hA : ∀ m, 0 ≤ A m) :
    0 ≤ markedGraphCoefficientSum d n A := by
  apply Finset.sum_nonneg
  intro m _
  exact mul_nonneg (Finset.prod_nonneg (fun f _ => Nat.cast_nonneg _)) (hA m)

/-- A coefficientwise bound transfers to the actual marked graph sum with
the same amplitude, before any face or complexity estimate is applied. -/
theorem markedGraphCoefficientSum_le (d n : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (J : Finset Edge)
    (A : LiteralSideCounts d n → ℝ) (C : ℝ)
    (hA : ∀ m, A m ≤ C * ∏ e, mixedGraphEdgeWeight S J m.val e) :
    markedGraphCoefficientSum d n A ≤ C * mixedGraphSideSum d S J n := by
  calc
    _ ≤ ∑ m : LiteralSideCounts d n,
        (∏ f, (m.val ⟨f, none⟩ : ℝ)) * (C * ∏ e, mixedGraphEdgeWeight S J m.val e) := by
      apply Finset.sum_le_sum
      intro m _
      exact mul_le_mul_of_nonneg_left (hA m)
        (Finset.prod_nonneg (fun f _ => Nat.cast_nonneg _))
    _ = C * mixedGraphSideSum d S J n := by
      rw [mixedGraphSideSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      ring

end
end GinibreProducts.Limits
