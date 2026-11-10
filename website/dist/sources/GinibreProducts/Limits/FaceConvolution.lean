import GinibreProducts.Estimates.FaceLattice
import GinibreProducts.Estimates.SingularConvolution
import Mathlib.Algebra.Order.Antidiag.Finsupp

/-!
# Literal face fibers and formal convolution coefficients

The equivalence below retains the omitted marked side as an actual count.
It turns the finite face sum into a coefficient of a finite formal product.
This also permits arbitrary regular-side locations to be grouped by their
number without changing the constrained face sum.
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

variable {Face : Type*} [Fintype Face] [DecidableEq Face] in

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

/-- The actual face counts are exactly all finitely supported assignments
whose total is the prescribed perimeter. -/
def singleFaceCountsEquivAntidiag (d n : ℕ) :
    SingleFaceCounts d n ≃
      ↥(Finset.finsuppAntidiag (Finset.univ : Finset (Option (Fin d))) n) where
  toFun m := ⟨Finsupp.equivFunOnFinite.symm (singleFaceSideCount m), by
    simpa only [Finset.mem_finsuppAntidiag, Finsupp.coe_equivFunOnFinite_symm,
      Finset.subset_univ, and_true] using sum_singleFaceSideCount m⟩
  invFun l := by
    have hsum : (∑ i, l.val i) = n := (Finset.mem_finsuppAntidiag.mp l.property).1
    let u : Fin d → Fin (n + 1) := fun j => ⟨l.val (some j), by
      apply Nat.lt_succ_of_le
      calc
        l.val (some j) ≤ ∑ i : Option (Fin d), l.val i :=
          Finset.single_le_sum (f := fun i : Option (Fin d) => l.val i)
            (fun i _ => Nat.zero_le _) (Finset.mem_univ _)
        _ = n := hsum⟩
    refine ⟨u, ?_⟩
    simp only [Fintype.sum_option] at hsum
    change (∑ j : Fin d, l.val (some j)) ≤ n
    omega
  left_inv m := by
    apply Subtype.ext
    funext j
    apply Fin.ext
    rfl
  right_inv l := by
    apply Subtype.ext
    ext i
    cases i with
    | some j => rfl
    | none =>
      have hsum : (∑ i, l.val i) = n := (Finset.mem_finsuppAntidiag.mp l.property).1
      simp only [Fintype.sum_option] at hsum
      change n - ∑ j : Fin d, l.val (some j) = l.val none
      omega

/-- The face convolution is literally a coefficient of the finite product
over its original side occurrences.  No analytic evaluation is involved. -/
theorem singleFaceKernelSum_eq_coeff_prod (d n : ℕ)
    (w : Option (Fin d) → ℕ → ℝ) :
    singleFaceKernelSum d n w =
      PowerSeries.coeff n (∏ i : Option (Fin d), PowerSeries.mk (w i)) := by
  classical
  unfold singleFaceKernelSum
  rw [PowerSeries.coeff_prod]
  simp only [PowerSeries.coeff_mk]
  conv_rhs => rw [← Finset.sum_coe_sort]
  apply Fintype.sum_equiv (singleFaceCountsEquivAntidiag d n)
  intro m
  rfl

/-- Repeated scalar kernels have the expected formal coefficient. -/
theorem replicateKernelFaceConvolution_eq_coeff_pow (d n : ℕ) (w : ℕ → ℝ) :
    kernelFaceConvolution (List.replicate d w) n =
      PowerSeries.coeff n (PowerSeries.mk w ^ d) := by
  rw [kernelFaceConvolution_eq_powerSeries_coeff]
  simp

end
end GinibreProducts.Limits
