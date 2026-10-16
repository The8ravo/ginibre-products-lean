import GinibreProducts.Limits.GraphConvolution
import GinibreProducts.Estimates.KernelReordering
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

/-- The order of singular and regular sides is irrelevant; their actual
cardinalities determine exactly the mixed face convolution. -/
theorem singleFaceKernelSum_mixed_eq (d n : ℕ) (R : Finset (Option (Fin d))) :
    singleFaceKernelSum d n (fun i => if i ∈ R then sideWeight else singularSideWeight) =
      mixedFaceConvolution Rᶜ.card R.card n := by
  classical
  rw [singleFaceKernelSum_eq_coeff_prod, mixedFaceConvolution,
    kernelFaceConvolution_eq_powerSeries_coeff]
  congr 1
  simp only [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate]
  simp only [apply_ite]
  rw [Finset.prod_ite]
  have hComplement : ({x : Option (Fin d) | x ∉ R} : Finset (Option (Fin d))) = Rᶜ := by
    ext i
    simp
  simp [hComplement]

/-- Repeated scalar kernels have the expected formal coefficient. -/
theorem replicateKernelFaceConvolution_eq_coeff_pow (d n : ℕ) (w : ℕ → ℝ) :
    kernelFaceConvolution (List.replicate d w) n =
      PowerSeries.coeff n (PowerSeries.mk w ^ d) := by
  rw [kernelFaceConvolution_eq_powerSeries_coeff]
  simp

/-- A symmetric face has one scalar kernel for every original occurrence. -/
theorem singleFaceKernelSum_constant (d n : ℕ) (w : ℕ → ℝ) :
    singleFaceKernelSum d n (fun _ => w) =
      kernelFaceConvolution (List.replicate (d + 1) w) n := by
  rw [singleFaceKernelSum_eq_coeff_prod, replicateKernelFaceConvolution_eq_coeff_pow]
  simp

/-- A restricted count at an arbitrary original side occurrence. -/
def restrictedSingleFaceSum (d n : ℕ) (i : Option (Fin d)) (b : ℕ)
    (w : ℕ → ℝ) : ℝ :=
  ∑ m : SingleFaceCounts d n,
    if singleFaceSideCount m i ≤ b then ∏ j, w (singleFaceSideCount m j) else 0

/-- A restriction on a specified count is exactly a restriction on its own
factor in the literal face convolution. -/
theorem restrictedSingleFaceSum_eq_kernelSum (d n : ℕ) (i : Option (Fin d))
    (b : ℕ) (w : ℕ → ℝ) :
    restrictedSingleFaceSum d n i b w =
      singleFaceKernelSum d n
        (fun j q => if j = i then (if q ≤ b then w q else 0) else w q) := by
  classical
  unfold restrictedSingleFaceSum singleFaceKernelSum
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : singleFaceSideCount m i ≤ b
  · rw [if_pos hm]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j = i
    · subst j
      simp only [if_pos rfl, if_pos hm, if_true]
    · simp only [if_neg hj]
  · rw [if_neg hm]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [if_pos rfl, if_neg hm, if_true]

/-- Restricting one side changes exactly its formal factor.  Every other
side, including the previously omitted marked side, remains present. -/
theorem restrictedSingleFaceSum_eq_coeff (d n : ℕ) (i : Option (Fin d))
    (b : ℕ) (w : ℕ → ℝ) :
    restrictedSingleFaceSum d n i b w =
      PowerSeries.coeff n
        (PowerSeries.mk (fun q => if q ≤ b then w q else 0) * PowerSeries.mk w ^ d) := by
  classical
  rw [restrictedSingleFaceSum_eq_kernelSum, singleFaceKernelSum_eq_coeff_prod]
  congr 1
  have hEach (j : Option (Fin d)) :
      PowerSeries.mk (fun q => if j = i then (if q ≤ b then w q else 0) else w q) =
        if j = i then PowerSeries.mk (fun q => if q ≤ b then w q else 0)
        else PowerSeries.mk w := by
    by_cases hj : j = i <;> simp only [hj, if_true, if_false]
  simp_rw [hEach]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl]
  congr 1
  calc
    _ = ∏ _j ∈ (Finset.univ : Finset (Option (Fin d))).erase i,
        PowerSeries.mk w := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [if_neg (Finset.mem_erase.mp hj).1]
    _ = PowerSeries.mk w ^ d := by simp

private theorem sum_range_cutoff (b n : ℕ) (f : ℕ → ℝ) :
    (∑ q ∈ Finset.range (n + 1), if q ≤ b then f q else 0) =
      ∑ q ∈ Finset.range (min b n + 1), f q := by
  rw [← Finset.sum_filter]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Exact finite slice identity for every distinguished side.  It remains
valid for a one-side face (`d = 0`), using the zeroth convolution. -/
theorem restrictedSingleFaceSum_eq_slice (d n : ℕ) (i : Option (Fin d))
    (b : ℕ) (w : ℕ → ℝ) :
    restrictedSingleFaceSum d n i b w =
      ∑ q ∈ Finset.range (min b n + 1),
        w q * kernelFaceConvolution (List.replicate d w) (n - q) := by
  rw [restrictedSingleFaceSum_eq_coeff, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk, ← replicateKernelFaceConvolution_eq_coeff_pow,
    ite_mul, zero_mul]
  exact sum_range_cutoff b n _

/-- The singular side boundary has exactly one quarter-power factor and the
remaining face convolution, regardless of which original side is small. -/
theorem restrictedSingularFaceSum_eq_slice (d n : ℕ) (i : Option (Fin d))
    (b : ℕ) :
    restrictedSingleFaceSum d n i b singularSideWeight =
      ∑ q ∈ Finset.range (min b n + 1),
        singularSideWeight q * singularFaceConvolution d (n - q) :=
  restrictedSingleFaceSum_eq_slice d n i b singularSideWeight

end
end GinibreProducts.Limits
